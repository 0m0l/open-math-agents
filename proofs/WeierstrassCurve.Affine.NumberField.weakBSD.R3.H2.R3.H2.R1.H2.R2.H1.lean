import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R2
-- Credit: @granaria

/-!
# Abscissa of absolute convergence and good-prime Euler factor equality for quadratic twists over number fields

We prove `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2.H1`:
1. Absolute convergence of `A.LFunction`, `D.LFunction`, and `(A/F).LFunction` for `Re s > 3/2`
   (reusing the merged Hasse-Weil abscissa proof in namespace `HasseWeilR2H1`).
2. Equality `(A/F).LFunction (l^k) = (A.LFunction * D.LFunction) (l^k)` for all rational primes
   `l` outside an explicit finite set `S` covering `2` and the primes dividing denominators or
   discriminants of `A`, `D`, and the quadratic generator `d`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/HasseWeil.exists_hasAnalyticContinuation.R2.H1.lean (via LTS Wiki)
namespace HasseWeilR2H1

open Polynomial Finset BigOperators NumberField IsDedekindDomain
open scoped Classical

/- ### Part 1: Coefficient bounds for `PowerSeries.invOfUnit` -/

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_eq_sum_roots {u : ℕ → ℤ} {a q : ℤ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        exact_mod_cast hrec m
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

private lemma quad_seq_bound_trivial {u : ℕ → ℤ} {a : ℤ} {p : ℕ}
    (hp : 1 ≤ p) (ha : |a| ≤ (p : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : |(a : ℝ)| ≤ (p : ℝ) := by exact_mod_cast ha
  have hex : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧
      ‖α‖ ≤ (p : ℝ) ∧ ‖β‖ ≤ (p : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ)
    · let d : ℝ := Real.sqrt (4 * (p : ℝ) - (a : ℝ) ^ 2)
      have hd_sq : d ^ 2 = 4 * (p : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + Complex.I * ((d / 2 : ℝ) : ℂ)
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - Complex.I * ((d / 2 : ℝ) : ℂ)
      have hα_re : α.re = (a : ℝ) / 2 := by simp [α]
      have hα_im : α.im = d / 2 := by simp [α]
      have hβ_re : β.re = (a : ℝ) / 2 := by simp [β]
      have hβ_im : β.im = -(d / 2) := by simp [β]
      have hnorm_sq : ‖α‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]
        nlinarith [hd_sq]
      have hnorm_sqβ : ‖β‖ ^ 2 = (p : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ_re, hβ_im]
        nlinarith [hd_sq]
      have hα_le : ‖α‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg α, hnorm_sq, hpR]
      have hβ_le : ‖β‖ ≤ (p : ℝ) := by
        nlinarith [norm_nonneg β, hnorm_sqβ, hpR]
      refine ⟨α, β, ?_, ?_, hα_le, hβ_le⟩
      · apply Complex.ext <;> simp [hα_re, hβ_re, hα_im, hβ_im]
      · apply Complex.ext
        · simp only [Complex.mul_re, hα_re, hβ_re, hα_im, hβ_im, Int.cast_natCast,
            Complex.natCast_re]
          nlinarith [hd_sq]
        · simp only [Complex.mul_im, hα_re, hβ_re, hα_im, hβ_im, Complex.intCast_im]
          ring
    · push Not at hdisc
      let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (p : ℝ))
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = (a : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt (by linarith)
      have hd_le : d ≤ |(a : ℝ)| := by
        have hsq : d ^ 2 ≤ |(a : ℝ)| ^ 2 := by
          rw [sq_abs, hd_sq]; linarith
        nlinarith [abs_nonneg (a : ℝ)]
      let αR : ℝ := ((a : ℝ) + d) / 2
      let βR : ℝ := ((a : ℝ) - d) / 2
      have hαR : |αR| ≤ (p : ℝ) := by
        have h1 : |αR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [αR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      have hβR : |βR| ≤ (p : ℝ) := by
        have h1 : |βR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [βR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · apply Complex.ext
        · simp [αR, βR]; ring
        · simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Int.cast_natCast,
            Complex.natCast_re, mul_zero, sub_zero]
          dsimp [αR, βR]; nlinarith [hd_sq]
        · simp
      · simpa [Complex.norm_real] using hαR
      · simpa [Complex.norm_real] using hβR
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
  have hformula := quad_seq_eq_sum_roots hu0 hu1 hrec hsum hprod k
  have hnorm_eq : |(u k : ℝ)| = ‖(u k : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖α‖ ^ j * ‖β‖ ^ (k - j)
                ≤ (p : ℝ) ^ j * (p : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = (p : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
    _ = ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by simp

private lemma quad_seq_bound_hasse {u : ℕ → ℤ} {a : ℤ} {p : ℕ} {M : ℝ}
    (hM : 1 ≤ M) (ha : |(a : ℝ)| ≤ M * Real.sqrt (p : ℝ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((M + 1) * Real.sqrt (p : ℝ)) ^ k := by
  have hs_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hs_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hbase_nn : 0 ≤ (M + 1) * Real.sqrt (p : ℝ) := by positivity
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, pow_one]
      nlinarith [ha, hs_nn]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℝ) = (a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ) := by
        exact_mod_cast hrec m
      rw [hcast]
      have htri : |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)| ≤
          |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
        calc
          |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)|
              ≤ |(a : ℝ) * (u (m + 1) : ℝ)| + |(p : ℝ) * (u m : ℝ)| := abs_sub _ _
          _ = |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)]
      have h1 : |(a : ℝ)| * |(u (m + 1) : ℝ)| ≤
          (M * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 1) :=
        mul_le_mul ha hm1 (abs_nonneg _) (by positivity)
      have h2 : (p : ℝ) * |(u m : ℝ)| ≤ (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hm0 (Nat.cast_nonneg p)
      have hcomb :
          (M * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 1) +
            (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m =
          (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        rw [pow_succ]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
          rw [← sq, hs_sq]
        calc
          M * Real.sqrt (p : ℝ) * (((M + 1) * Real.sqrt (p : ℝ)) ^ m * ((M + 1) * Real.sqrt (p : ℝ))) +
              (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m
              = (M * (M + 1) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) + (p : ℝ)) *
                  ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by ring
          _ = (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
                rw [hsq]; ring
      have hgoal_eq : ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 2) =
          (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        rw [pow_add, pow_two]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
          rw [← sq, hs_sq]
        calc
          ((M + 1) * Real.sqrt (p : ℝ)) ^ m * (((M + 1) * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)))
              = (M + 1) ^ 2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) *
                  ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by ring
          _ = (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by rw [hsq]
      rw [hgoal_eq]
      have hcoeff : M * (M + 1) + 1 ≤ (M + 1) ^ 2 := by nlinarith
      have htail : (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m ≤
          (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbase_nn m)
        exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg p)
      linarith

/- ### Part 2: Trivial point-count bound on `WeierstrassCurve.Affine.Point` -/

private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  classical
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  classical
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega

/- ### Part 3: Stepanov's polynomial method (weak Hasse bound for `p ≥ 900`) -/

private lemma charP_of_card_prime {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card κ = p) : CharP κ p := by
  have hdvd : addOrderOf (1 : κ) ∣ p := by
    rw [← hcard]
    exact addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : κ) ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero (1 : κ)
    rw [h1, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : κ) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  refine ⟨fun n => ?_⟩
  rw [← nsmul_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]

private lemma euler_criterion_field {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card κ = p) {a : κ} (ha : a ≠ 0) :
    (a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1) ∧
    ((∃ y : κ, y ^ 2 = a) ↔ a ^ ((p - 1) / 2) = 1) := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have h2h : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hpow1 : a ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hsq1 : (a ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2h, hpow1]
  refine ⟨sq_eq_one_iff.mp hsq1, ?_, ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by intro h; subst h; simp at ha
    rw [← pow_mul, h2h, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  · intro h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
    have hcard_u : Fintype.card κˣ = p - 1 := by rw [Fintype.card_units, hcard]
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
    obtain ⟨z, hz⟩ := hg (Units.mk0 a ha)
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
    let m : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hm_cast : (m : ℤ) = z % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z hp1_pos.ne')
    have hgp1 : g ^ (p - 1) = 1 := hord_g ▸ pow_orderOf_eq_one g
    have hm : g ^ m = Units.mk0 a ha := by
      have hz_split : z = ((p - 1 : ℕ) : ℤ) * (z / ((p - 1 : ℕ) : ℤ)) + (m : ℤ) := by
        rw [hm_cast]; exact (Int.mul_ediv_add_emod z _).symm
      dsimp only at hz
      rw [← hz, hz_split, zpow_add, zpow_mul, zpow_natCast, hgp1, one_zpow, one_mul, zpow_natCast]
    have hgm : (g ^ (m * ((p - 1) / 2)) : κˣ) = 1 := by
      apply Units.ext
      rw [pow_mul, Units.val_pow_eq_pow_val, hm]
      simpa using h1
    have hdvd0 : orderOf g ∣ m * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hgm
    rw [hord_g] at hdvd0
    have hdvd : 2 * ((p - 1) / 2) ∣ m * ((p - 1) / 2) := h2h.symm ▸ hdvd0
    have hh_pos : 0 < (p - 1) / 2 := by have := hp.two_le; omega
    have h2dvd : 2 ∣ m := (Nat.mul_dvd_mul_iff_right hh_pos).mp hdvd
    obtain ⟨t, ht⟩ := h2dvd
    refine ⟨((g ^ t : κˣ) : κ), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, hm]
    rfl

private lemma mul_derivative_pow {κ : Type*} [CommRing κ] (g : κ[X]) (r : ℕ) :
    g * derivative (g ^ r) = C (r : κ) * derivative g * g ^ r := by
  cases r with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ, pow_succ]
    push_cast
    ring

private noncomputable def stepU {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (u : κ[X]) : κ[X] :=
  C 2 * f * derivative u - C ((2 * r : ℕ) : κ) * derivative f * u

private noncomputable def stepV {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (v : κ[X]) : κ[X] :=
  C 2 * f * derivative v - C ((2 * r + 1 : ℕ) : κ) * derivative f * v

private noncomputable def iterU {κ : Type*} [CommRing κ] (f : κ[X]) : ℕ → κ[X] → κ[X]
  | 0, u => u
  | r + 1, u => stepU f r (iterU f r u)

private noncomputable def iterV {κ : Type*} [CommRing κ] (f : κ[X]) : ℕ → κ[X] → κ[X]
  | 0, v => v
  | r + 1, v => stepV f r (iterV f r v)

private lemma iterU_add {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (u₁ u₂ : κ[X]) :
    iterU f r (u₁ + u₂) = iterU f r u₁ + iterU f r u₂ := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, map_add]
    ring

private lemma iterV_add {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (v₁ v₂ : κ[X]) :
    iterV f r (v₁ + v₂) = iterV f r v₁ + iterV f r v₂ := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, map_add]
    ring

private lemma iterU_smul {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (c : κ) (u : κ[X]) :
    iterU f r (c • u) = c • iterU f r u := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, derivative_smul, smul_sub, mul_smul_comm]

private lemma iterV_smul {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (c : κ) (v : κ[X]) :
    iterV f r (c • v) = c • iterV f r v := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, derivative_smul, smul_sub, mul_smul_comm]

private lemma iterU_zero {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) :
    iterU f r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ m ih => simp [iterU, ih, stepU]

private lemma iterV_zero {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) :
    iterV f r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ m ih => simp [iterV, ih, stepV]

private lemma iterU_sum {κ : Type*} [CommRing κ] {ι : Type*} (f : κ[X]) (r : ℕ)
    (s : Finset ι) (u : ι → κ[X]) :
    iterU f r (∑ i ∈ s, u i) = ∑ i ∈ s, iterU f r (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterU_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, iterU_add, ih, Finset.sum_insert ha]

private lemma iterV_sum {κ : Type*} [CommRing κ] {ι : Type*} (f : κ[X]) (r : ℕ)
    (s : Finset ι) (v : ι → κ[X]) :
    iterV f r (∑ i ∈ s, v i) = ∑ i ∈ s, iterV f r (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterV_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, iterV_add, ih, Finset.sum_insert ha]

private lemma iterU_mul_X_pow_char {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (f : κ[X]) (r k : ℕ) (u : κ[X]) :
    iterU f r (u * X ^ (k * p)) = iterU f r u * X ^ (k * p) := by
  have hd : derivative (X ^ (k * p) : κ[X]) = 0 := by
    rw [derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero κ p, mul_zero, C_0, zero_mul]
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, derivative_mul, hd, mul_zero, add_zero]
    ring

private lemma iterV_mul_X_pow_char {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (f : κ[X]) (r k : ℕ) (v : κ[X]) :
    iterV f r (v * X ^ (k * p)) = iterV f r v * X ^ (k * p) := by
  have hd : derivative (X ^ (k * p) : κ[X]) = 0 := by
    rw [derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero κ p, mul_zero, C_0, zero_mul]
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, derivative_mul, hd, mul_zero, add_zero]
    ring

private lemma natDegree_stepU_le {κ : Type*} [CommRing κ] {f u : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hu : u.natDegree ≤ d) (r : ℕ) :
    (stepU f r u).natDegree ≤ d + 2 := by
  unfold stepU
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hdu : derivative u = 0
    · simp [hdu]
    · have h1 : (C 2 * f * derivative u).natDegree ≤ (C 2 * f).natDegree + (derivative u).natDegree :=
        natDegree_mul_le
      have h2 : (C 2 * f).natDegree ≤ 3 := (natDegree_C_mul_le 2 f).trans hf
      have h3 : (derivative u).natDegree ≤ u.natDegree - 1 := natDegree_derivative_le u
      have hu_pos : 1 ≤ u.natDegree := by
        by_contra h0
        have hu0 : u.natDegree = 0 := by omega
        have : derivative u = 0 := by
          rw [eq_C_of_natDegree_eq_zero hu0, derivative_C]
        exact hdu this
      omega
  · have h1 : (C ((2 * r : ℕ) : κ) * derivative f * u).natDegree ≤
        (C ((2 * r : ℕ) : κ) * derivative f).natDegree + u.natDegree := natDegree_mul_le
    have h2 : (C ((2 * r : ℕ) : κ) * derivative f).natDegree ≤ (derivative f).natDegree :=
      natDegree_C_mul_le _ _
    have h3 : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    omega

private lemma natDegree_stepV_le {κ : Type*} [CommRing κ] {f v : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hv : v.natDegree ≤ d) (r : ℕ) :
    (stepV f r v).natDegree ≤ d + 2 := by
  unfold stepV
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hdv : derivative v = 0
    · simp [hdv]
    · have h1 : (C 2 * f * derivative v).natDegree ≤ (C 2 * f).natDegree + (derivative v).natDegree :=
        natDegree_mul_le
      have h2 : (C 2 * f).natDegree ≤ 3 := (natDegree_C_mul_le 2 f).trans hf
      have h3 : (derivative v).natDegree ≤ v.natDegree - 1 := natDegree_derivative_le v
      have hv_pos : 1 ≤ v.natDegree := by
        by_contra h0
        have hv0 : v.natDegree = 0 := by omega
        have : derivative v = 0 := by
          rw [eq_C_of_natDegree_eq_zero hv0, derivative_C]
        exact hdv this
      omega
  · have h1 : (C ((2 * r + 1 : ℕ) : κ) * derivative f * v).natDegree ≤
        (C ((2 * r + 1 : ℕ) : κ) * derivative f).natDegree + v.natDegree := natDegree_mul_le
    have h2 : (C ((2 * r + 1 : ℕ) : κ) * derivative f).natDegree ≤ (derivative f).natDegree :=
      natDegree_C_mul_le _ _
    have h3 : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    omega

private lemma natDegree_iterU_le {κ : Type*} [CommRing κ] {f u : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hu : u.natDegree ≤ d) (r : ℕ) :
    (iterU f r u).natDegree ≤ d + 2 * r := by
  induction r with
  | zero => simpa [iterU] using hu
  | succ m ih =>
    have h := natDegree_stepU_le hf ih m
    change (stepU f m (iterU f m u)).natDegree ≤ d + 2 * (m + 1)
    omega

private lemma natDegree_iterV_le {κ : Type*} [CommRing κ] {f v : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hv : v.natDegree ≤ d) (r : ℕ) :
    (iterV f r v).natDegree ≤ d + 2 * r := by
  induction r with
  | zero => simpa [iterV] using hv
  | succ m ih =>
    have h := natDegree_stepV_le hf ih m
    change (stepV f m (iterV f m v)).natDegree ≤ d + 2 * (m + 1)
    omega

private lemma stepanov_master_deriv {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (hp_odd : p % 2 = 1) (f A B : κ[X]) (r : ℕ) :
    (C 2 * f) ^ r * derivative^[r] (A + B * f ^ ((p - 1) / 2)) =
      iterU f r A + iterV f r B * f ^ ((p - 1) / 2) := by
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have h2h_cast : ((2 * h : ℕ) : κ) = -1 := by
    have hp0 : (p : κ) = 0 := CharP.cast_eq_zero κ p
    have h1 : ((2 * h : ℕ) : κ) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, h2h, hp0]
    linear_combination h1
  have hfh : (C 2 * f) * derivative (f ^ h) = -(derivative f) * f ^ h := by
    calc (C 2 * f) * derivative (f ^ h)
        = C 2 * (f * derivative (f ^ h)) := by ring
      _ = C 2 * (C (h : κ) * derivative f * f ^ h) := by rw [mul_derivative_pow]
      _ = C ((2 * h : ℕ) : κ) * derivative f * f ^ h := by
            rw [Nat.cast_mul, map_mul, Nat.cast_ofNat]; ring
      _ = -(derivative f) * f ^ h := by rw [h2h_cast, map_neg, map_one]; ring
  induction r with
  | zero => simp [iterU, iterV]
  | succ m ih =>
    have hd_both := congrArg derivative ih
    rw [derivative_mul, derivative_add, derivative_mul] at hd_both
    have hmul := congrArg (fun z => (C 2 * f) * z) hd_both
    have hderiv_C2f : derivative (C 2 * f) = C 2 * derivative f := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    have hlhs : (C 2 * f) * (derivative ((C 2 * f) ^ m) * derivative^[m] (A + B * f ^ h) +
          (C 2 * f) ^ m * derivative (derivative^[m] (A + B * f ^ h))) =
        C ((2 * m : ℕ) : κ) * derivative f * (iterU f m A + iterV f m B * f ^ h) +
          (C 2 * f) ^ (m + 1) * derivative^[m + 1] (A + B * f ^ h) := by
      rw [mul_add, ← mul_assoc, mul_derivative_pow (C 2 * f) m, hderiv_C2f]
      have h1 : C (m : κ) * (C 2 * derivative f) * (C 2 * f) ^ m *
            derivative^[m] (A + B * f ^ h) =
          C ((2 * m : ℕ) : κ) * derivative f * ((C 2 * f) ^ m * derivative^[m] (A + B * f ^ h)) := by
        rw [Nat.cast_mul, map_mul, Nat.cast_ofNat]; ring
      rw [h1, ih, ← mul_assoc, ← pow_succ', Function.iterate_succ_apply']
    have hrhs : (C 2 * f) * (derivative (iterU f m A) +
          (derivative (iterV f m B) * f ^ h + iterV f m B * derivative (f ^ h))) =
        C 2 * f * derivative (iterU f m A) +
          (C 2 * f * derivative (iterV f m B) - derivative f * iterV f m B) * f ^ h := by
      have hpart : (C 2 * f) * (iterV f m B * derivative (f ^ h)) =
          iterV f m B * ((C 2 * f) * derivative (f ^ h)) := by ring
      rw [mul_add, mul_add, hpart, hfh]
      ring
    rw [hlhs, hrhs] at hmul
    have hcast_succ : C ((2 * m + 1 : ℕ) : κ) = C ((2 * m : ℕ) : κ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [iterU, iterV, stepU, stepV, hcast_succ]
    linear_combination hmul

private lemma iterate_derivative_mul_X_sub_C {κ : Type*} [CommRing κ] (x : κ) (P : κ[X]) :
    ∀ r : ℕ, derivative^[r + 1] ((X - C x) * P) =
      (X - C x) * derivative^[r + 1] P + C ((r + 1 : ℕ) : κ) * derivative^[r] P := by
  intro r
  induction r with
  | zero =>
    simp [derivative_mul]
    ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_C, zero_mul,
      zero_add]
    have h1 : derivative (derivative^[m + 1] P) = derivative^[m + 2] P :=
      (Function.iterate_succ_apply' derivative (m + 1) P).symm
    have h2 : derivative (derivative^[m] P) = derivative^[m + 1] P :=
      (Function.iterate_succ_apply' derivative m P).symm
    rw [h1, h2]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma roots_count_ge_of_iterate_derivative {κ : Type*} [Field κ] [DecidableEq κ]
    {p : ℕ} [CharP κ p] (x : κ) :
    ∀ m : ℕ, m ≤ p → ∀ P : κ[X], P ≠ 0 →
      (∀ r < m, (derivative^[r] P).eval x = 0) → m ≤ P.roots.count x := by
  intro m
  induction m with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro hnp P hP hderiv
    have hP0 : P.eval x = 0 := hderiv 0 (Nat.zero_lt_succ n)
    have hdvd : (X - C x) ∣ P := Polynomial.dvd_iff_isRoot.mpr hP0
    obtain ⟨Q, rfl⟩ := hdvd
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hQderiv : ∀ r < n, (derivative^[r] Q).eval x = 0 := by
      intro r hr
      have h1 := hderiv (r + 1) (Nat.succ_lt_succ hr)
      rw [iterate_derivative_mul_X_sub_C] at h1
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add] at h1
      have hr_ne : ((r + 1 : ℕ) : κ) ≠ 0 := by
        intro hz
        have hd : p ∣ r + 1 := (CharP.cast_eq_zero_iff κ p (r + 1)).mp hz
        have hle := Nat.le_of_dvd (Nat.succ_pos r) hd
        omega
      exact (mul_eq_zero.mp h1).resolve_left hr_ne
    have hih := ih (by omega) Q hQ hQderiv
    rw [Polynomial.roots_mul hP, Multiset.count_add, Polynomial.roots_X_sub_C,
      Multiset.count_singleton_self]
    omega

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (s : Multiset α) (S : Finset α) :
    ∑ x ∈ S, s.count x ≤ s.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : ∑ x ∈ insert a t, s.count x = (s.filter (· ∈ insert a t)).card := by
      clear ih
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b m ihm =>
        rw [Multiset.filter_cons]
        by_cases hb : b ∈ insert a t
        · rw [if_pos hb, Multiset.card_add, Multiset.card_singleton, ← ihm]
          simp_rw [Multiset.count_cons]
          rw [Finset.sum_add_distrib]
          have hsum_ite : ∑ x ∈ insert a t, (if x = b then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hxb; simp [hxb]
            · intro h; exact (h hb).elim
          rw [hsum_ite]
          omega
        · rw [if_neg hb, zero_add, ← ihm]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simp [hxb]
    rw [h1]
    exact Multiset.card_le_card (Multiset.filter_le _ _)

private lemma polyBlock_coeff {κ : Type*} [CommRing κ] {K L p : ℕ} (hLp : L < p)
    (c : Fin K → Fin L → κ) :
    let P : κ[X] := ∑ k : Fin K, (∑ j : Fin L, C (c k j) * X ^ j.1) * X ^ (k.1 * p)
    (∀ (k : Fin K) (j : Fin L), P.coeff (k.1 * p + j.1) = c k j) ∧
    (∀ n : ℕ, P.coeff n ≠ 0 → n % p < L) ∧
    (P.natDegree ≤ (K - 1) * p + (L - 1)) := by
  intro P
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by omega)
  have hP_eq : P = ∑ k : Fin K, ∑ j : Fin L, C (c k j) * X ^ (k.1 * p + j.1) := by
    dsimp [P]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm]
  have hcoeff_n : ∀ n : ℕ, P.coeff n =
      ∑ k : Fin K, ∑ j : Fin L, if n = k.1 * p + j.1 then c k j else 0 := by
    intro n
    rw [hP_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    rw [hcoeff_n, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj'
        have hne : k.1 * p + j.1 ≠ k.1 * p + j'.1 := by
          intro h; exact hjj' (Fin.ext (by omega))
        rw [if_neg hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k' _ hkk'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : k.1 * p + j.1 ≠ k'.1 * p + j'.1 := by
        intro h
        have hkj : j.1 < p := lt_trans j.2 hLp
        have hkj' : j'.1 < p := lt_trans j'.2 hLp
        have h1 : (k.1 * p + j.1) / p = k.1 := by
          rw [mul_comm k.1 p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkj, add_zero]
        have h2 : (k'.1 * p + j'.1) / p = k'.1 := by
          rw [mul_comm k'.1 p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkj', add_zero]
        have hdiv : k.1 = k'.1 := by rw [← h1, ← h2, h]
        exact hkk' (Fin.ext hdiv.symm)
      rw [if_neg hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro n hn
    rw [hcoeff_n] at hn
    by_contra hge
    apply hn
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ k.1 * p + j.1 := by
      intro heq
      have hmod : n % p = j.1 := by
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have := j.2
      omega
    simp [hne]
  · rw [hP_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hk : k.1 ≤ K - 1 := by have := k.2; omega
    have hj : j.1 ≤ L - 1 := by have := j.2; omega
    have hmul : k.1 * p ≤ (K - 1) * p := Nat.mul_le_mul_right p hk
    omega

private lemma stepanov_cubic_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    {p : ℕ} (hp : p.Prime) (hp900 : 900 ≤ p) (hcard : Fintype.card κ = p)
    {f : κ[X]} (hf_deg : f.natDegree = 3) {ε : κ} (hε : ε = 1 ∨ ε = -1) :
    let K := Nat.sqrt p
    let M := 2 * K - 26
    2 * M * (Finset.univ.filter (fun x : κ => (f.eval x) ^ ((p - 1) / 2) = ε)).card ≤
      M * p + 28 * p := by
  classical
  let : CharP κ p := charP_of_card_prime hp hcard
  have hp_odd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h2_ne : (2 : κ) ≠ 0 := by
    intro h2
    have hd := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hε_ne : ε ≠ 0 := by
    rcases hε with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  intro K M
  let L := p / 4
  have hK30 : 30 ≤ K := by
    change 30 ≤ Nat.sqrt p
    exact Nat.le_sqrt.mpr (by omega)
  have hK_sq : K * K ≤ p := Nat.sqrt_le p
  have hL_lo : p - 3 ≤ 4 * L := by dsimp [L]; omega
  have hL_hi : 4 * L ≤ p := by dsimp [L]; omega
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hK_pos : 1 ≤ K := by omega
  have hM_pos : 1 ≤ M := by omega
  have hM_lt_p : M < p := by
    have : 2 * K ≤ K * K := by nlinarith
    omega
  have hLp : L < p := by dsimp [L]; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  -- Linear map from coefficient space Dom to equation space Cod
  let Dom := (Fin K → Fin L → κ) × (Fin K → Fin L → κ)
  let Cod := (Σ r : Fin M, Fin (L + K + 2 * r.1)) → κ
  let mkPoly (c : Fin K → Fin L → κ) (k : Fin K) : κ[X] :=
    ∑ j : Fin L, C (c k j) * X ^ j.1
  let Wpoly (r : ℕ) (v : Dom) : κ[X] :=
    ∑ k : Fin K, (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1
  have hmk_add : ∀ c₁ c₂ k, mkPoly (c₁ + c₂) k = mkPoly c₁ k + mkPoly c₂ k := by
    intro c₁ c₂ k
    simp only [mkPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hmk_smul : ∀ (a : κ) c k, mkPoly (a • c) k = a • mkPoly c k := by
    intro a c k
    simp only [mkPoly, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Polynomial.smul_eq_C_mul,
      map_mul, mul_assoc]
  have hW_add : ∀ r v₁ v₂, Wpoly r (v₁ + v₂) = Wpoly r v₁ + Wpoly r v₂ := by
    intro r v₁ v₂
    dsimp [Wpoly]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (iterU f r (mkPoly (v₁.1 + v₂.1) k) + C ε * iterV f r (mkPoly (v₁.2 + v₂.2) k)) * X ^ k.1 = _
    rw [hmk_add, hmk_add, iterU_add, iterV_add]
    ring
  have hW_smul : ∀ r (a : κ) v, Wpoly r (a • v) = a • Wpoly r v := by
    intro r a v
    dsimp [Wpoly]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (iterU f r (mkPoly (a • v.1) k) + C ε * iterV f r (mkPoly (a • v.2) k)) * X ^ k.1 = _
    rw [hmk_smul, hmk_smul, iterU_smul, iterV_smul, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    ring
  let T : Dom →ₗ[κ] Cod :=
    { toFun := fun v ⟨r, i⟩ => (Wpoly r.1 v).coeff i.1
      map_add' := fun v₁ v₂ => by
        funext ⟨r, i⟩
        change (Wpoly r.1 (v₁ + v₂)).coeff i.1 =
          (Wpoly r.1 v₁).coeff i.1 + (Wpoly r.1 v₂).coeff i.1
        rw [hW_add, Polynomial.coeff_add]
      map_smul' := fun a v => by
        funext ⟨r, i⟩
        change (Wpoly r.1 (a • v)).coeff i.1 = a * (Wpoly r.1 v).coeff i.1
        rw [hW_smul, Polynomial.coeff_smul, smul_eq_mul] }
  have hrank_lt : Module.finrank κ Cod < Module.finrank κ Dom := by
    have hdom : Module.finrank κ Dom = 2 * K * L := by
      dsimp [Dom]
      rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      simp [Fintype.card_fin]
      ring
    have hcod : Module.finrank κ Cod = ∑ r : Fin M, (L + K + 2 * r.1) := by
      dsimp [Cod]
      rw [Module.finrank_pi, Fintype.card_sigma]
      simp [Fintype.card_fin]
    have hsum_cod : ∑ r : Fin M, (L + K + 2 * r.1) = M * (L + K) + M * (M - 1) := by
      have hsplit : ∑ r : Fin M, (L + K + 2 * r.1) =
          (∑ _r : Fin M, (L + K)) + 2 * ∑ r : Fin M, r.1 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have htri : 2 * ∑ r : Fin M, r.1 = M * (M - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i) M]
        have := Finset.sum_range_id_mul_two M
        omega
      rw [htri]
    rw [hdom, hcod, hsum_cod]
    have hMK : M * (K + M - 1) < 6 * p := by
      have h1 : M * (K + M - 1) = (2 * K - 26) * (3 * K - 27) := by
        have : K + M - 1 = 3 * K - 27 := by dsimp [M]; omega
        rw [this]
      rw [h1]
      have h2 : (2 * K - 26) * (3 * K - 27) < 6 * (K * K) := by
        zify [show 26 ≤ 2 * K by omega, show 27 ≤ 3 * K by omega]
        nlinarith
      nlinarith [hK_sq]
    have h26L : 6 * p < 26 * L := by omega
    have h2KM : 2 * K = M + 26 := by dsimp [M]; omega
    have h2KL : 2 * K * L = M * L + 26 * L := by rw [h2KM, add_mul]
    have hRHS : M * (L + K) + M * (M - 1) = M * L + M * (K + M - 1) := by
      zify [hM_pos, show 1 ≤ K + M by omega]
      ring
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank κ Dom ≤ Module.finrank κ Cod :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hW_deg : ∀ r : ℕ, (Wpoly r v).natDegree < L + K + 2 * r := by
    intro r
    have hterm_lt : ∀ k : Fin K,
        ((iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1).natDegree <
          L + K + 2 * r := by
      intro k
      have hmk1 : (mkPoly v.1 k).natDegree ≤ L - 1 := by
        dsimp [mkPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.2; omega
      have hmk2 : (mkPoly v.2 k).natDegree ≤ L - 1 := by
        dsimp [mkPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.2; omega
      have hu_deg : (iterU f r (mkPoly v.1 k)).natDegree ≤ L - 1 + 2 * r :=
        natDegree_iterU_le hf_deg.le hmk1 r
      have hv_deg : (C ε * iterV f r (mkPoly v.2 k)).natDegree ≤ L - 1 + 2 * r :=
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_iterV_le hf_deg.le hmk2 r)
      have hsum_deg : (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)).natDegree ≤
          L - 1 + 2 * r := (Polynomial.natDegree_add_le _ _).trans (max_le hu_deg hv_deg)
      have hmul_deg := Polynomial.natDegree_mul_le (p := iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k))
        (q := X ^ k.1)
      rw [Polynomial.natDegree_X_pow] at hmul_deg
      have := k.2
      omega
    have haux : ∀ s : Finset (Fin K),
        (∑ k ∈ s, (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1).natDegree <
          L + K + 2 * r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp; omega
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (hterm_lt a) ih)
    exact haux Finset.univ
  have hW_zero : ∀ r : Fin M, Wpoly r.1 v = 0 := by
    intro r
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < L + K + 2 * r.1
    · have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨r, ⟨i, hi⟩⟩
      exact h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hW_deg r.1) (not_lt.mp hi))
  -- Build A, B, Q
  let A : κ[X] := ∑ k : Fin K, mkPoly v.1 k * X ^ (k.1 * p)
  let B : κ[X] := ∑ k : Fin K, mkPoly v.2 k * X ^ (k.1 * p)
  let Q : κ[X] := A + B * f ^ h
  have hA_spec := polyBlock_coeff hLp v.1
  have hB_spec := polyBlock_coeff hLp v.2
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    apply Prod.ext <;> funext k j
    · have hc : A.coeff (k.1 * p + j.1) = v.1 k j := hA_spec.1 k j
      rw [hboth.1, Polynomial.coeff_zero] at hc
      exact hc.symm
    · have hc : B.coeff (k.1 * p + j.1) = v.2 k j := hB_spec.1 k j
      rw [hboth.2, Polynomial.coeff_zero] at hc
      exact hc.symm
  have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hf_deg; simp at hf_deg
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hA_eq : A = -(B * f ^ h) := eq_neg_of_add_eq_zero_left hQ0
    have hB_ne : B ≠ 0 := by
      intro hB0
      rw [hB0, zero_mul, neg_zero] at hA_eq
      rcases hAB_ne with h | h <;> exact h (by assumption)
    have hfh_ne : f ^ h ≠ 0 := pow_ne_zero h hf_ne
    have hA_ne : A ≠ 0 := by
      rw [hA_eq, neg_ne_zero]
      exact mul_ne_zero hB_ne hfh_ne
    have hdeg_eq : A.natDegree = B.natDegree + 3 * h := by
      rw [hA_eq, Polynomial.natDegree_neg, Polynomial.natDegree_mul hB_ne hfh_ne,
        Polynomial.natDegree_pow, hf_deg]
      ring
    have hA_mod : A.natDegree % p < L :=
      hA_spec.2.1 A.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
    have hB_mod : B.natDegree % p < L :=
      hB_spec.2.1 B.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hB_ne)
    have hA_div := Nat.div_add_mod A.natDegree p
    have hB_div := Nat.div_add_mod B.natDegree p
    set qA := A.natDegree / p
    set rA := A.natDegree % p
    set qB := B.natDegree / p
    set rB := B.natDegree % p
    have h3h : 3 * h = p + (p - 3) / 2 := by omega
    have heq : qA * p + rA = (qB + 1) * p + rB + (p - 3) / 2 := by
      have : p * qA + rA = p * qB + rB + (p + (p - 3) / 2) := by omega
      linarith
    have hqb2 : (qB + 2) * p = (qB + 1) * p + p := by ring
    by_cases hq : qA ≤ qB + 1
    · have h1 : qA * p ≤ (qB + 1) * p := Nat.mul_le_mul_right p hq
      omega
    · have h1 : (qB + 2) * p ≤ qA * p := Nat.mul_le_mul_right p (by omega)
      omega
  have hQ_deg : Q.natDegree ≤ K * p + p := by
    have hA_deg : A.natDegree ≤ (K - 1) * p + (L - 1) := hA_spec.2.2
    have hB_deg : B.natDegree ≤ (K - 1) * p + (L - 1) := hB_spec.2.2
    have hfh_deg : (f ^ h).natDegree ≤ 3 * h := by
      rw [Polynomial.natDegree_pow, hf_deg]; ring_nf; rfl
    have hBf_deg : (B * f ^ h).natDegree ≤ (K - 1) * p + (L - 1) + 3 * h :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hB_deg hfh_deg)
    refine (Polynomial.natDegree_add_le A (B * f ^ h)).trans (max_le ?_ ?_)
    · have : (K - 1) * p ≤ K * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have h1 : (K - 1) * p + p = K * p := by
        zify [hK_pos]; ring
      have h2 : L - 1 + 3 * h ≤ 2 * p := by omega
      omega
  -- Every x ∈ S_ε is a root of Q of multiplicity ≥ M
  let Sε := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = ε)
  have hmult : ∀ x ∈ Sε, M ≤ Q.roots.count x := by
    intro x hx
    have hfx_pow : (f.eval x) ^ h = ε := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : h ≠ 0)] at hfx_pow
      exact hε_ne hfx_pow.symm
    have hxp : x ^ p = x := by
      rw [← hcard]
      exact FiniteField.pow_card x
    refine roots_count_ge_of_iterate_derivative x M hM_lt_p.le Q hQ_ne fun r hr => ?_
    have hmaster := stepanov_master_deriv hp_odd f A B r
    have hev := congrArg (Polynomial.eval x) hmaster
    have hU_eval : (iterU f r A).eval x = ∑ k : Fin K, (iterU f r (mkPoly v.1 k)).eval x * x ^ k.1 := by
      dsimp [A]
      rw [iterU_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterU_mul_X_pow_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        mul_comm k.1 p, pow_mul, hxp]
    have hV_eval : (iterV f r B).eval x = ∑ k : Fin K, (iterV f r (mkPoly v.2 k)).eval x * x ^ k.1 := by
      dsimp [B]
      rw [iterV_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterV_mul_X_pow_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        mul_comm k.1 p, pow_mul, hxp]
    have hW_eval : (iterU f r A + iterV f r B * f ^ h).eval x = (Wpoly r v).eval x := by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hU_eval, hV_eval, hfx_pow]
      dsimp [Wpoly]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    rw [hW_eval, hW_zero ⟨r, hr⟩, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C] at hev
    have h2f_ne : (2 * f.eval x) ^ r ≠ 0 := pow_ne_zero r (mul_ne_zero h2_ne hfx_ne)
    exact (mul_eq_zero.mp hev).resolve_left h2f_ne
  have hMcard : M * Sε.card ≤ Q.natDegree := by
    calc M * Sε.card = ∑ _x ∈ Sε, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ Sε, Q.roots.count x := Finset.sum_le_sum hmult
      _ ≤ Q.roots.card := sum_multiset_count_le_card Q.roots Sε
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  have hKM : 2 * K = M + 26 := by dsimp [M]; omega
  calc 2 * M * Sε.card = 2 * (M * Sε.card) := by ring
    _ ≤ 2 * (K * p + p) := Nat.mul_le_mul_left 2 (hMcard.trans hQ_deg)
    _ = (2 * K) * p + 2 * p := by ring
    _ = M * p + 28 * p := by rw [hKM]; ring

private lemma weak_hasse_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    {p : ℕ} (hp : p.Prime) (hp900 : 900 ≤ p) (hcard : Fintype.card κ = p)
    (W : WeierstrassCurve κ) :
    |((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) : ℝ)| ≤ 35 * Real.sqrt (p : ℝ) := by
  classical
  let : CharP κ p := charP_of_card_prime hp hcard
  have h2_ne : (2 : κ) ≠ 0 := by
    intro h2
    have hd := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h4_ne : (4 : κ) ≠ 0 := by
    have : (4 : κ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  -- Completed-square cubic f(X) = 4 X^3 + (a₁^2 + 4 a₂) X^2 + (2 a₁ a₃ + 4 a₄) X + (a₃^2 + 4 a₆)
  let f : κ[X] :=
    C 4 * X ^ 3 + C (W.a₁ ^ 2 + 4 * W.a₂) * X ^ 2 +
    C (2 * W.a₁ * W.a₃ + 4 * W.a₄) * X + C (W.a₃ ^ 2 + 4 * W.a₆)
  have hf_deg : f.natDegree = 3 := by
    have hle : f.natDegree ≤ 3 := by
      dsimp [f]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      refine (natDegree_add_le _ _).trans (max_le ?_
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))
      refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
        ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
    have hc3 : f.coeff 3 = 4 := by
      dsimp [f]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (hc3 ▸ h4_ne)
  have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hf_deg; simp at hf_deg
  have hcomp_sq : ∀ x y : κ, W.toAffine.Equation x y ↔
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = f.eval x := by
    intro x y
    rw [W.toAffine.equation_iff]
    have hfev : f.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + (W.a₁ * x + W.a₃) ^ 2 := by
      dsimp [f]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hid : (2 * y + W.a₁ * x + W.a₃) ^ 2 - f.eval x =
        4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
      rw [hfev]; ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := (2 * y + W.a₁ * x + W.a₃) ^ 2), hid]
    exact (mul_eq_zero_iff_left h4_ne).symm
  let h := (p - 1) / 2
  let S0 : Finset κ := Finset.univ.filter (fun x : κ => f.eval x = 0)
  let Spos : Finset κ := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = 1)
  let Sneg : Finset κ := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = -1)
  have hS0_le : S0.card ≤ 3 := by
    have hsub : ∀ x ∈ S0, x ∈ f.roots := fun x hx =>
      (Polynomial.mem_roots hf_ne).mpr (Finset.mem_filter.mp hx).2
    calc S0.card = S0.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card
          ((Multiset.le_iff_subset S0.nodup).mpr fun x hx => hsub x hx)
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = 3 := hf_deg
  have hpart_disj01 : Disjoint S0 Spos := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [h0', zero_pow (by omega : h ≠ 0)] at h1'
    exact zero_ne_one h1'
  have hpart_disj02 : Disjoint S0 Sneg := by
    rw [Finset.disjoint_left]
    intro x h0 h2
    have h0' := (Finset.mem_filter.mp h0).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h0', zero_pow (by omega : h ≠ 0)] at h2'
    exact one_ne_zero (neg_eq_zero.mp h2'.symm)
  have hpart_disj12 : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'
    exact h2_ne (by linear_combination h2')
  have hpart_union : S0 ∪ Spos ∪ Sneg = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, Spos, Sneg, Finset.mem_filter, true_and]
    by_cases hx : f.eval x = 0
    · exact Or.inl (Or.inl hx)
    · rcases (euler_criterion_field hp (by omega) hcard hx).1 with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  have hpart_sum : S0.card + Spos.card + Sneg.card = p := by
    have h1 : (S0 ∪ Spos ∪ Sneg).card = S0.card + Spos.card + Sneg.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpart_disj02, hpart_disj12⟩),
        Finset.card_union_of_disjoint hpart_disj01]
    rw [← h1, hpart_union, Finset.card_univ, hcard]
  -- Count EqSet = {(x, y) | W.Equation x y}
  let EqSet := Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)
  let NsSet := Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)
  have hEq_card : EqSet.card = S0.card + 2 * Spos.card := by
    have hfiber : ∀ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card =
        if x ∈ S0 then 1 else if x ∈ Spos then 2 else 0 := by
      intro x
      have hbij : (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card =
          (Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x)).card := by
        refine Finset.card_bij (fun y _ => 2 * y + W.a₁ * x + W.a₃) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hcomp_sq x y).mp (Finset.mem_filter.mp hy).2⟩
        · intro y₁ _ y₂ _ heq
          have hsub : 2 * (y₁ - y₂) = 0 := by linear_combination heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2_ne)
        · intro u hu
          refine ⟨(u - W.a₁ * x - W.a₃) / 2, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_sq x _).mpr ?_⟩
            have hlin : 2 * ((u - W.a₁ * x - W.a₃) / 2) + W.a₁ * x + W.a₃ = u := by
              rw [mul_div_cancel₀ _ h2_ne]; ring
            rw [hlin]
            exact (Finset.mem_filter.mp hu).2
          · rw [mul_div_cancel₀ _ h2_ne]; ring
      rw [hbij]
      by_cases hx0 : x ∈ S0
      · rw [if_pos hx0]
        have hfx0 : f.eval x = 0 := (Finset.mem_filter.mp hx0).2
        have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = {0} := by
          ext u; simp [hfx0]
        rw [hset, Finset.card_singleton]
      · rw [if_neg hx0]
        have hfx_ne : f.eval x ≠ 0 := by simpa [S0] using hx0
        by_cases hx1 : x ∈ Spos
        · rw [if_pos hx1]
          have hfx1 : (f.eval x) ^ h = 1 := (Finset.mem_filter.mp hx1).2
          obtain ⟨u₀, hu₀⟩ := (euler_criterion_field hp (by omega) hcard hfx_ne).2.mpr hfx1
          have hu₀_ne : u₀ ≠ 0 := by intro h; subst h; simp at hu₀; exact hfx_ne hu₀.symm
          have hne_neg : u₀ ≠ -u₀ := by
            intro h; exact h2_ne (by
              have : 2 * u₀ = 0 := by linear_combination h
              exact (mul_eq_zero.mp this).resolve_right hu₀_ne)
          have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = {u₀, -u₀} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hu₀, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, Finset.card_pair hne_neg]
        · rw [if_neg hx1]
          have hno : ¬ ∃ u : κ, u ^ 2 = f.eval x := by
            intro hex
            have h1 := (euler_criterion_field hp (by omega) hcard hfx_ne).2.mp hex
            exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hu; exact hno ⟨u, hu⟩
          rw [hset, Finset.card_empty]
    have hEq_sum : EqSet.card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hEq_sum]
    simp_rw [hfiber]
    have hsum1 : ∑ x : κ, (if x ∈ S0 then 1 else if x ∈ Spos then 2 else 0) =
        ∑ x : κ, ((if x ∈ S0 then 1 else 0) + (if x ∈ Spos then 2 else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : x ∈ S0
      · have h1 : x ∉ Spos := Finset.disjoint_left.mp hpart_disj01 h0
        simp [h0, h1]
      · simp [h0]
    rw [hsum1, Finset.sum_add_distrib]
    simp [Finset.sum_ite_mem, mul_comm]
  -- Bound singular points |EqSet \ NsSet| ≤ S0.card ≤ 3
  have hNs_sub : NsSet ⊆ EqSet := fun xy hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hsing_le : (EqSet \ NsSet).card ≤ S0.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro xy hxy
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hxy) with ⟨heq, hns⟩
      have heq' : W.toAffine.Equation xy.1 xy.2 := (Finset.mem_filter.mp heq).2
      have hns' : ¬ W.toAffine.Nonsingular xy.1 xy.2 := by simpa [NsSet] using hns
      rw [W.toAffine.nonsingular_iff'] at hns'
      have hy0 : 2 * xy.2 + W.a₁ * xy.1 + W.a₃ = 0 := by
        by_contra hne
        exact hns' ⟨heq', Or.inr hne⟩
      have hfx0 : f.eval xy.1 = 0 := by
        have hsq := (hcomp_sq xy.1 xy.2).mp heq'
        rw [hy0, zero_pow (by decide : 2 ≠ 0)] at hsq
        exact hsq.symm
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx0⟩)
    · intro a ha b hb hfst
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp ha) with ⟨heqa, hnsa⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hb) with ⟨heqb, hnsb⟩
      have hya : 2 * a.2 + W.a₁ * a.1 + W.a₃ = 0 := by
        by_contra hne
        have hns' : ¬ W.toAffine.Nonsingular a.1 a.2 := by simpa [NsSet] using hnsa
        exact hns' ((W.toAffine.nonsingular_iff' a.1 a.2).mpr ⟨(Finset.mem_filter.mp heqa).2, Or.inr hne⟩)
      have hyb : 2 * b.2 + W.a₁ * b.1 + W.a₃ = 0 := by
        by_contra hne
        have hns' : ¬ W.toAffine.Nonsingular b.1 b.2 := by simpa [NsSet] using hnsb
        exact hns' ((W.toAffine.nonsingular_iff' b.1 b.2).mpr ⟨(Finset.mem_filter.mp heqb).2, Or.inr hne⟩)
      have h2y : 2 * (a.2 - b.2) = 0 := by
        have hab1 : a.1 = b.1 := hfst
        rw [hab1] at hya
        linear_combination hya - hyb
      exact Prod.ext hfst (sub_eq_zero.mp ((mul_eq_zero.mp h2y).resolve_left h2_ne))
  have hNs_Eq : NsSet.card + (EqSet \ NsSet).card = EqSet.card :=
    add_comm (EqSet \ NsSet).card NsSet.card ▸ Finset.card_sdiff_add_card_eq_card hNs_sub
  -- Apply Stepanov to Spos and Sneg
  let K := Nat.sqrt p
  let M := 2 * K - 26
  have hK30 : 30 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hM_gt_sqrt : Real.sqrt (p : ℝ) < (M : ℝ) := by
    have hlt_nat : p < (K + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt p
      rw [sq]; exact this
    have hlt_R : (p : ℝ) < ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt_nat
    have hsq_lt : Real.sqrt (p : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hlt_R
    have hKM_R : ((K + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show K + 1 ≤ M by dsimp [M]; omega)
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hM_gt_sqrt
  have hSpos_bd := stepanov_cubic_bound hp hp900 hcard hf_deg (Or.inl rfl)
  have hSneg_bd := stepanov_cubic_bound hp hp900 hcard hf_deg (Or.inr rfl)
  have h28 : ∀ n : ℕ, 2 * M * n ≤ M * p + 28 * p →
      2 * (n : ℝ) - (p : ℝ) ≤ 28 * Real.sqrt (p : ℝ) := by
    intro n hn
    have hnR : 2 * (M : ℝ) * (n : ℝ) ≤ (M : ℝ) * (p : ℝ) + 28 * (p : ℝ) := by
      exact_mod_cast hn
    have hmul : (M : ℝ) * (2 * (n : ℝ) - (p : ℝ)) ≤ 28 * (p : ℝ) := by linarith
    have hp_eq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
    have hle2 : 28 * (p : ℝ) ≤ (M : ℝ) * (28 * Real.sqrt (p : ℝ)) := by
      conv_lhs => rw [hp_eq]
      have : 0 ≤ 28 * Real.sqrt (p : ℝ) := by positivity
      nlinarith [hM_gt_sqrt]
    have : (M : ℝ) * (2 * (n : ℝ) - (p : ℝ)) ≤ (M : ℝ) * (28 * Real.sqrt (p : ℝ)) :=
      hmul.trans hle2
    exact le_of_mul_le_mul_left this hM_pos
  have hpos_R := h28 Spos.card hSpos_bd
  have hneg_R := h28 Sneg.card hSneg_bd
  have hsqrt_ge : (30 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)]
    exact_mod_cast (show 30 ^ 2 ≤ p by omega)
  rw [card_point_eq_one_add W]
  have hpart_R : (S0.card : ℝ) + (Spos.card : ℝ) + (Sneg.card : ℝ) = (p : ℝ) := by
    exact_mod_cast hpart_sum
  have hEq_R : (EqSet.card : ℝ) = (S0.card : ℝ) + 2 * (Spos.card : ℝ) := by
    exact_mod_cast hEq_card
  have hS0_R : (S0.card : ℝ) ≤ 3 := by exact_mod_cast hS0_le
  have hdiff_R : (EqSet.card : ℝ) - (NsSet.card : ℝ) ≤ 3 := by
    have : EqSet.card - NsSet.card ≤ 3 := by omega
    have hle : NsSet.card ≤ EqSet.card := by omega
    have hcast : ((EqSet.card - NsSet.card : ℕ) : ℝ) = (EqSet.card : ℝ) - (NsSet.card : ℝ) :=
      Nat.cast_sub hle
    have : ((EqSet.card - NsSet.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  have hNs_le_Eq : (NsSet.card : ℝ) ≤ (EqSet.card : ℝ) := by exact_mod_cast (show NsSet.card ≤ EqSet.card by omega)
  push_cast
  rw [abs_le]
  constructor <;> linarith


/- ### Part 4: Number-field Euler product and `LSeries_analyticOnNhd` -/

-- 1. Residue field cardinality equals Ideal.absNorm v.asIdeal
lemma residueField_card_eq_absNorm {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
  let Ov := v.adicCompletionIntegers K
  let κ := IsLocalRing.ResidueField Ov
  let φ : 𝓞 K →+* κ := (IsLocalRing.residue Ov).comp (algebraMap (𝓞 K) Ov)
  have hval_alg : ∀ r : 𝓞 K, Valued.v ((algebraMap (𝓞 K) Ov r).1) = v.intValuation r := by
    intro r
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.adicCompletion.valued_coe, v.valuation_of_algebraMap]
  have hker : RingHom.ker φ = v.asIdeal := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue Ov (algebraMap (𝓞 K) Ov r) = 0 ↔ r ∈ v.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      hval_alg, v.intValuation_eq_one_iff, not_not]
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    have hnhds := (Valued.mem_nhds (s := {w : v.adicCompletion K |
        (Valued.v : Valuation (v.adicCompletion K) _).restrict (w - y.1) < 1}) (x := y.1)).mpr
      ⟨1, fun w hw => hw⟩
    obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := (v.denseRange_algebraMap K).inter_nhds_nonempty hnhds
    have hxy' : Valued.v (algebraMap K (v.adicCompletion K) x - y.1) < 1 := by
      have h1 := (Valuation.restrict_lt_iff_lt_embedding
        (v := (Valued.v : Valuation (v.adicCompletion K) _))).mp hxy
      rwa [map_one] at h1
    have hx_val : v.valuation K x = Valued.v (algebraMap K (v.adicCompletion K) x) := by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.adicCompletion.valued_coe]
      rfl
    have hx1 : v.valuation K x ≤ 1 := by
      rw [hx_val]
      have hdecomp : algebraMap K (v.adicCompletion K) x =
          (algebraMap K (v.adicCompletion K) x - y.1) + y.1 := by ring
      rw [hdecomp]
      exact (Valued.v.map_add _ _).trans (max_le hxy'.le y.2)
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx1 1
    have ha_val : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - x)) < 1 := by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.adicCompletion.valued_coe]
      exact ha
    have hdiff_lt : Valued.v ((algebraMap (𝓞 K) Ov a - y).1) < 1 := by
      have hsplit : (algebraMap (𝓞 K) Ov a - y).1 =
          algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - x) +
            (algebraMap K (v.adicCompletion K) x - y.1) := by
        change algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - y.1 = _
        rw [map_sub]
        ring
      rw [hsplit]
      exact Valued.v.map_add_lt ha_val hxy'
    have hmem_max : algebraMap (𝓞 K) Ov a - y ∈ IsLocalRing.maximalIdeal Ov := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact hdiff_lt.ne
    refine ⟨a, ?_⟩
    change IsLocalRing.residue Ov (algebraMap (𝓞 K) Ov a) = IsLocalRing.residue Ov y
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hmem_max
  let eqv : (𝓞 K ⧸ RingHom.ker φ) ≃+* κ := RingHom.quotientKerEquivOfSurjective hsurj
  rw [← Nat.card_congr eqv.toEquiv, hker, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

-- 2. Prime-power decomposition of absNorm and fiber bound <= finrank
lemma absNorm_prime_pow_info {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    let q := Ideal.absNorm v.asIdeal
    let p := q.minFac
    1 < q ∧ p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ (∃ m : ℕ, 1 ≤ m ∧ q = p ^ m) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p₀, n₀, hn₀, hp₀_mem, hp₀_prime, habs⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  intro q p
  have hq_eq : q = p₀ ^ n₀ := habs
  have hq1 : 1 < q := by
    rw [hq_eq]
    exact one_lt_pow₀ hp₀_prime.one_lt hn₀.ne'
  have hp_prime : p.Prime := Nat.minFac_prime hq1.ne'
  have hp_dvd_q : p ∣ p₀ ^ n₀ := hq_eq ▸ Nat.minFac_dvd q
  have hp_eq : p = p₀ :=
    (Nat.prime_dvd_prime_iff_eq hp_prime hp₀_prime).mp (hp_prime.dvd_of_dvd_pow hp_dvd_q)
  refine ⟨hq1, hp_prime, hp_eq ▸ hp₀_mem, n₀, hn₀, ?_⟩
  rw [hp_eq, hq_eq]

lemma card_places_minFac_eq_le {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ)
    (hS : ∀ v ∈ S, (Ideal.absNorm v.asIdeal).minFac = p) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨_, hp_prime, _, _⟩ := absNorm_prime_pow_info v₀
    rw [hS v₀ hv₀] at hp_prime
    let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
    have hdvd_each : ∀ v ∈ S, v.asIdeal ∣ I := by
      intro v hv
      obtain ⟨_, _, hp_mem, _⟩ := absNorm_prime_pow_info v
      rw [hS v hv] at hp_mem
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hp_mem
    have hcop : Set.Pairwise (S : Set (HeightOneSpectrum (𝓞 K)))
        (fun v₁ v₂ => IsCoprime v₁.asIdeal v₂.asIdeal) := by
      intro v₁ _ v₂ _ hne12
      have hmax1 : v₁.asIdeal.IsMaximal := v₁.isMaximal
      have hmax2 : v₂.asIdeal.IsMaximal := v₂.isMaximal
      have hne_id : v₁.asIdeal ≠ v₂.asIdeal := fun h => hne12 (HeightOneSpectrum.ext h)
      rw [Ideal.isCoprime_iff_sup_eq]
      exact hmax1.coprime_of_ne hmax2 hne_id
    have hprod_dvd : (∏ v ∈ S, v.asIdeal) ∣ I :=
      Finset.prod_dvd_of_coprime hcop hdvd_each
    have hnorm_dvd : (∏ v ∈ S, Ideal.absNorm v.asIdeal) ∣ Ideal.absNorm I := by
      rw [← map_prod Ideal.absNorm]
      exact map_dvd Ideal.absNorm hprod_dvd
    have hnorm_I : Ideal.absNorm I = p ^ Module.finrank ℤ (𝓞 K) := by
      dsimp [I]
      rw [Ideal.absNorm_span_singleton]
      have halg : ((p : 𝓞 K)) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
      rw [halg, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hnorm_I] at hnorm_dvd
    have hprod_le : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℤ (𝓞 K) :=
      Nat.le_of_dvd (pow_pos hp_prime.pos _) hnorm_dvd
    have hpow_le : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod' fun v hv => ?_
      obtain ⟨_, _, _, m, hm1, hqm⟩ := absNorm_prime_pow_info v
      rw [hS v hv] at hqm
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp_prime.pos hm1
        _ = Ideal.absNorm v.asIdeal := hqm.symm
    exact (Nat.pow_le_pow_iff_right hp_prime.one_lt).mp (hpow_le.trans hprod_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

-- 3. Partial Dirichlet sum submultiplicativity
noncomputable def partialAbsSum (σ : ℝ) (M : ℕ) (f : ArithmeticFunction ℤ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, |(f n : ℝ)| / (n : ℝ) ^ σ

lemma partialAbsSum_nonneg (σ : ℝ) (M : ℕ) (f : ArithmeticFunction ℤ) :
    0 ≤ partialAbsSum σ M f :=
  Finset.sum_nonneg fun n _ => div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma partialAbsSum_one_le (σ : ℝ) (M : ℕ) :
    partialAbsSum σ M 1 ≤ 1 := by
  unfold partialAbsSum
  by_cases hM : 1 ≤ M
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1
      simp [hn1]
    · intro hnot
      exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)).elim
  · have hemp : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num

lemma partialAbsSum_mul_le (σ : ℝ) (M : ℕ) (f₁ f₂ : ArithmeticFunction ℤ) :
    partialAbsSum σ M (f₁ * f₂) ≤ partialAbsSum σ M f₁ * partialAbsSum σ M f₂ := by
  unfold partialAbsSum
  let term (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ := |(f n : ℝ)| / (n : ℝ) ^ σ
  have hterm_nn : ∀ f n, 0 ≤ term f n := fun f n =>
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let P2 : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  have hrhs : (∑ a ∈ Finset.Icc 1 M, term f₁ a) * (∑ b ∈ Finset.Icc 1 M, term f₂ b) =
      ∑ p ∈ P2, term f₁ p.1 * term f₂ p.2 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  change ∑ n ∈ Finset.Icc 1 M, term (f₁ * f₂) n ≤ _
  rw [hrhs]
  have hpoint : ∀ n ∈ Finset.Icc 1 M,
      term (f₁ * f₂) n ≤ ∑ p ∈ P2.filter (fun p => p.1 * p.2 = n), term f₁ p.1 * term f₂ p.2 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hn_pos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    have hconv : |(↑((f₁ * f₂) n) : ℝ)| ≤
        ∑ p ∈ n.divisorsAntidiagonal, |(f₁ p.1 : ℝ)| * |(f₂ p.2 : ℝ)| := by
      rw [ArithmeticFunction.mul_apply, Int.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Int.cast_mul, abs_mul]
    have hdiv : term (f₁ * f₂) n ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|(f₁ p.1 : ℝ)| * |(f₂ p.2 : ℝ)|) / (n : ℝ) ^ σ := by
      dsimp [term]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hconv hn_pos.le
    have hset : n.divisorsAntidiagonal = P2.filter (fun p => p.1 * p.2 = n) := by
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, P2, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hab, _⟩
        have ha0 : a ≠ 0 := by intro h; subst h; simp at hab; omega
        have hb0 : b ≠ 0 := by intro h; subst h; simp at hab; omega
        have haM : a ≤ M := (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb0)).trans (hab.trans_le hnM)
        have hbM : b ≤ M := (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha0)).trans (hab.trans_le hnM)
        exact ⟨⟨⟨Nat.pos_of_ne_zero ha0, haM⟩, ⟨Nat.pos_of_ne_zero hb0, hbM⟩⟩, hab⟩
      · rintro ⟨_, hab⟩
        exact ⟨hab, by omega⟩
    refine hdiv.trans ?_
    rw [hset]
    refine Finset.sum_le_sum fun p hp => ?_
    have hab : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
    have hden : (n : ℝ) ^ σ = (p.1 : ℝ) ^ σ * (p.2 : ℝ) ^ σ := by
      rw [← hab, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    dsimp [term]
    rw [hden, div_mul_div_comm]
  calc ∑ n ∈ Finset.Icc 1 M, term (f₁ * f₂) n
      ≤ ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ P2.filter (fun p => p.1 * p.2 = n), term f₁ p.1 * term f₂ p.2 :=
        Finset.sum_le_sum hpoint
    _ = ∑ p ∈ P2.filter (fun p => p.1 * p.2 ∈ Finset.Icc 1 M), term f₁ p.1 * term f₂ p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (t := Finset.Icc 1 M) (fun p hp => (Finset.mem_filter.mp hp).2)]
        refine Finset.sum_congr rfl fun n hn => ?_
        congr 1
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hp, heq⟩ => ⟨⟨hp, heq ▸ hn⟩, heq⟩, fun ⟨⟨hp, _⟩, heq⟩ => ⟨hp, heq⟩⟩
    _ ≤ ∑ p ∈ P2, term f₁ p.1 * term f₂ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
          mul_nonneg (hterm_nn f₁ p.1) (hterm_nn f₂ p.2)

lemma partialAbsSum_prod_le {ι : Type*} (σ : ℝ) (M : ℕ) (V : Finset ι)
    (loc : ι → ArithmeticFunction ℤ) :
    partialAbsSum σ M (∏ v ∈ V, loc v) ≤ ∏ v ∈ V, max 1 (partialAbsSum σ M (loc v)) := by
  induction V using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact partialAbsSum_one_le σ M
  | insert v V' hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    calc partialAbsSum σ M (loc v * ∏ w ∈ V', loc w)
        ≤ partialAbsSum σ M (loc v) * partialAbsSum σ M (∏ w ∈ V', loc w) :=
          partialAbsSum_mul_le σ M _ _
      _ ≤ max 1 (partialAbsSum σ M (loc v)) * ∏ w ∈ V', max 1 (partialAbsSum σ M (loc w)) :=
          mul_le_mul (le_max_right _ _) ih (partialAbsSum_nonneg _ _ _) (by positivity)

lemma partialAbsSum_ofPowerSeries_le {q : ℕ} (hq1 : 1 < q) (g : PowerSeries ℤ)
    (hg0 : g.constantCoeff = 1) (σ : ℝ) (M : ℕ) :
    partialAbsSum σ M (ArithmeticFunction.ofPowerSeries q g) ≤
      ∑ k ∈ Finset.range (M + 1), |((PowerSeries.coeff k g : ℤ) : ℝ)| / (q : ℝ) ^ ((k : ℝ) * σ) := by
  unfold partialAbsSum
  let loc := ArithmeticFunction.ofPowerSeries q g
  let term (n : ℕ) : ℝ := |(loc n : ℝ)| / (n : ℝ) ^ σ
  have hterm_nn : ∀ n, 0 ≤ term n := fun n =>
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let T : Finset ℕ := (Finset.range (M + 1)).image (fun k => q ^ k)
  have hzero_outside : ∀ n ∈ Finset.Icc 1 M, n ∉ T → term n = 0 := by
    intro n hn hnT
    have hn_no_pow : ¬ ∃ k : ℕ, q ^ k = n := by
      rintro ⟨k, rfl⟩
      rcases Finset.mem_Icc.mp hn with ⟨_, hkM⟩
      have hk_lt : k < M + 1 :=
        lt_of_lt_of_le (Nat.lt_pow_self hq1) (hkM.trans (Nat.le_succ M))
      exact hnT (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩)
    have hloc0 : loc n = 0 := by
      dsimp [loc]
      rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hn_no_pow]
      rfl
    dsimp [term]
    rw [hloc0]; simp
  have hsub : ∑ n ∈ Finset.Icc 1 M, term n ≤ ∑ n ∈ T, term n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun n => n ∈ T)]
    have h2 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n ∈ T), term n = 0 :=
      Finset.sum_eq_zero fun n hn =>
        hzero_outside n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
    rw [h2, add_zero]
    have hsubT : (Finset.Icc 1 M).filter (fun n => n ∈ T) ⊆ T :=
      fun n hn => (Finset.mem_filter.mp hn).2
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubT fun n _ _ => hterm_nn n
  refine hsub.trans_eq ?_
  rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hq1 h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [term, loc]
  cases k with
  | zero =>
    have hc0 : PowerSeries.coeff 0 g = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact hg0
    rw [pow_zero, ArithmeticFunction.ofPowerSeries_apply_one, hg0, hc0]
    simp
  | succ m =>
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hq1, Nat.cast_pow,
      ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg q)]

lemma geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 + 2 * r := by
  have h1 : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1)
    linarith
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  have hbound : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by linarith
  have hmul : (1 - r) * (1 + 2 * r) = 1 + r - 2 * r ^ 2 := by ring
  have hquad : 1 ≤ 1 + r - 2 * r ^ 2 := by nlinarith
  have hle : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r) * (1 + 2 * r) := by linarith
  exact le_of_mul_le_mul_left hle (by linarith)

lemma weighted_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have htele : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k =
      (∑ k ∈ Finset.range (N + 1), q ^ k) - ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih,
        Finset.sum_range_succ (fun k => q ^ k) (m + 1)]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hgeom : (1 - q) * ∑ k ∈ Finset.range (N + 1), q ^ k = 1 - q ^ (N + 1) := by
    have := geom_sum_mul q (N + 1)
    linarith
  have hgeom_le : ∑ k ∈ Finset.range (N + 1), q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q, mul_comm, hgeom]
    linarith [pow_nonneg hq0 (N + 1)]
  have htail_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * q ^ (N + 1) := by positivity
  have hstep : (1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) := by
    linarith
  rw [le_div_iff₀ (pow_pos h1q 2)]
  have h1 : (1 - q) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 := by
    have : (1 - q) * (1 / (1 - q)) = 1 := mul_one_div_cancel h1q.ne'
    calc (1 - q) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k
        = (1 - q) * ((1 - q) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * q ^ k) := by ring
      _ ≤ (1 - q) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hstep h1q.le
      _ = 1 := this
  linarith

lemma add_one_le_two_pow : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := add_one_le_two_pow k
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ]
    linarith

lemma LSeriesSummable_of_gt_three_halves_from_bounds
    {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (hbounds : ∀ v : HeightOneSpectrum (𝓞 K),
      let q := Ideal.absNorm v.asIdeal
      let g := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
      (∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k) ∧
      (q.Prime → 900 ≤ q → ∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ (36 * Real.sqrt (q : ℝ)) ^ k))
    {σ : ℝ} (hσ : (3 / 2 : ℝ) < σ) :
    LSeriesSummable ((↑) ∘ E.LFunction) (σ : ℂ) := by
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v => Ideal.absNorm v.asIdeal
  let g : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let loc : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 K),
      (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_absNorm v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v =>
    PowerSeries.constantCoeff_invOfUnit _ 1
  set δ : ℝ := σ - 3 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htend : Filter.Tendsto (fun n : ℕ => 36 * (n : ℝ) ^ (-(1 / 2 + δ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 + δ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 1 / 2 + δ by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul 36
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let Q₁ : ℕ := max 900 Q₀
  have hQ₁_900 : 900 ≤ Q₁ := le_max_left 900 Q₀
  have hQ₁_small : ∀ x : ℕ, Q₁ ≤ x → 36 * (x : ℝ) ^ (-(1 / 2 + δ)) ≤ 1 / 2 := fun x hx =>
    (hQ₀ x ((le_max_right 900 Q₀).trans hx)).le
  have hpsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let SmallV : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R := 𝓞 K) Q₁).toFinset
  let Csmall : ℝ := ∏ v ∈ SmallV, (1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2)
  let d : ℕ := Module.finrank ℤ (𝓞 K)
  let B : ℝ := Csmall * Real.exp (72 * (d : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹)
  have hCsmall_nn : 0 ≤ Csmall := Finset.prod_nonneg fun _ _ => by positivity
  have hnorm_summ : Summable (fun n : ℕ => ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖) := by
    refine summable_of_sum_le (c := B) (fun n => norm_nonneg _) fun s => ?_
    let s' : Finset ℕ := s.filter (fun n => n ≠ 0)
    have hs_eq : ∑ n ∈ s, ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖ =
        ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun n => ¬ n ≠ 0),
          ‖LSeries.term ((↑) ∘ E.LFunction) (σ : ℂ) n‖ = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
        subst hn0; simp [LSeries.term_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      rw [LSeries.term_of_ne_zero hn0, Function.comp_apply, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
    rw [hs_eq]
    let M : ℕ := s'.sup id + 1
    have hs'_sub : s' ⊆ Finset.Icc 1 M := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnM : n ≤ M := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hnM⟩
    have hev_all : ∀ᶠ V : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
        ∀ n ∈ Finset.Icc 1 M, (∏ v ∈ V, loc v) n = E.LFunction n := by
      rw [Filter.eventually_all_finset]
      intro n _
      rw [hL_eq]
      exact ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const n
    obtain ⟨V, hV⟩ := hev_all.exists
    have hstep1 : ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ ≤
        partialAbsSum σ M (∏ v ∈ V, loc v) := by
      calc ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ
          ≤ ∑ n ∈ Finset.Icc 1 M, |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hs'_sub fun n _ _ =>
              div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = partialAbsSum σ M (∏ v ∈ V, loc v) := by
            unfold partialAbsSum
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hV n hn]
    have hstep2 : partialAbsSum σ M (∏ v ∈ V, loc v) ≤
        ∏ v ∈ V, max 1 (partialAbsSum σ M (loc v)) :=
      partialAbsSum_prod_le σ M V loc
    let Vsmall : Finset (HeightOneSpectrum (𝓞 K)) := V.filter (fun v => q v ≤ Q₁)
    let Vlarge : Finset (HeightOneSpectrum (𝓞 K)) := V.filter (fun v => ¬ q v ≤ Q₁)
    have hV_split : ∏ v ∈ V, max 1 (partialAbsSum σ M (loc v)) =
        (∏ v ∈ Vsmall, max 1 (partialAbsSum σ M (loc v))) *
        (∏ v ∈ Vlarge, max 1 (partialAbsSum σ M (loc v))) :=
      (Finset.prod_filter_mul_prod_filter_not V (fun v => q v ≤ Q₁) _).symm
    have hge1_small : ∀ v : HeightOneSpectrum (𝓞 K),
        (1 : ℝ) ≤ 1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2 := by
      intro v
      have hqv1 : 1 < q v := (absNorm_prime_pow_info v).1
      have hqvR : (1 : ℝ) < (q v : ℝ) := by exact_mod_cast hqv1
      have hq0 : 0 ≤ (q v : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
      have hq1 : (q v : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqvR (by linarith)
      have h1q_pos : 0 < 1 - (q v : ℝ) ^ (1 - σ) := by linarith
      exact (one_le_div (pow_pos h1q_pos 2)).mpr (by nlinarith)
    have hsmall_le : ∏ v ∈ Vsmall, max 1 (partialAbsSum σ M (loc v)) ≤ Csmall := by
      have hsub_sv : Vsmall ⊆ SmallV := by
        intro v hv
        exact (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R := 𝓞 K) Q₁).mem_toFinset.mpr
          (Finset.mem_filter.mp hv).2
      have hfac_sv : ∀ v ∈ Vsmall,
          max 1 (partialAbsSum σ M (loc v)) ≤ 1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2 := by
        intro v _
        refine max_le (hge1_small v) ?_
        have hqv1 : 1 < q v := (absNorm_prime_pow_info v).1
        have hqvR : (1 : ℝ) < (q v : ℝ) := by exact_mod_cast hqv1
        have hqv_pos : (0 : ℝ) < (q v : ℝ) := by linarith
        have hq0 : 0 ≤ (q v : ℝ) ^ (1 - σ) := Real.rpow_nonneg hqv_pos.le _
        have hq1 : (q v : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqvR (by linarith)
        refine (partialAbsSum_ofPowerSeries_le hqv1 (g v) (hg_const v) σ M).trans ?_
        refine (Finset.sum_le_sum fun k _ => ?_).trans (weighted_geom_sum_le hq0 hq1 M)
        have hb1 := (hbounds v).1 k
        have hden_pos : 0 < (q v : ℝ) ^ ((k : ℝ) * σ) := Real.rpow_pos_of_pos hqv_pos _
        have hpow_eq : (q v : ℝ) ^ k / (q v : ℝ) ^ ((k : ℝ) * σ) = ((q v : ℝ) ^ (1 - σ)) ^ k := by
          rw [← Real.rpow_natCast (q v : ℝ) k, ← Real.rpow_sub hqv_pos,
            ← Real.rpow_natCast ((q v : ℝ) ^ (1 - σ)) k, ← Real.rpow_mul hqv_pos.le]
          congr 1; ring
        calc |((PowerSeries.coeff k (g v) : ℤ) : ℝ)| / (q v : ℝ) ^ ((k : ℝ) * σ)
            ≤ (((k + 1 : ℕ) : ℝ) * (q v : ℝ) ^ k) / (q v : ℝ) ^ ((k : ℝ) * σ) :=
              div_le_div_of_nonneg_right hb1 hden_pos.le
          _ = ((k + 1 : ℕ) : ℝ) * ((q v : ℝ) ^ k / (q v : ℝ) ^ ((k : ℝ) * σ)) := by ring
          _ = ((k + 1 : ℕ) : ℝ) * ((q v : ℝ) ^ (1 - σ)) ^ k := by rw [hpow_eq]
      calc ∏ v ∈ Vsmall, max 1 (partialAbsSum σ M (loc v))
          ≤ ∏ v ∈ Vsmall, (1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2) :=
            Finset.prod_le_prod (fun _ _ => by positivity) hfac_sv
        _ ≤ Csmall := by
            dsimp [Csmall]
            rw [← Finset.prod_sdiff hsub_sv]
            refine le_mul_of_one_le_left
              (Finset.prod_nonneg fun v _ => le_trans zero_le_one (hge1_small v)) ?_
            exact Finset.one_le_prod fun v _ => hge1_small v
    have hlarge_le : ∏ v ∈ Vlarge, max 1 (partialAbsSum σ M (loc v)) ≤
        Real.exp (72 * (d : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) := by
      have hfac_lv : ∀ v ∈ Vlarge,
          max 1 (partialAbsSum σ M (loc v)) ≤
            Real.exp (72 * (((q v).minFac : ℝ) ^ (1 + δ))⁻¹) := by
        intro v hv
        have hqv_gt : Q₁ < q v := not_le.mp (Finset.mem_filter.mp hv).2
        have hqv_Q₁ : Q₁ ≤ q v := hqv_gt.le
        have hqv_900 : 900 ≤ q v := hQ₁_900.trans hqv_Q₁
        obtain ⟨hqv1, hp_prime, _, m, hm1, hqm⟩ := absNorm_prime_pow_info v
        set p : ℕ := (q v).minFac
        have hqv_pos : (0 : ℝ) < (q v : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hqv1)
        have hqv_ge1 : (1 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hqv1.le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
        refine max_le (Real.one_le_exp (by positivity)) ?_
        refine (partialAbsSum_ofPowerSeries_le hqv1 (g v) (hg_const v) σ M).trans ?_
        by_cases hqp : (q v).Prime
        · have hp_eq_qv : p = q v := Nat.Prime.minFac_eq hqp
          let r : ℝ := 36 * (q v : ℝ) ^ (-(1 + δ))
          have hr0 : 0 ≤ r := by dsimp [r]; positivity
          have hr_half : r ≤ 1 / 2 := by
            have hle_exp : (q v : ℝ) ^ (-(1 + δ)) ≤ (q v : ℝ) ^ (-(1 / 2 + δ)) :=
              Real.rpow_le_rpow_of_exponent_le hqv_ge1 (by linarith)
            calc r = 36 * (q v : ℝ) ^ (-(1 + δ)) := rfl
              _ ≤ 36 * (q v : ℝ) ^ (-(1 / 2 + δ)) := mul_le_mul_of_nonneg_left hle_exp (by norm_num)
              _ ≤ 1 / 2 := hQ₁_small (q v) hqv_Q₁
          have hsum_r : ∑ k ∈ Finset.range (M + 1),
              |((PowerSeries.coeff k (g v) : ℤ) : ℝ)| / (q v : ℝ) ^ ((k : ℝ) * σ) ≤
              ∑ k ∈ Finset.range (M + 1), r ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hb2 := (hbounds v).2 hqp hqv_900 k
            have hden_pos : 0 < (q v : ℝ) ^ ((k : ℝ) * σ) := Real.rpow_pos_of_pos hqv_pos _
            have hpow_eq : (36 * Real.sqrt (q v : ℝ)) ^ k / (q v : ℝ) ^ ((k : ℝ) * σ) = r ^ k := by
              rw [mul_pow, mul_div_assoc, Real.sqrt_eq_rpow,
                ← Real.rpow_natCast ((q v : ℝ) ^ (1 / 2 : ℝ)),
                ← Real.rpow_mul hqv_pos.le, ← Real.rpow_sub hqv_pos]
              have hexp : (1 / 2 : ℝ) * (k : ℝ) - (k : ℝ) * σ = (-(1 + δ)) * (k : ℝ) := by
                dsimp [δ]; ring
              rw [hexp, Real.rpow_mul hqv_pos.le, Real.rpow_natCast, ← mul_pow]
            exact (div_le_div_of_nonneg_right hb2 hden_pos.le).trans_eq hpow_eq
          have h2r : 2 * r = 72 * ((p : ℝ) ^ (1 + δ))⁻¹ := by
            dsimp [r]
            rw [hp_eq_qv, Real.rpow_neg hqv_pos.le]
            ring
          calc ∑ k ∈ Finset.range (M + 1),
                |((PowerSeries.coeff k (g v) : ℤ) : ℝ)| / (q v : ℝ) ^ ((k : ℝ) * σ)
              ≤ ∑ k ∈ Finset.range (M + 1), r ^ k := hsum_r
            _ ≤ 1 + 2 * r := geom_sum_le_two_mul hr0 hr_half M
            _ ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
            _ = Real.exp (72 * ((p : ℝ) ^ (1 + δ))⁻¹) := by rw [h2r]
        · have hqm' : q v = p ^ m := hqm
          have hm2 : 2 ≤ m := by
            by_contra hlt2
            have hm_eq1 : m = 1 := by omega
            rw [hm_eq1, pow_one] at hqm'
            exact hqp (hqm'.symm ▸ hp_prime)
          let r : ℝ := 2 * (q v : ℝ) ^ (-(1 / 2 + δ))
          have hr0 : 0 ≤ r := by dsimp [r]; positivity
          have hr_half : r ≤ 1 / 2 := by
            have h36 := hQ₁_small (q v) hqv_Q₁
            have hnn : 0 ≤ (q v : ℝ) ^ (-(1 / 2 + δ)) := by positivity
            dsimp [r]
            linarith
          have hsum_r : ∑ k ∈ Finset.range (M + 1),
              |((PowerSeries.coeff k (g v) : ℤ) : ℝ)| / (q v : ℝ) ^ ((k : ℝ) * σ) ≤
              ∑ k ∈ Finset.range (M + 1), r ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hb1 := (hbounds v).1 k
            have h2k : (((k + 1 : ℕ) : ℝ) * (q v : ℝ) ^ k) ≤ (2 * (q v : ℝ)) ^ k := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (add_one_le_two_pow k) (by positivity)
            have hden_pos : 0 < (q v : ℝ) ^ ((k : ℝ) * σ) := Real.rpow_pos_of_pos hqv_pos _
            have hpow_eq : (2 * (q v : ℝ)) ^ k / (q v : ℝ) ^ ((k : ℝ) * σ) = r ^ k := by
              rw [mul_pow, mul_div_assoc, ← Real.rpow_natCast (q v : ℝ) k,
                ← Real.rpow_sub hqv_pos]
              have hexp : (k : ℝ) - (k : ℝ) * σ = (-(1 / 2 + δ)) * (k : ℝ) := by
                dsimp [δ]; ring
              rw [hexp, Real.rpow_mul hqv_pos.le, Real.rpow_natCast, ← mul_pow]
            exact (div_le_div_of_nonneg_right (hb1.trans h2k) hden_pos.le).trans_eq hpow_eq
          have hp2_le_qv : (p : ℝ) ^ (2 : ℝ) ≤ (q v : ℝ) := by
            have hnat : p ^ 2 ≤ q v := by
              rw [hqm']
              exact Nat.pow_le_pow_right hp_prime.pos hm2
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact_mod_cast hnat
          have hqv_rpow_le : (q v : ℝ) ^ (-(1 / 2 + δ)) ≤ ((p : ℝ) ^ (1 + δ))⁻¹ := by
            have hpos_exp : 0 ≤ 1 / 2 + δ := by linarith
            have h1 : ((p : ℝ) ^ (2 : ℝ)) ^ (1 / 2 + δ) ≤ (q v : ℝ) ^ (1 / 2 + δ) :=
              Real.rpow_le_rpow (by positivity) hp2_le_qv hpos_exp
            have h2 : (p : ℝ) ^ (1 + δ) ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (1 / 2 + δ) := by
              rw [← Real.rpow_mul hp_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
            rw [Real.rpow_neg hqv_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _) (h2.trans h1)
          have h2r_le : 2 * r ≤ 72 * ((p : ℝ) ^ (1 + δ))⁻¹ := by
            dsimp [r]
            have hnn : 0 ≤ ((p : ℝ) ^ (1 + δ))⁻¹ := by positivity
            linarith
          calc ∑ k ∈ Finset.range (M + 1),
                |((PowerSeries.coeff k (g v) : ℤ) : ℝ)| / (q v : ℝ) ^ ((k : ℝ) * σ)
              ≤ ∑ k ∈ Finset.range (M + 1), r ^ k := hsum_r
            _ ≤ 1 + 2 * r := geom_sum_le_two_mul hr0 hr_half M
            _ ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
            _ ≤ Real.exp (72 * ((p : ℝ) ^ (1 + δ))⁻¹) := Real.exp_le_exp.mpr h2r_le
      have hprod_exp : ∏ v ∈ Vlarge, max 1 (partialAbsSum σ M (loc v)) ≤
          Real.exp (72 * ∑ v ∈ Vlarge, (((q v).minFac : ℝ) ^ (1 + δ))⁻¹) := by
        calc ∏ v ∈ Vlarge, max 1 (partialAbsSum σ M (loc v))
            ≤ ∏ v ∈ Vlarge, Real.exp (72 * (((q v).minFac : ℝ) ^ (1 + δ))⁻¹) :=
              Finset.prod_le_prod (fun _ _ => by positivity) hfac_lv
          _ = Real.exp (∑ v ∈ Vlarge, 72 * (((q v).minFac : ℝ) ^ (1 + δ))⁻¹) :=
              (Real.exp_sum _ _).symm
          _ = Real.exp (72 * ∑ v ∈ Vlarge, (((q v).minFac : ℝ) ^ (1 + δ))⁻¹) := by
              rw [Finset.mul_sum]
      rw [mul_assoc 72 (d : ℝ)]
      refine hprod_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      let Pimg : Finset ℕ := Vlarge.image (fun v => (q v).minFac)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : HeightOneSpectrum (𝓞 K) => (q v).minFac)
        (t := Pimg) (fun v hv => Finset.mem_image_of_mem _ hv)]
      have hfib_le : ∑ p ∈ Pimg, ∑ v ∈ Vlarge.filter (fun v => (q v).minFac = p),
            (((q v).minFac : ℝ) ^ (1 + δ))⁻¹ ≤
          ∑ p ∈ Pimg, (d : ℝ) * ((p : ℝ) ^ (1 + δ))⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcongr : ∑ v ∈ Vlarge.filter (fun v => (q v).minFac = p),
              (((q v).minFac : ℝ) ^ (1 + δ))⁻¹ =
            ∑ _v ∈ Vlarge.filter (fun v => (q v).minFac = p), ((p : ℝ) ^ (1 + δ))⁻¹ := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [(Finset.mem_filter.mp hv).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (Vlarge.filter (fun v => (q v).minFac = p)).card ≤ d :=
          card_places_minFac_eq_le _ p fun v hv => (Finset.mem_filter.mp hv).2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      calc ∑ p ∈ Pimg, ∑ v ∈ Vlarge.filter (fun v => (q v).minFac = p),
              (((q v).minFac : ℝ) ^ (1 + δ))⁻¹
          ≤ ∑ p ∈ Pimg, (d : ℝ) * ((p : ℝ) ^ (1 + δ))⁻¹ := hfib_le
        _ = (d : ℝ) * ∑ p ∈ Pimg, ((p : ℝ) ^ (1 + δ))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (d : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹ :=
            mul_le_mul_of_nonneg_left (hpsumm.sum_le_tsum Pimg fun _ _ => by positivity) (by positivity)
    calc ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ
        ≤ ∏ v ∈ V, max 1 (partialAbsSum σ M (loc v)) := hstep1.trans hstep2
      _ = (∏ v ∈ Vsmall, max 1 (partialAbsSum σ M (loc v))) *
          (∏ v ∈ Vlarge, max 1 (partialAbsSum σ M (loc v))) := hV_split
      _ ≤ B := mul_le_mul hsmall_le hlarge_le (Finset.prod_nonneg fun _ _ => by positivity) hCsmall_nn
  exact hnorm_summ.of_norm



private lemma localPowerSeries_coeff_bounds {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    let q : ℕ := Ideal.absNorm v.asIdeal
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    (∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k) ∧
    (q.Prime → 900 ≤ q → ∀ k : ℕ, |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ (36 * Real.sqrt (q : ℝ)) ^ k) := by
  classical
  intro q g
  have hq_gt1 : 1 < q := (absNorm_prime_pow_info v).1
  have hq1 : 1 ≤ q := hq_gt1.le
  have hq_ne0 : q ≠ 0 := (Nat.zero_lt_of_lt hq_gt1).ne'
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let R := v.adicCompletionIntegers K
  let L := v.adicCompletion K
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = q := residueField_card_eq_absNorm v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hq_ne0)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = q := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have htriv_one : ∀ k : ℕ, (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k := by
    intro k
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hqR1
    nlinarith
  have hhasse_one : 900 ≤ q → ∀ k : ℕ, (1 : ℝ) ≤ (36 * Real.sqrt (q : ℝ)) ^ k := by
    intro hq900 k
    have hs : (1 : ℝ) ≤ 36 * Real.sqrt (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)]
        exact_mod_cast (show 1 ≤ q by omega)
      linarith
    exact one_le_pow₀ hs
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange L).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange L).minimal R
    let a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (q : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (q : ℤ) * X ^ 2 := by
      dsimp only [a]
      rw [hq_eq]
    have ha_triv : |a| ≤ (q : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (q : ℤ)
    let u : ℕ → ℤ := fun k =>
      PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1)
    rw [hpoly_eq]
    constructor
    · intro k
      exact quad_seq_bound_trivial (u := u) hq1 ha_triv hrec.1 hrec.2.1 hrec.2.2 k
    · intro hqp hq900 k
      have ha_hasse : |(a : ℝ)| ≤ 35 * Real.sqrt (q : ℝ) := by
        dsimp only [a]
        rw [Int.cast_sub, Int.cast_add, Int.cast_one]
        exact weak_hasse_bound hqp hq900 hcard_fin (W'.reduction R)
      have h := quad_seq_bound_hasse (u := u) (M := 35) (by norm_num) ha_hasse
        hrec.1 hrec.2.1 hrec.2.2 k
      norm_num at h
      exact h
  · constructor
    · intro k
      have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
          (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
        have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
        rw [hcast, coeff_invOfUnit_one_sub_X]; simp
      rw [hc, abs_one]
      exact htriv_one k
    · intro _ hq900 k
      have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
          (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
        have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
        rw [hcast, coeff_invOfUnit_one_sub_X]; simp
      rw [hc, abs_one]
      exact hhasse_one hq900 k
  · constructor
    · intro k
      have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
          (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
        have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
        rw [hcast, coeff_invOfUnit_one_add_X]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hc]
      exact htriv_one k
    · intro _ hq900 k
      have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
          (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
        have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
        rw [hcast, coeff_invOfUnit_one_add_X]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hc]
      exact hhasse_one hq900 k
  · constructor
    · intro k
      have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
      rw [hcast]
      exact (coeff_invOfUnit_one k).trans (htriv_one k)
    · intro _ hq900 k
      have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
      rw [hcast]
      exact (coeff_invOfUnit_one k).trans (hhasse_one hq900 k)

end HasseWeilR2H1

/-!
Odd-characteristic quadratic extension point counting and good-reduction local polynomial helper.
-/

namespace OMA_ArtinQuad_A
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Finset
section OddChar
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
structure QuadBasis (F L : Type*) [Field F] [Field L] [Algebra F L] where
  d : F
  hd : ¬ IsSquare d
  α : L
  hα : α ^ 2 = algebraMap F L d
  span : ∀ z : L, ∃ u v : F, z = algebraMap F L u + algebraMap F L v * α
namespace QuadBasis
variable {F L : Type*} [Field F] [Field L] [Algebra F L] (qb : QuadBasis F L)
lemma d_ne_zero : qb.d ≠ 0 := by
  intro h; exact qb.hd ⟨0, by simp [h]⟩
lemma α_ne_zero : qb.α ≠ 0 := by
  intro h
  have h0 : algebraMap F L qb.d = 0 := by rw [← qb.hα, h]; ring
  exact qb.d_ne_zero ((map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).mp h0)
lemma unique_repr {u₁ v₁ u₂ v₂ : F}
    (h : algebraMap F L u₁ + algebraMap F L v₁ * qb.α =
         algebraMap F L u₂ + algebraMap F L v₂ * qb.α) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  by_cases hv : v₁ = v₂
  · subst hv
    have hu : algebraMap F L u₁ = algebraMap F L u₂ := add_right_cancel h
    exact ⟨(algebraMap F L).injective hu, rfl⟩
  · exfalso
    have hv' : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
    have hα_eq : qb.α = algebraMap F L ((u₂ - u₁) / (v₁ - v₂)) := by
      have h1 : algebraMap F L (v₁ - v₂) * qb.α = algebraMap F L (u₂ - u₁) := by
        rw [map_sub, map_sub]; linear_combination h
      have hne : algebraMap F L (v₁ - v₂) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F L).injective).mpr hv'
      rw [map_div₀]
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact h1)
    have hsq : algebraMap F L (((u₂ - u₁) / (v₁ - v₂)) ^ 2) = algebraMap F L qb.d := by
      rw [map_pow, ← hα_eq, qb.hα]
    exact qb.hd ⟨(u₂ - u₁) / (v₁ - v₂), by rw [← sq]; exact ((algebraMap F L).injective hsq).symm⟩
noncomputable def re (z : L) : F := (qb.span z).choose
noncomputable def im (z : L) : F := (qb.span z).choose_spec.choose
lemma eq_re_add_im (z : L) :
    z = algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α :=
  (qb.span z).choose_spec.choose_spec
lemma re_add_im_eq {u v : F} :
    qb.re (algebraMap F L u + algebraMap F L v * qb.α) = u ∧
    qb.im (algebraMap F L u + algebraMap F L v * qb.α) = v :=
  qb.unique_repr (qb.eq_re_add_im _).symm
lemma re_algebraMap (u : F) : qb.re (algebraMap F L u) = u := by
  have := qb.re_add_im_eq (u := u) (v := 0)
  simpa using this.1
lemma im_algebraMap (u : F) : qb.im (algebraMap F L u) = 0 := by
  have := qb.re_add_im_eq (u := u) (v := 0)
  simpa using this.2
noncomputable def conj : L ≃ₐ[F] L := by
  refine AlgEquiv.ofBijective
    { toFun := fun z => algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α
      map_one' := by
        rw [show (1 : L) = algebraMap F L 1 from (map_one _).symm,
          qb.re_algebraMap, qb.im_algebraMap]; simp
      map_mul' := fun x y => by
        have hx := qb.eq_re_add_im x
        have hy := qb.eq_re_add_im y
        have hxy : x * y = algebraMap F L (qb.re x * qb.re y + qb.d * qb.im x * qb.im y) +
            algebraMap F L (qb.re x * qb.im y + qb.im x * qb.re y) * qb.α := by
          conv_lhs => rw [hx, hy]
          simp only [map_add, map_mul]
          linear_combination (algebraMap F L (qb.im x) * algebraMap F L (qb.im y)) * qb.hα
        have hr := qb.re_add_im_eq (u := qb.re x * qb.re y + qb.d * qb.im x * qb.im y)
          (v := qb.re x * qb.im y + qb.im x * qb.re y)
        rw [← hxy] at hr
        rw [hr.1, hr.2]
        simp only [map_add, map_mul]
        linear_combination -(algebraMap F L (qb.im x) * algebraMap F L (qb.im y)) * qb.hα
      map_zero' := by
        rw [show (0 : L) = algebraMap F L 0 from (map_zero _).symm,
          qb.re_algebraMap, qb.im_algebraMap]; simp
      map_add' := fun x y => by
        have hxy : x + y = algebraMap F L (qb.re x + qb.re y) +
            algebraMap F L (qb.im x + qb.im y) * qb.α := by
          conv_lhs => rw [qb.eq_re_add_im x, qb.eq_re_add_im y]
          simp only [map_add]; ring
        have hr := qb.re_add_im_eq (u := qb.re x + qb.re y) (v := qb.im x + qb.im y)
        rw [← hxy] at hr
        rw [hr.1, hr.2]; simp only [map_add]; ring
      commutes' := fun u => by
        rw [qb.re_algebraMap, qb.im_algebraMap]; simp }
    ⟨?_, ?_⟩
  · intro x y h
    change algebraMap F L (qb.re x) - algebraMap F L (qb.im x) * qb.α =
           algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α at h
    have h' : algebraMap F L (qb.re x) + algebraMap F L (-qb.im x) * qb.α =
              algebraMap F L (qb.re y) + algebraMap F L (-qb.im y) * qb.α := by
      simp only [map_neg]; linear_combination h
    obtain ⟨hr, hi⟩ := qb.unique_repr h'
    rw [qb.eq_re_add_im x, qb.eq_re_add_im y, hr, neg_inj.mp hi]
  · intro y
    refine ⟨algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α, ?_⟩
    have h1 : algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α =
              algebraMap F L (qb.re y) + algebraMap F L (-qb.im y) * qb.α := by
      simp only [map_neg]; ring
    have hr := qb.re_add_im_eq (u := qb.re y) (v := -qb.im y)
    rw [← h1] at hr
    change algebraMap F L (qb.re _) - algebraMap F L (qb.im _) * qb.α = y
    rw [hr.1, hr.2, map_neg]
    conv_rhs => rw [qb.eq_re_add_im y]
    ring
lemma conj_apply (z : L) :
    qb.conj z = algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α := rfl
lemma conj_conj (z : L) : qb.conj (qb.conj z) = z := by
  rw [qb.conj_apply, qb.conj_apply]
  have h1 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
            algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α := by
    simp only [map_neg]; ring
  rw [h1]
  have hr := qb.re_add_im_eq (u := qb.re z) (v := -qb.im z)
  rw [hr.1, hr.2, map_neg]
  conv_rhs => rw [qb.eq_re_add_im z]
  ring
lemma conj_algebraMap (u : F) : qb.conj (algebraMap F L u) = algebraMap F L u :=
  qb.conj.commutes u
lemma conj_α : qb.conj qb.α = -qb.α := by
  have h1 : qb.α = algebraMap F L 0 + algebraMap F L 1 * qb.α := by simp
  rw [h1, qb.conj_apply]
  have hr := qb.re_add_im_eq (u := 0) (v := 1)
  rw [hr.1, hr.2]; simp
lemma conj_eq_self_iff (h2 : (2 : F) ≠ 0) (z : L) :
    qb.conj z = z ↔ ∃ u : F, z = algebraMap F L u := by
  constructor
  · intro h
    have h0 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
              algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α := by
      rw [← qb.conj_apply, h]; exact qb.eq_re_add_im z
    have h1 : algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α =
              algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α := by
      rw [map_neg]; linear_combination h0
    have hi : -qb.im z = qb.im z := (qb.unique_repr h1).2
    have h2i : (2 : F) * qb.im z = 0 := by linear_combination -hi
    have him0 : qb.im z = 0 := (mul_eq_zero.mp h2i).resolve_left h2
    refine ⟨qb.re z, ?_⟩
    conv_lhs => rw [qb.eq_re_add_im z]
    simp [him0]
  · rintro ⟨u, rfl⟩; exact qb.conj_algebraMap u
lemma conj_eq_neg_iff (h2 : (2 : F) ≠ 0) (z : L) :
    qb.conj z = -z ↔ ∃ v : F, z = algebraMap F L v * qb.α := by
  constructor
  · intro h
    have h0 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
              -(algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α) := by
      rw [← qb.conj_apply, h, ← qb.eq_re_add_im z]
    have h1 : algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α =
              algebraMap F L (-qb.re z) + algebraMap F L (-qb.im z) * qb.α := by
      simp only [map_neg]; linear_combination h0
    have hr : qb.re z = -qb.re z := (qb.unique_repr h1).1
    have h2r : (2 : F) * qb.re z = 0 := by linear_combination hr
    have hre0 : qb.re z = 0 := (mul_eq_zero.mp h2r).resolve_left h2
    refine ⟨qb.im z, ?_⟩
    conv_lhs => rw [qb.eq_re_add_im z]
    simp [hre0]
  · rintro ⟨v, rfl⟩; rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring
end QuadBasis
lemma card_add_twist_odd [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b c d : F) (hd : ¬ IsSquare d)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F) (hWd : Wd = ⟨0, d * a, 0, d ^ 2 * b, d ^ 3 * c⟩)
    [Wd.IsElliptic] :
    Nat.card W.Point + Nat.card Wd.Point = 2 * (Nat.card F + 1) := by
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  have hc2 : ringChar F ≠ 2 := by
    intro h
    apply h2
    simpa [h] using (ringChar.Nat.cast_ringChar (R := F))
  have hcard_eq (a' b' c' : F) (V : WeierstrassCurve.Affine F) (hV : V = ⟨0, a', 0, b', c'⟩)
      [V.IsElliptic] :
      (Nat.card V.Point : ℤ) =
        (Fintype.card F : ℤ) + 1 +
          ∑ x : F, quadraticChar F (x ^ 3 + a' * x ^ 2 + b' * x + c') := by
    let f (x : F) := x ^ 3 + a' * x ^ 2 + b' * x + c'
    have heq (x y : F) : V.Nonsingular x y ↔ y ^ 2 = f x := by
      rw [← V.equation_iff_nonsingular, V.equation_iff, hV]
      dsimp [f]; constructor <;> intro h <;> linear_combination h
    let S := univ.filter (fun p : F × F => p.2 ^ 2 = f p.1)
    let e : V.Point ≃ Option S :=
      { toFun := fun P => match P with
          | 0 => none
          | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, (heq x y).mp h⟩⟩
        invFun := fun o => match o with
          | none => 0
          | some ⟨(x, y), h⟩ => .some x y ((heq x y).mpr (mem_filter.mp h).2)
        left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
        right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    push_cast
    have hS : (S.card : ℤ) = ∑ x : F, ((univ.filter fun y : F => y ^ 2 = f x).card : ℤ) := by
      have : S.card = ∑ x : F, (univ.filter fun y : F => y ^ 2 = f x).card := by
        simp only [S, Finset.card_filter, Fintype.sum_prod_type]
      exact_mod_cast this
    rw [hS]
    have hfib (x : F) : ((univ.filter fun y : F => y ^ 2 = f x).card : ℤ) =
        quadraticChar F (f x) + 1 := by
      simpa using quadraticChar_card_sqrts hc2 (f x)
    simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    ring
  have h1 := hcard_eq a b c W hW
  have h2' := hcard_eq (d * a) (d ^ 2 * b) (d ^ 3 * c) Wd hWd
  have hχd : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  have hsum :
      ∑ x : F, quadraticChar F (x ^ 3 + (d * a) * x ^ 2 + (d ^ 2 * b) * x + d ^ 3 * c) =
        - ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x + c) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)
      (fun x : F => quadraticChar F (x ^ 3 + (d * a) * x ^ 2 + (d ^ 2 * b) * x + d ^ 3 * c))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change quadraticChar F ((d * x) ^ 3 + (d * a) * (d * x) ^ 2 + (d ^ 2 * b) * (d * x) + d ^ 3 * c) = _
    rw [show (d * x) ^ 3 + (d * a) * (d * x) ^ 2 + (d ^ 2 * b) * (d * x) + d ^ 3 * c =
        d ^ 2 * (d * (x ^ 3 + a * x ^ 2 + b * x + c)) by ring,
      map_mul, quadraticChar_sq_one' hd0, one_mul, map_mul, hχd, neg_one_mul]
  have hZ : (Nat.card W.Point : ℤ) + (Nat.card Wd.Point : ℤ) = 2 * ((Nat.card F : ℤ) + 1) := by
    rw [h1, h2', hsum, Nat.card_eq_fintype_card]; ring
  exact_mod_cast hZ
private lemma isElliptic_baseChange_field {F L : Type*} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) [W.IsElliptic] : (W.baseChange L).IsElliptic := by
  refine ⟨?_⟩
  change IsUnit (W.map (algebraMap F L)).Δ
  rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']
  exact W.Δ'.isUnit.map (algebraMap F L)
omit [Fintype F] [Fintype L] in
private lemma card_fix_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card {P : (W⁄L).Point //
      Point.map (W' := W) qb.conj.toAlgHom P = P} = Nat.card W.Point := by
  let σ : (W⁄L).Point →+ (W⁄L).Point := Point.map (W' := W) qb.conj.toAlgHom
  let e : W.Point ≃ {P : (W⁄L).Point // σ P = P} :=
    { toFun := fun P => match P with
        | 0 => ⟨0, rfl⟩
        | .some x y h =>
          ⟨.some (algebraMap F L x) (algebraMap F L y)
              (show (W⁄L).Nonsingular _ _ from (W.map_nonsingular (algebraMap F L).injective x y).mpr h),
            by
              rw [Point.map_some, Point.some.injEq]
              exact ⟨qb.conj_algebraMap x, qb.conj_algebraMap y⟩⟩
      invFun := fun ⟨P, hP⟩ => match P with
        | 0 => 0
        | .some x y h =>
          have hxy : qb.conj x = x ∧ qb.conj y = y := by
            have h1 := hP
            rw [Point.map_some, Point.some.injEq] at h1; exact h1
          let x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose
          let y0 := ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose
          have hx0 : x = algebraMap F L x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 : y = algebraMap F L y0 := ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose_spec
          .some x0 y0 ((W.map_nonsingular (algebraMap F L).injective x0 y0).mp
            (by change (W.map (algebraMap F L)).Nonsingular x y at h; simpa [← hx0, ← hy0] using h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          dsimp only
          rw [Point.some.injEq]
          have hx := ((qb.conj_eq_self_iff h2 (algebraMap F L x)).mp
            (qb.conj_algebraMap x)).choose_spec
          have hy := ((qb.conj_eq_self_iff h2 (algebraMap F L y)).mp
            (qb.conj_algebraMap y)).choose_spec
          exact ⟨(algebraMap F L).injective hx.symm, (algebraMap F L).injective hy.symm⟩
      right_inv := fun ⟨P, hP⟩ => by
        cases P with
        | zero => rfl
        | some x y h =>
          ext1
          dsimp only
          rw [Point.some.injEq]
          have hxy : qb.conj x = x ∧ qb.conj y = y := by
            have h1 := hP; rw [Point.map_some, Point.some.injEq] at h1; exact h1
          exact ⟨((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec.symm,
            ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose_spec.symm⟩ }
  exact (Nat.card_congr e).symm
omit [Fintype F] [Fintype L] in
private lemma card_antifix_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (a b c : F)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F)
    (hWd : Wd = ⟨0, qb.d * a, 0, qb.d ^ 2 * b, qb.d ^ 3 * c⟩) [Wd.IsElliptic] :
    Nat.card {Q : (W⁄L).Point //
      Point.map (W' := W) qb.conj.toAlgHom Q = -Q} = Nat.card Wd.Point := by
  have hd0 : qb.d ≠ 0 := qb.d_ne_zero
  have : (W⁄L).IsElliptic := isElliptic_baseChange_field W
  have hWL : (W⁄L) = ⟨0, algebraMap F L a, 0, algebraMap F L b, algebraMap F L c⟩ := by
    change W.map (algebraMap F L) = _
    rw [hW]; ext <;> simp [WeierstrassCurve.map]
  have hnegY (x y : L) : (W⁄L).negY x y = -y := by
    rw [WeierstrassCurve.Affine.negY, hWL]; simp
  have hns_iff (x y : L) : (W⁄L).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c := by
    rw [← (W⁄L).equation_iff_nonsingular, (W⁄L).equation_iff, hWL]
    constructor <;> intro h <;> linear_combination h
  have hns_Wd (x y : F) : Wd.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + (qb.d * a) * x ^ 2 + (qb.d ^ 2 * b) * x + qb.d ^ 3 * c := by
    rw [← Wd.equation_iff_nonsingular, Wd.equation_iff, hWd]
    constructor <;> intro h <;> linear_combination h
  let Em := {Q : (W⁄L).Point // Point.map (W' := W) qb.conj.toAlgHom Q = -Q}
  let e : Wd.Point ≃ Em :=
    { toFun := fun P => match P with
        | 0 => ⟨0, by simp⟩
        | .some x y h =>
          have hx : (algebraMap F L (y / qb.d ^ 2) * qb.α) ^ 2 =
              (algebraMap F L (x / qb.d)) ^ 3 + algebraMap F L a * (algebraMap F L (x / qb.d)) ^ 2 +
              algebraMap F L b * (algebraMap F L (x / qb.d)) + algebraMap F L c := by
            have hy := (hns_Wd x y).mp h
            rw [mul_pow, qb.hα, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul,
              ← map_mul, ← map_add, ← map_add, ← map_add]
            congr 1
            field_simp [hd0]
            linear_combination hy
          ⟨.some (algebraMap F L (x / qb.d)) (algebraMap F L (y / qb.d ^ 2) * qb.α)
            ((hns_iff _ _).mpr hx), by
            rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY]
            simp only [AlgEquiv.coe_toAlgHom]
            exact ⟨qb.conj_algebraMap _, by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring⟩⟩
      invFun := fun ⟨Q, hQ⟩ => match Q with
        | 0 => 0
        | .some x y h =>
          have hxy : qb.conj x = x ∧ qb.conj y = -y := by
            have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
          let x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose
          let y0 := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose
          have hx0 : x = algebraMap F L x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 : y = algebraMap F L y0 * qb.α := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose_spec
          have hmem : (qb.d ^ 2 * y0) ^ 2 = (qb.d * x0) ^ 3 + (qb.d * a) * (qb.d * x0) ^ 2 +
              (qb.d ^ 2 * b) * (qb.d * x0) + qb.d ^ 3 * c := by
            have heq := (hns_iff x y).mp h
            rw [hx0, hy0, mul_pow, qb.hα] at heq
            have heq' : algebraMap F L (y0 ^ 2 * qb.d) =
                algebraMap F L (x0 ^ 3 + a * x0 ^ 2 + b * x0 + c) := by
              simpa only [map_add, map_mul, map_pow] using heq
            have hF := (algebraMap F L).injective heq'
            linear_combination qb.d ^ 3 * hF
          .some (qb.d * x0) (qb.d ^ 2 * y0) ((hns_Wd _ _).mpr hmem)
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          have hx := ((qb.conj_eq_self_iff h2 (algebraMap F L (x / qb.d))).mp
            (qb.conj_algebraMap _)).choose_spec
          have hy := ((qb.conj_eq_neg_iff h2 (algebraMap F L (y / qb.d ^ 2) * qb.α)).mp
            (by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring)).choose_spec
          have hx' : ((qb.conj_eq_self_iff h2 (algebraMap F L (x / qb.d))).mp
              (qb.conj_algebraMap _)).choose = x / qb.d := (algebraMap F L).injective hx.symm
          have hy' : ((qb.conj_eq_neg_iff h2 (algebraMap F L (y / qb.d ^ 2) * qb.α)).mp
              (by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring)).choose = y / qb.d ^ 2 := by
            have := mul_right_cancel₀ qb.α_ne_zero hy.symm
            exact (algebraMap F L).injective this
          rw [hx', hy']
          exact ⟨mul_div_cancel₀ x hd0, mul_div_cancel₀ y (pow_ne_zero 2 hd0)⟩
      right_inv := fun ⟨Q, hQ⟩ => by
        cases Q with
        | zero => rfl
        | some x y h =>
          ext1
          simp only [Point.some.injEq]
          have hxy : qb.conj x = x ∧ qb.conj y = -y := by
            have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
          have hx0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose_spec
          exact ⟨by rw [mul_div_cancel_left₀ _ hd0, ← hx0],
            by rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hd0), ← hy0]⟩ }
  exact (Nat.card_congr e).symm
theorem card_point_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (a b c : F)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F)
    (hWd : Wd = ⟨0, qb.d * a, 0, qb.d ^ 2 * b, qb.d ^ 3 * c⟩) [Wd.IsElliptic] :
    Nat.card (W⁄L).Point = Nat.card W.Point * Nat.card Wd.Point := by
  have hd0 : qb.d ≠ 0 := qb.d_ne_zero
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap F L) 2]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr h2
  let WL : WeierstrassCurve.Affine L := W⁄L
  have : WL.IsElliptic := isElliptic_baseChange_field W
  have hWL : WL = ⟨0, algebraMap F L a, 0, algebraMap F L b, algebraMap F L c⟩ := by
    change W.map (algebraMap F L) = _
    rw [hW]; ext <;> simp [WeierstrassCurve.map]
  let σ : WL.Point →+ WL.Point := Point.map (W' := W) qb.conj.toAlgHom
  have hσ_inv (P : WL.Point) : σ (σ P) = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Point.some (qb.conj (qb.conj x)) (qb.conj (qb.conj y)) _ = Point.some x y h
      simp [qb.conj_conj]
  let Em := {Q : WL.Point // σ Q = -Q}
  have hEplus : Nat.card {P : WL.Point // σ P = P} = Nat.card W.Point :=
    card_fix_quadExt_odd h2 qb W
  have hEminus : Nat.card Em = Nat.card Wd.Point :=
    card_antifix_quadExt_odd h2 qb a b c W hW Wd hWd
  let φ : WL.Point → Em := fun P => ⟨P - σ P, by rw [map_sub, hσ_inv, neg_sub]⟩
  have hfib : ∀ q : Em, Nat.card {P : WL.Point // φ P = q} = Nat.card W.Point := by
    intro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x₀, y₀, hQns⟩
    · rw [← hEplus]
      refine Nat.card_congr
        { toFun := fun ⟨P, hP⟩ => ⟨P, (sub_eq_zero.mp (congrArg Subtype.val hP)).symm⟩
          invFun := fun ⟨P, hP⟩ => ⟨P, Subtype.ext (sub_eq_zero.mpr hP.symm)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · have hnegY (x y : L) : WL.negY x y = -y := by
        rw [WeierstrassCurve.Affine.negY, hWL]; simp
      have hns_iff (x y : L) : WL.Nonsingular x y ↔
          y ^ 2 = x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c := by
        rw [← WL.equation_iff_nonsingular, WL.equation_iff, hWL]
        constructor <;> intro h <;> linear_combination h
      have hQxy : qb.conj x₀ = x₀ ∧ qb.conj y₀ = -y₀ := by
        have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
      obtain ⟨x0, hx0⟩ := (qb.conj_eq_self_iff h2 x₀).mp hQxy.1
      obtain ⟨y0, hy0⟩ := (qb.conj_eq_neg_iff h2 y₀).mp hQxy.2
      have hQeqF : qb.d * y0 ^ 2 = x0 ^ 3 + a * x0 ^ 2 + b * x0 + c := by
        have heq := (hns_iff x₀ y₀).mp hQns
        rw [hx0, hy0, mul_pow, qb.hα] at heq
        have heq' : algebraMap F L (qb.d * y0 ^ 2) =
            algebraMap F L (x0 ^ 3 + a * x0 ^ 2 + b * x0 + c) := by
          simp only [map_add, map_mul, map_pow]; linear_combination heq
        exact (algebraMap F L).injective heq'
      let c1 (m : F) : F := x0 + a - qb.d * m ^ 2
      let c0 (m : F) : F := x0 ^ 2 + a * x0 + b + qb.d * m ^ 2 * x0 + 2 * qb.d * y0 * m
      let disc (m : F) : F := c1 m ^ 2 - 4 * c0 m
      have hpoly (m : F) (x : L) :
          (-y₀ + (algebraMap F L m * qb.α) * (x - x₀)) ^ 2 -
            (x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c) =
          -(x - x₀) * (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) := by
        have hQeqL : y₀ ^ 2 = x₀ ^ 3 + algebraMap F L a * x₀ ^ 2 +
            algebraMap F L b * x₀ + algebraMap F L c := (hns_iff x₀ y₀).mp hQns
        rw [hx0, hy0]
        dsimp only [c1, c0]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        rw [hx0, hy0] at hQeqL
        linear_combination hQeqL +
          (algebraMap F L m ^ 2 * (x - algebraMap F L x0) ^ 2 -
           2 * algebraMap F L y0 * algebraMap F L m * (x - algebraMap F L x0)) * qb.hα
      have hpt_on (m : F) (x : L)
          (hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0) :
          WL.Nonsingular x (-y₀ + (algebraMap F L m * qb.α) * (x - x₀)) := by
        rw [hns_iff]
        have := hpoly m x
        rw [hroot, mul_zero] at this
        linear_combination this
      let Em' := {R : Em // R.1 ≠ 0 ∧ R.1 ≠ Point.some x₀ y₀ hQns}
      let RootsF := {p : F × F // p.2 ^ 2 + c1 p.1 * p.2 + c0 p.1 = 0}
      have hcard_Em' : Nat.card Em' + 2 = Nat.card Em := by
        let s : Finset Em := {⟨0, by simp [σ]⟩, ⟨Point.some x₀ y₀ hQns, hQ⟩}
        have hs2 : s.card = 2 := by
          rw [Finset.card_pair]
          intro h
          exact Point.some_ne_zero hQns (congrArg Subtype.val h).symm
        have : Finite WL.Point :=
          Finite.of_equiv (Option {xy : L × L // WL.Nonsingular xy.1 xy.2})
            WL.nonsingularPointEquiv.symm
        let _ : Fintype WL.Point := Fintype.ofFinite _
        let _ : Fintype Em := Fintype.ofFinite _
        let _ : Fintype Em' := Fintype.ofFinite _
        have hcompl : Fintype.card Em' = (Finset.univ \ s).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr (Equiv.ofBijective (fun r : Em' =>
            (⟨r.1, by
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              exact ⟨fun h => r.2.1 (congrArg Subtype.val h),
                fun h => r.2.2 (congrArg Subtype.val h)⟩⟩ : {x : Em // x ∈ Finset.univ \ s})) ⟨?_, ?_⟩)
          · intro a b h
            exact Subtype.ext (congrArg (Subtype.val : {x : Em // x ∈ Finset.univ \ s} → Em) h)
          · rintro ⟨r, hr⟩
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hr
            exact ⟨⟨r, fun h => hr.1 (Subtype.ext h), fun h => hr.2 (Subtype.ext h)⟩, rfl⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcompl,
          Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs2]
        have h2le : 2 ≤ Fintype.card Em := by rw [← hs2]; exact Finset.card_le_univ s
        omega
      have hRootsF_eq : Nat.card RootsF = Nat.card Em' := by
        have hroot_to_Em' (m x : F) (hroot : x ^ 2 + c1 m * x + c0 m = 0) :
            let yL : L := -y₀ + (algebraMap F L m * qb.α) * (algebraMap F L x - x₀)
            have hns : WL.Nonsingular (algebraMap F L x) yL := hpt_on m (algebraMap F L x) (by
              have : (algebraMap F L x) ^ 2 + algebraMap F L (c1 m) * algebraMap F L x +
                  algebraMap F L (c0 m) = algebraMap F L (x ^ 2 + c1 m * x + c0 m) := by
                simp only [map_add, map_mul, map_pow]
              rw [this, hroot, map_zero])
            σ (Point.some (algebraMap F L x) yL hns) = -Point.some (algebraMap F L x) yL hns ∧
            Point.some (algebraMap F L x) yL hns ≠ Point.some x₀ y₀ hQns := by
          intro yL hns
          have hσy : qb.conj yL = -yL := by
            dsimp only [yL]
            rw [map_add, map_neg, hQxy.2, map_mul, map_mul, qb.conj_algebraMap, qb.conj_α,
              map_sub, qb.conj_algebraMap, hQxy.1]
            ring
          refine ⟨?_, ?_⟩
          · rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY]
            exact ⟨qb.conj_algebraMap x, hσy⟩
          · intro hEq
            rw [Point.some.injEq] at hEq
            have hxx : x = x0 := (algebraMap F L).injective (hEq.1.trans hx0)
            have hyy : y₀ = 0 := by
              have : -y₀ = y₀ := by
                have h2eq := hEq.2
                dsimp only [yL] at h2eq
                simpa [hxx, ← hx0] using h2eq
              have h2y : (2 : L) * y₀ = 0 := by linear_combination -this
              exact (mul_eq_zero.mp h2y).resolve_left h2L
            have hy0_zero : y0 = 0 := by
              rw [hy0] at hyy
              exact (algebraMap F L).injective (by simpa using (mul_eq_zero.mp hyy).resolve_right qb.α_ne_zero)
            have hderiv : 3 * x0 ^ 2 + 2 * a * x0 + b = 0 := by
              rw [hxx] at hroot
              dsimp only [c1, c0] at hroot
              rw [hy0_zero] at hroot
              linear_combination hroot
            rw [WL.nonsingular_iff', hWL] at hQns
            rcases hQns.2 with hdx | hdy
            · apply hdx
              simp only [hx0, hy0, hy0_zero, map_zero, zero_mul, mul_zero]
              have hmap : -(3 * algebraMap F L x0 ^ 2 + 2 * algebraMap F L a * algebraMap F L x0 +
                  algebraMap F L b) = algebraMap F L (-(3 * x0 ^ 2 + 2 * a * x0 + b)) := by
                simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
              simpa only [zero_sub, hderiv, neg_zero, map_zero] using hmap
            · apply hdy
              simp [hy0, hy0_zero]
        let toEm' : RootsF → Em' := fun ⟨⟨m, x⟩, hroot⟩ =>
          let yL : L := -y₀ + (algebraMap F L m * qb.α) * (algebraMap F L x - x₀)
          have hns := hpt_on m (algebraMap F L x) (by
            have : (algebraMap F L x) ^ 2 + algebraMap F L (c1 m) * algebraMap F L x +
                algebraMap F L (c0 m) = algebraMap F L (x ^ 2 + c1 m * x + c0 m) := by
              simp only [map_add, map_mul, map_pow]
            rw [this, hroot, map_zero])
          ⟨⟨Point.some (algebraMap F L x) yL hns, (hroot_to_Em' m x hroot).1⟩,
            Point.some_ne_zero hns, (hroot_to_Em' m x hroot).2⟩
        refine Nat.card_congr (Equiv.ofBijective toEm' ⟨?_, ?_⟩)
        · rintro ⟨⟨m₁, x₁⟩, h₁⟩ ⟨⟨m₂, x₂⟩, h₂⟩ hEq
          have hP := congrArg (fun r : Em' => r.1.1) hEq
          dsimp only [toEm'] at hP
          rw [Point.some.injEq] at hP
          have hx : x₁ = x₂ := (algebraMap F L).injective hP.1
          subst hx
          by_cases hxx : x₁ = x0
          · have hy0_ne : y0 ≠ 0 := by
              intro hz
              apply (hroot_to_Em' m₁ x₁ h₁).2
              rw [Point.some.injEq]
              exact ⟨by rw [hxx, hx0], by simp [hxx, ← hx0, hy0, hz]⟩
            have hlin : 2 * qb.d * y0 * (m₁ - m₂) = 0 := by
              rw [hxx] at h₁ h₂
              dsimp only [c1, c0] at h₁ h₂
              linear_combination h₁ - h₂
            have hcoeff : 2 * qb.d * y0 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne
            have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hcoeff)
            exact Subtype.ext (Prod.ext hm rfl)
          · have hsub_ne : algebraMap F L x₁ - x₀ ≠ 0 := by
              rw [hx0, ← map_sub]
              exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr (sub_ne_zero.mpr hxx)
            have hmL : algebraMap F L m₁ = algebraMap F L m₂ := by
              have h2' : (algebraMap F L m₁ * qb.α) * (algebraMap F L x₁ - x₀) =
                         (algebraMap F L m₂ * qb.α) * (algebraMap F L x₁ - x₀) := by
                linear_combination hP.2
              exact mul_right_cancel₀ qb.α_ne_zero (mul_right_cancel₀ hsub_ne h2')
            exact Subtype.ext (Prod.ext ((algebraMap F L).injective hmL) rfl)
        · rintro ⟨⟨P, hP⟩, hP0, hPQ⟩
          rcases P with _ | ⟨x, y, hns⟩
          · exact (hP0 rfl).elim
          · have hxy : qb.conj x = x ∧ qb.conj y = -y := by
              have h1 := hP; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
            obtain ⟨x1, hx1⟩ := (qb.conj_eq_self_iff h2 x).mp hxy.1
            obtain ⟨y1, hy1⟩ := (qb.conj_eq_neg_iff h2 y).mp hxy.2
            have heq1 : qb.d * y1 ^ 2 = x1 ^ 3 + a * x1 ^ 2 + b * x1 + c := by
              have heq := (hns_iff x y).mp hns
              rw [hx1, hy1, mul_pow, qb.hα] at heq
              have heq' : algebraMap F L (qb.d * y1 ^ 2) =
                  algebraMap F L (x1 ^ 3 + a * x1 ^ 2 + b * x1 + c) := by
                simp only [map_add, map_mul, map_pow]; linear_combination heq
              exact (algebraMap F L).injective heq'
            by_cases hxx : x1 = x0
            · have hy1_sq : y1 ^ 2 = y0 ^ 2 := by
                apply mul_left_cancel₀ hd0
                rw [heq1, hxx, ← hQeqF]
              have hy1_neg : y1 = -y0 := by
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h | h
                · exfalso; apply hPQ; rw [Point.some.injEq]
                  exact ⟨by rw [hx1, hxx, hx0], by rw [hy1, h, hy0]⟩
                · exact h
              have hy0_ne : y0 ≠ 0 := by
                intro hz
                apply hPQ; rw [Point.some.injEq]
                exact ⟨by rw [hx1, hxx, hx0], by rw [hy1, hy1_neg, hz, neg_zero, hy0, hz]⟩
              let m : F := -(3 * x0 ^ 2 + 2 * a * x0 + b) / (2 * qb.d * y0)
              have hm_root : x1 ^ 2 + c1 m * x1 + c0 m = 0 := by
                rw [hxx]
                dsimp only [c1, c0, m]
                have hc : 2 * qb.d * y0 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne
                field_simp [hc]; ring
              refine ⟨⟨(m, x1), hm_root⟩, ?_⟩
              ext1; ext1; dsimp only [toEm']; rw [Point.some.injEq]
              exact ⟨hx1.symm, by rw [hxx, ← hx0, sub_self, mul_zero, add_zero, hy1, hy1_neg, map_neg, hy0]; ring⟩
            · let m : F := (y1 + y0) / (x1 - x0)
              have hm_root : x1 ^ 2 + c1 m * x1 + c0 m = 0 := by
                have hxne : x1 - x0 ≠ 0 := sub_ne_zero.mpr hxx
                have hfac : (x1 - x0) * (x1 ^ 2 + c1 m * x1 + c0 m) = 0 := by
                  dsimp only [c1, c0, m]
                  field_simp [hxne]
                  linear_combination -(x1 - x0) * (heq1 - hQeqF)
                exact (mul_eq_zero.mp hfac).resolve_left hxne
              refine ⟨⟨(m, x1), hm_root⟩, ?_⟩
              ext1; ext1; dsimp only [toEm']; rw [Point.some.injEq]
              refine ⟨hx1.symm, ?_⟩
              rw [hx0, hy0, hy1]
              have hxne : x1 - x0 ≠ 0 := sub_ne_zero.mpr hxx
              dsimp only [m]
              rw [← map_sub, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hxne, map_add]
              ring
      let SQ := {P : WL.Point // φ P = ⟨Point.some x₀ y₀ hQns, hQ⟩}
      let RootsS := {p : F × L //
        p.2 ^ 2 + algebraMap F L (c1 p.1) * p.2 + algebraMap F L (c0 p.1) = 0 ∧
        (qb.im p.2 ≠ 0 ∨ disc p.1 = 0)}
      have hSQ_eq : Nat.card RootsS = Nat.card SQ := by
        have hmem_SQ (m : F) (x : L)
            (hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0)
            (hcond : qb.im x ≠ 0 ∨ disc m = 0) :
            let yL : L := -y₀ + (algebraMap F L m * qb.α) * (x - x₀)
            have hns : WL.Nonsingular x yL := hpt_on m x hroot
            φ (Point.some x yL hns) = ⟨Point.some x₀ y₀ hQns, hQ⟩ := by
          intro yL hns
          ext1
          change Point.some x yL hns - σ (Point.some x yL hns) = Point.some x₀ y₀ hQns
          have hσ_yL : -qb.conj yL = -y₀ + (algebraMap F L m * qb.α) * (qb.conj x - x₀) := by
            dsimp only [yL]
            rw [map_add, map_neg, hQxy.2, map_mul, map_mul, qb.conj_algebraMap, qb.conj_α,
              map_sub, hQxy.1]
            ring
          have hvieta : x + qb.conj x = -algebraMap F L (c1 m) := by
            rcases hcond with him | hdisc
            · have hne : x ≠ qb.conj x := by
                intro h
                obtain ⟨u, hu⟩ := (qb.conj_eq_self_iff h2 x).mp h.symm
                exact him (by rw [hu, qb.im_algebraMap])
              have hroot' : (qb.conj x) ^ 2 + algebraMap F L (c1 m) * qb.conj x +
                  algebraMap F L (c0 m) = 0 := by
                have := congrArg qb.conj hroot
                simpa only [map_add, map_mul, map_pow, map_zero, qb.conj_algebraMap] using this
              have hfac : (x - qb.conj x) * (x + qb.conj x + algebraMap F L (c1 m)) = 0 := by
                linear_combination hroot - hroot'
              have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
              linear_combination this
            · have hsq : (2 * x + algebraMap F L (c1 m)) ^ 2 = 0 := by
                have hdL : algebraMap F L (c1 m) ^ 2 - 4 * algebraMap F L (c0 m) = 0 := by
                  have : algebraMap F L (c1 m) ^ 2 - 4 * algebraMap F L (c0 m) =
                      algebraMap F L (disc m) := by
                    dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
                  rw [this, hdisc, map_zero]
                linear_combination 4 * hroot + hdL
              have h2x : 2 * x + algebraMap F L (c1 m) = 0 := sq_eq_zero_iff.mp hsq
              have hx_eq : x = algebraMap F L (-c1 m / 2) := by
                rw [map_div₀, map_neg, map_ofNat]
                exact (eq_div_iff h2L).mpr (by linear_combination h2x)
              rw [hx_eq, qb.conj_algebraMap, ← map_add]
              rw [show -c1 m / 2 + -c1 m / 2 = -c1 m by field_simp [h2]; ring, map_neg]
          rw [sub_eq_add_neg, Point.map_some, Point.neg_some]
          simp only [AlgEquiv.coe_toAlgHom]
          have hnot_opp : ¬ (x = qb.conj x ∧ yL = WL.negY (qb.conj x) (WL.negY (qb.conj x) (qb.conj yL))) := by
            rintro ⟨hx_eq, hy_eq⟩
            rw [hnegY, hnegY, neg_neg] at hy_eq
            have hconj_yL : qb.conj yL = -yL := by
              rw [← neg_inj, neg_neg, hσ_yL, ← hx_eq]
            have hyL0 : yL = 0 := by
              have : (2 : L) * yL = 0 := by linear_combination hy_eq + hconj_yL
              exact (mul_eq_zero.mp this).resolve_left h2L
            have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by linear_combination hvieta + hx_eq
            have hderiv : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b = 0 := by
              have halg : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) +
                  (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) +
                  (x - x₀) * (2 * x + algebraMap F L (c1 m)) := by
                dsimp only [yL, c1, c0]
                rw [hx0, hy0]
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                linear_combination -(2 * algebraMap F L m ^ 2 * (x - algebraMap F L x0) -
                  2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
              rw [halg, hyL0, hroot, h2x]; ring
            rw [WL.nonsingular_iff', hWL] at hns
            rcases hns.2 with hdx | hdy
            · apply hdx
              simp only [zero_mul, zero_sub, neg_eq_zero]
              exact hderiv
            · apply hdy
              simp [hyL0]
          have hnot_opp' : ¬ (x = qb.conj x ∧ yL = WL.negY (qb.conj x) (-qb.conj yL)) := by
            simpa only [hnegY] using hnot_opp
          rw [Point.add_some hnot_opp, Point.some.injEq]
          have hslope : WL.slope x (qb.conj x) yL (WL.negY (qb.conj x) (qb.conj yL)) =
              algebraMap F L m * qb.α := by
            rw [hnegY]
            rw [WeierstrassCurve.Affine.slope]
            split_ifs with hx_eq hy_eq
            · exfalso; exact hnot_opp' ⟨hx_eq, hy_eq⟩
            · have hyL_ne : yL ≠ 0 := by
                intro hz
                have hcy : qb.conj yL = -yL := by rw [← neg_inj, neg_neg, hσ_yL, ← hx_eq]
                apply hy_eq
                rw [hnegY, neg_neg, hcy, hz, neg_zero]
              have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by linear_combination hvieta + hx_eq
              have halg : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) +
                  (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) +
                  (x - x₀) * (2 * x + algebraMap F L (c1 m)) := by
                dsimp only [yL, c1, c0]
                rw [hx0, hy0]
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                linear_combination -(2 * algebraMap F L m ^ 2 * (x - algebraMap F L x0) -
                  2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
              have hnum : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) := by
                rw [halg, hroot, h2x]; ring
              rw [hWL]
              dsimp only [WeierstrassCurve.Affine.negY]
              have h2y_ne : 2 * yL ≠ 0 := mul_ne_zero h2L hyL_ne
              have hden : yL - (-yL - 0 * x - 0) = 2 * yL := by ring
              rw [hden]
              field_simp [h2y_ne]
              linear_combination hnum
            · have hsub_ne : x - qb.conj x ≠ 0 := sub_ne_zero.mpr hx_eq
              rw [hσ_yL]
              dsimp only [yL]
              field_simp [hsub_ne]; ring
          have haddX : WL.addX x (qb.conj x) (WL.slope x (qb.conj x) yL (WL.negY (qb.conj x) (qb.conj yL))) = x₀ := by
            rw [hslope, WeierstrassCurve.Affine.addX, hWL]
            dsimp only
            rw [mul_pow, qb.hα]
            have hc1 : algebraMap F L (c1 m) = x₀ + algebraMap F L a - algebraMap F L qb.d * algebraMap F L m ^ 2 := by
              dsimp only [c1]; rw [hx0]; simp only [map_add, map_sub, map_mul, map_pow]
            linear_combination -hvieta + hc1
          refine ⟨haddX, ?_⟩
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, haddX, hslope, hWL]
          dsimp only [yL]
          ring
        let toSQ : RootsS → SQ := fun ⟨⟨m, x⟩, hroot, hcond⟩ =>
          let yL : L := -y₀ + (algebraMap F L m * qb.α) * (x - x₀)
          ⟨Point.some x yL (hpt_on m x hroot), hmem_SQ m x hroot hcond⟩
        refine Nat.card_congr (Equiv.ofBijective toSQ ⟨?_, ?_⟩)
        · rintro ⟨⟨m₁, x₁⟩, hr₁, hc₁⟩ ⟨⟨m₂, x₂⟩, hr₂, hc₂⟩ hEq
          have hP := congrArg Subtype.val hEq
          dsimp only [toSQ] at hP
          rw [Point.some.injEq] at hP
          obtain ⟨rfl, hyEq⟩ := hP
          by_cases hxx : x₁ = x₀
          · have hy0_ne : y0 ≠ 0 := by
              intro hz
              have hP0 : Point.some x₁ (-y₀ + (algebraMap F L m₁ * qb.α) * (x₁ - x₀))
                  (hpt_on m₁ x₁ hr₁) = Point.some x₀ y₀ hQns := by
                rw [Point.some.injEq]
                exact ⟨hxx, by simp [hxx, hy0, hz]⟩
              have hφQ : φ (Point.some x₀ y₀ hQns) = ⟨Point.some x₀ y₀ hQns, hQ⟩ := by
                conv_lhs => rw [← hP0]
                exact hmem_SQ m₁ x₁ hr₁ hc₁
              have h2Q : Point.some x₀ y₀ hQns + Point.some x₀ y₀ hQns = Point.some x₀ y₀ hQns := by
                have := congrArg Subtype.val hφQ
                change Point.some x₀ y₀ hQns - σ (Point.some x₀ y₀ hQns) = Point.some x₀ y₀ hQns at this
                rw [hQ, sub_neg_eq_add] at this; exact this
              have hQ0 : Point.some x₀ y₀ hQns = 0 := left_eq_add.mp h2Q.symm
              exact Point.some_ne_zero hQns hQ0
            have hlinL : algebraMap F L (2 * qb.d * y0 * (m₁ - m₂)) = 0 := by
              rw [hxx, hx0] at hr₁ hr₂
              dsimp only [c1, c0] at hr₁ hr₂
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hr₁ hr₂ ⊢
              linear_combination hr₁ - hr₂
            have hlin : 2 * qb.d * y0 * (m₁ - m₂) = 0 :=
              (map_eq_zero_iff _ (algebraMap F L).injective).mp hlinL
            have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
              (mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne))
            exact Subtype.ext (Prod.ext hm rfl)
          · have hsub_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hxx
            have hmL : algebraMap F L m₁ = algebraMap F L m₂ := by
              have h2' : (algebraMap F L m₁ * qb.α) * (x₁ - x₀) =
                         (algebraMap F L m₂ * qb.α) * (x₁ - x₀) := by linear_combination hyEq
              exact mul_right_cancel₀ qb.α_ne_zero (mul_right_cancel₀ hsub_ne h2')
            exact Subtype.ext (Prod.ext ((algebraMap F L).injective hmL) rfl)
        · rintro ⟨P, hP⟩
          rcases P with _ | ⟨x, y, hns⟩
          · exfalso
            have := congrArg Subtype.val hP
            change (0 : WL.Point) - σ 0 = Point.some x₀ y₀ hQns at this
            simp [σ] at this
          · have hPsub : Point.some x y hns + (-σ (Point.some x y hns)) = Point.some x₀ y₀ hQns := by
              have := congrArg Subtype.val hP
              simpa only [φ, sub_eq_add_neg] using this
            rw [Point.map_some, Point.neg_some] at hPsub
            simp only [AlgEquiv.coe_toAlgHom] at hPsub
            have hnot_opp : ¬ (x = qb.conj x ∧ y = WL.negY (qb.conj x) (WL.negY (qb.conj x) (qb.conj y))) := by
              intro h
              rw [Point.add_of_Y_eq h.1 h.2] at hPsub
              exact Point.some_ne_zero hQns hPsub.symm
            rw [Point.add_some hnot_opp, Point.some.injEq] at hPsub
            obtain ⟨hx_add, hy_add⟩ := hPsub
            rw [hnegY] at hx_add hy_add
            have hnot_opp' : ¬ (x = qb.conj x ∧ y = WL.negY (qb.conj x) (-qb.conj y)) := by
              simpa only [hnegY] using hnot_opp
            let lam := WL.slope x (qb.conj x) y (-qb.conj y)
            have hlam_conj : qb.conj lam = -lam := by
              dsimp only [lam]
              rw [WeierstrassCurve.Affine.slope]
              split_ifs with hx_eq hy_eq
              · exfalso; exact hnot_opp' ⟨hx_eq, hy_eq⟩
              · have hcy_sq : qb.conj y ^ 2 = y ^ 2 := by
                  have hy1 := (hns_iff x y).mp hns
                  have hy2 := congrArg qb.conj hy1
                  simp only [map_add, map_mul, map_pow, qb.conj_algebraMap, ← hx_eq] at hy2
                  rw [hy2, hy1]
                have hcy_neg : qb.conj y = -y := by
                  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy_sq with h | h
                  · exfalso; apply hy_eq; rw [hnegY, neg_neg, h]
                  · exact h
                rw [hWL]; dsimp only [WeierstrassCurve.Affine.negY]
                have hden : y - (-y - 0 * x - 0) = 2 * y := by ring
                rw [hden, zero_mul, sub_zero]
                simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat,
                  qb.conj_algebraMap, ← hx_eq, hcy_neg]
                have hden_ne : 2 * y ≠ 0 := by
                  intro h0; apply hy_eq; rw [hnegY, neg_neg, hcy_neg]; linear_combination h0
                field_simp [hden_ne]
              · rw [map_div₀, map_sub, map_sub, map_neg, qb.conj_conj, qb.conj_conj]
                have hden_ne : x - qb.conj x ≠ 0 := sub_ne_zero.mpr hx_eq
                have hden_ne' : qb.conj x - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_eq)
                field_simp [hden_ne, hden_ne']; ring
            obtain ⟨m, hm⟩ := (qb.conj_eq_neg_iff h2 lam).mp hlam_conj
            have hy_eq : y = -y₀ + (algebraMap F L m * qb.α) * (x - x₀) := by
              rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY, hx_add] at hy_add
              change -(lam * (x₀ - x) + y) - WL.a₁ * x₀ - WL.a₃ = y₀ at hy_add
              have ha1 : WL.a₁ = 0 := by rw [hWL]
              have ha3 : WL.a₃ = 0 := by rw [hWL]
              rw [ha1, ha3] at hy_add
              rw [← hm]; linear_combination -hy_add
            have hsum_x : x + qb.conj x = -algebraMap F L (c1 m) := by
              rw [WeierstrassCurve.Affine.addX] at hx_add
              change lam ^ 2 + WL.a₁ * lam - WL.a₂ - x - qb.conj x = x₀ at hx_add
              have ha1 : WL.a₁ = 0 := by rw [hWL]
              have ha2 : WL.a₂ = algebraMap F L a := by rw [hWL]
              rw [ha1, ha2, hm, mul_pow, qb.hα] at hx_add
              dsimp only [c1]
              rw [hx0] at hx_add
              simp only [map_add, map_sub, map_mul, map_pow]
              linear_combination -hx_add
            have hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 := by
              have hp := hpoly m x
              rw [← hy_eq, (hns_iff x y).mp hns, sub_self] at hp
              by_cases hxx : x = x₀
              · have hcy_neg : qb.conj y = -y := by
                  have h1 : y = -y₀ := by rw [hy_eq, hxx]; ring
                  rw [h1, map_neg, hQxy.2]
                have hlam_tan : 3 * x₀ ^ 2 + 2 * algebraMap F L a * x₀ + algebraMap F L b =
                    2 * y * lam := by
                  dsimp only [lam]
                  rw [WeierstrassCurve.Affine.slope, if_pos (by rw [hxx, hQxy.1])]
                  have hne_y : ¬ (y = WL.negY (qb.conj x) (-qb.conj y)) :=
                    fun hy' => hnot_opp' ⟨by rw [hxx, hQxy.1], hy'⟩
                  rw [if_neg hne_y, hWL]
                  dsimp only [WeierstrassCurve.Affine.negY]
                  rw [hxx]
                  have hden : y - (-y - 0 * x₀ - 0) = 2 * y := by ring
                  rw [hden, zero_mul, sub_zero]
                  have h2y_ne : 2 * y ≠ 0 := by
                    intro h0; apply hne_y; rw [hnegY, neg_neg, hcy_neg]; linear_combination h0
                  have hy_ne : y ≠ 0 := (mul_ne_zero_iff.mp h2y_ne).2
                  field_simp [hy_ne]
                have halg : 3 * x₀ ^ 2 + 2 * algebraMap F L a * x₀ + algebraMap F L b =
                    2 * (-y₀) * (algebraMap F L m * qb.α) +
                    (x₀ ^ 2 + algebraMap F L (c1 m) * x₀ + algebraMap F L (c0 m)) := by
                  dsimp only [c1, c0]; rw [hx0, hy0]
                  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                  linear_combination (2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
                have hy_neg : y = -y₀ := by rw [hy_eq, hxx]; ring
                rw [hxx]
                rw [hy_neg, hm] at hlam_tan
                linear_combination hlam_tan - halg
              · exact (mul_eq_zero.mp hp.symm).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hxx))
            have hcond : qb.im x ≠ 0 ∨ disc m = 0 := by
              by_cases him : qb.im x = 0
              · right
                have hx_self : qb.conj x = x := by
                  rw [qb.conj_apply]
                  conv_rhs => rw [qb.eq_re_add_im x]
                  simp [him]
                have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by
                  rw [hx_self] at hsum_x; linear_combination hsum_x
                have hdL : algebraMap F L (disc m) = 0 := by
                  dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
                  linear_combination (2 * x + algebraMap F L (c1 m)) * h2x - 4 * hroot
                exact (map_eq_zero_iff _ (algebraMap F L).injective).mp hdL
              · exact Or.inl him
            refine ⟨⟨(m, x), hroot, hcond⟩, ?_⟩
            ext1; dsimp only [toSQ]; rw [Point.some.injEq]
            exact ⟨rfl, hy_eq.symm⟩
      have hfiber_two (m : F) :
          (Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0)).card +
          (Finset.univ.filter (fun x : L =>
            x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
            (qb.im x ≠ 0 ∨ disc m = 0))).card = 2 := by
        have hsqF (x : F) : x ^ 2 + c1 m * x + c0 m = 0 ↔ (2 * x + c1 m) ^ 2 = disc m := by
          dsimp only [disc]
          constructor
          · intro h; linear_combination 4 * h
          · intro h
            have h4 : (4 : F) * (x ^ 2 + c1 m * x + c0 m) = 0 := by linear_combination h
            exact (mul_eq_zero.mp h4).resolve_left (by
              have : (4 : F) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2)
        have hsqL (x : L) :
            x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ↔
            (2 * x + algebraMap F L (c1 m)) ^ 2 = algebraMap F L (disc m) := by
          dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
          constructor
          · intro h; linear_combination 4 * h
          · intro h
            have h4 : (4 : L) * (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp h4).resolve_left (by
              have : (4 : L) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2L h2L)
        by_cases hdm0 : disc m = 0
        · have hF1 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) =
              {-c1 m / 2} := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsqF, hdm0,
              sq_eq_zero_iff]
            constructor
            · intro h; exact (eq_div_iff h2).mpr (by linear_combination h)
            · intro h; rw [h]; field_simp [h2]; ring
          have hL1 : Finset.univ.filter (fun x : L =>
              x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
              (qb.im x ≠ 0 ∨ disc m = 0)) = {-algebraMap F L (c1 m) / 2} := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsqL, hdm0,
              map_zero, sq_eq_zero_iff, or_true, and_true]
            constructor
            · intro h; exact (eq_div_iff h2L).mpr (by linear_combination h)
            · intro h; rw [h]; field_simp [h2L]; ring
          rw [hF1, hL1, card_singleton, card_singleton]
        · by_cases hsq : IsSquare (disc m)
          · obtain ⟨s, hs⟩ := hsq
            have hs_ne : s ≠ 0 := by intro h; apply hdm0; rw [hs, h, mul_zero]
            have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
            have hne_roots : (-c1 m + s) / 2 ≠ (-c1 m - s) / 2 := by
              intro h
              have : 2 * s = 0 := by
                have := congrArg (· * 2) h
                rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at this
                linear_combination this
              exact hs_ne ((mul_eq_zero.mp this).resolve_left h2)
            have hF2 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) =
                {(-c1 m + s) / 2, (-c1 m - s) / 2} := by
              ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hsqF, hs,
                ← sq, sq_eq_sq_iff_eq_or_eq_neg]
              constructor
              · rintro (h | h)
                · left; exact (eq_div_iff h2).mpr (by linear_combination h)
                · right; exact (eq_div_iff h2).mpr (by linear_combination h)
              · rintro (rfl | rfl)
                · left; field_simp [h2]; ring
                · right; field_simp [h2]; ring
            have hL0 : Finset.univ.filter (fun x : L =>
                x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
                (qb.im x ≠ 0 ∨ disc m = 0)) = ∅ := by
              ext x; simp only [mem_filter, mem_univ, true_and, hsqL, hs, ← sq, map_pow,
                sq_eq_sq_iff_eq_or_eq_neg, hs2, or_false, notMem_empty, iff_false, not_and]
              intro hx him
              rcases hx with h | h
              · have : x = algebraMap F L ((-c1 m + s) / 2) := by
                  rw [map_div₀, map_add, map_neg, map_ofNat]
                  exact (eq_div_iff h2L).mpr (by linear_combination h)
                exact him (by rw [this, qb.im_algebraMap])
              · have : x = algebraMap F L ((-c1 m - s) / 2) := by
                  rw [map_div₀, map_sub, map_neg, map_ofNat]
                  exact (eq_div_iff h2L).mpr (by linear_combination h)
                exact him (by rw [this, qb.im_algebraMap])
            rw [hF2, hL0, card_pair hne_roots, card_empty]
          · have hdiv_sq : IsSquare (disc m / qb.d) := by
              have hχ1 : quadraticChar F (disc m) = -1 :=
                quadraticChar_neg_one_iff_not_isSquare.mpr hsq
              have hχ2 : quadraticChar F qb.d = -1 :=
                quadraticChar_neg_one_iff_not_isSquare.mpr qb.hd
              have hχq : quadraticChar F (disc m / qb.d) = 1 := by
                have hmul : quadraticChar F (disc m / qb.d) * quadraticChar F qb.d =
                    quadraticChar F (disc m) := by
                  rw [← map_mul, div_mul_cancel₀ _ hd0]
                rw [hχ1, hχ2] at hmul; omega
              by_contra hnsq
              have := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
              rw [hχq] at this; norm_num at this
            obtain ⟨t, ht⟩ := hdiv_sq
            have ht_ne : t ≠ 0 := by
              intro h; apply hdm0
              have := congrArg (· * qb.d) ht
              rw [div_mul_cancel₀ _ hd0, h, zero_mul, zero_mul] at this; exact this
            have hdm_L : algebraMap F L (disc m) = (algebraMap F L t * qb.α) ^ 2 := by
              rw [mul_pow, qb.hα, ← map_pow, ← map_mul]
              congr 1; rw [sq, ← ht, div_mul_cancel₀ _ hd0]
            have hF0 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) = ∅ := by
              ext x; simp only [mem_filter, mem_univ, true_and, hsqF, notMem_empty, iff_false]
              intro h; exact hsq ⟨2 * x + c1 m, by rw [← sq]; exact h.symm⟩
            let r₁ : L := (-algebraMap F L (c1 m) + algebraMap F L t * qb.α) / 2
            let r₂ : L := (-algebraMap F L (c1 m) - algebraMap F L t * qb.α) / 2
            have hr_ne : r₁ ≠ r₂ := by
              intro h
              have : (2 : L) * (algebraMap F L t * qb.α) = 0 := by
                have := congrArg (· * 2) h
                dsimp only [r₁, r₂] at this
                rw [div_mul_cancel₀ _ h2L, div_mul_cancel₀ _ h2L] at this
                linear_combination this
              have htα : algebraMap F L t * qb.α = 0 := (mul_eq_zero.mp this).resolve_left h2L
              exact ht_ne ((map_eq_zero_iff _ (algebraMap F L).injective).mp
                ((mul_eq_zero.mp htα).resolve_right qb.α_ne_zero))
            have hL2 : Finset.univ.filter (fun x : L =>
                x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
                (qb.im x ≠ 0 ∨ disc m = 0)) = {r₁, r₂} := by
              ext x
              simp only [mem_filter, mem_univ, true_and, hsqL, hdm_L, sq_eq_sq_iff_eq_or_eq_neg,
                hdm0, or_false, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h | h, _⟩
                · left; dsimp only [r₁]; exact (eq_div_iff h2L).mpr (by linear_combination h)
                · right; dsimp only [r₂]; exact (eq_div_iff h2L).mpr (by linear_combination h)
              · rintro (rfl | rfl)
                · refine ⟨Or.inl (by dsimp only [r₁]; field_simp [h2L]; ring), ?_⟩
                  have hr1 : r₁ = algebraMap F L (-c1 m / 2) + algebraMap F L (t / 2) * qb.α := by
                    dsimp only [r₁]; simp only [map_div₀, map_neg, map_ofNat]; ring
                  rw [hr1, (qb.re_add_im_eq (u := -c1 m / 2) (v := t / 2)).2]
                  exact div_ne_zero ht_ne h2
                · refine ⟨Or.inr (by dsimp only [r₂]; field_simp [h2L]; ring), ?_⟩
                  have hr2 : r₂ = algebraMap F L (-c1 m / 2) + algebraMap F L (-t / 2) * qb.α := by
                    dsimp only [r₂]; simp only [map_div₀, map_neg, map_ofNat]; ring
                  rw [hr2, (qb.re_add_im_eq (u := -c1 m / 2) (v := -t / 2)).2]
                  exact div_ne_zero (neg_ne_zero.mpr ht_ne) h2
            rw [hF0, hL2, card_empty, card_pair hr_ne, zero_add]
      have hsum_roots : Nat.card RootsF + Nat.card RootsS = 2 * Nat.card F := by
        let _ : Fintype RootsF := Fintype.ofFinite _
        let _ : Fintype RootsS := Fintype.ofFinite _
        have hRF : Nat.card RootsF = ∑ m : F,
            (Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0)).card := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card RootsF =
              (Finset.univ.filter (fun p : F × F => p.2 ^ 2 + c1 p.1 * p.2 + c0 p.1 = 0)).card := by
            rw [Fintype.card_subtype]
          rw [this, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Finset.card_filter]
        have hRS : Nat.card RootsS = ∑ m : F,
            (Finset.univ.filter (fun x : L =>
              x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
              (qb.im x ≠ 0 ∨ disc m = 0))).card := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card RootsS =
              (Finset.univ.filter (fun p : F × L =>
                p.2 ^ 2 + algebraMap F L (c1 p.1) * p.2 + algebraMap F L (c0 p.1) = 0 ∧
                (qb.im p.2 ≠ 0 ∨ disc p.1 = 0))).card := by
            rw [Fintype.card_subtype]
          rw [this, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Finset.card_filter]
        rw [hRF, hRS, ← Finset.sum_add_distrib]
        simp_rw [hfiber_two, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          Nat.card_eq_fintype_card]
      have hadd := card_add_twist_odd h2 a b c qb.d qb.hd W hW Wd hWd
      rw [hRootsF_eq, hSQ_eq] at hsum_roots
      rw [← hEminus] at hadd
      change Nat.card SQ = Nat.card W.Point
      omega
  have : Finite WL.Point :=
    Finite.of_equiv (Option {xy : L × L // WL.Nonsingular xy.1 xy.2})
      WL.nonsingularPointEquiv.symm
  let _ : Fintype WL.Point := Fintype.ofFinite _
  let _ : Fintype Em := Fintype.ofFinite _
  have htotal : Fintype.card WL.Point = ∑ q : Em, Nat.card {P : WL.Point // φ P = q} := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Nat.card WL.Point = _
  rw [Nat.card_eq_fintype_card, htotal]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hEminus, mul_comm]

end OddChar
end OMA_ArtinQuad_A

namespace OMA_NFQuad_Local
open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDiscreteValuationRing
  IsDedekindDomain.HeightOneSpectrum IsLocalRing

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma point_card_change {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F := {
    toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := Prod.ext (by simp) (by simp; field_simp; ring)
    right_inv p := by ext <;> (simp; field_simp; ring) }
  have hns (p : F × F) :
      (C • W).toAffine.Nonsingular p.1 p.2 ↔ W.toAffine.Nonsingular (e p).1 (e p).2 := by
    have h : (⟨1, p.1, 0, p.2⟩ : VariableChange F) * C =
        ⟨C.u, 0, C.s, 0⟩ * ⟨1, (e p).1, 0, (e p).2⟩ := by
      ext <;> simp [e, VariableChange.mul_def] <;> ring
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← mul_smul, h, mul_smul]
    simp [variableChange_a₆]
  exact Nat.card_congr <| (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv hns).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma exists_integral_vc_of_unit_u (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (UI VI : WeierstrassCurve R) (D : VariableChange K)
    (hw : D • (UI.map (algebraMap R K)) = VI.map (algebraMap R K))
    (huV : valuation K (IsDiscreteValuationRing.maximalIdeal R) (D.u : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = D ∧ C' • UI = VI := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, algebraMap R K (u : R) = (D.u : K) := by
    have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
        ∃ w : Rˣ, algebraMap R K (w : R) = x := by
      obtain ⟨a, ha⟩ := hint
      exact ⟨(notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (ha ▸ hv))).unit, ha⟩
    rcases ValuationRing.isInteger_or_isInteger R (D.u : K) with h | h
    · exact lift D.u huV h
    · obtain ⟨w, hw⟩ := lift D.u⁻¹ (by simpa [v, Units.val_inv_eq_inv_val] using huV)
        (by simpa [Units.val_inv_eq_inv_val] using h)
      exact ⟨w⁻¹, by simp [hw, Units.val_inv_eq_inv_val]⟩
  obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R K r = D.r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 4 - (C UI.b₄ * X ^ 2 + C (2 * UI.b₆ + (u : R) ^ 6 * VI.b₆) * X +
        C (UI.b₈ - (u : R) ^ 8 * VI.b₈)), monic_X_pow_sub (by compute_degree; decide), ?_⟩
    have hq : D.r ^ 4 = (UI.map (algebraMap R K)).b₄ * D.r ^ 2 +
        (2 * (UI.map (algebraMap R K)).b₆ + (D.u : K) ^ 6 * (D • UI.map (algebraMap R K)).b₆) * D.r +
        ((UI.map (algebraMap R K)).b₈ - (D.u : K) ^ 8 * (D • UI.map (algebraMap R K)).b₈) := by
      rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp; ring
    rw [hw] at hq
    simpa [hu, map_ofNat] using sub_eq_zero.mpr hq
  have lift2 (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x + algebraMap R K b) :
      ∃ y : R, algebraMap R K y = x :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 2 - (C a * X + C b), monic_X_pow_sub (by compute_degree; decide), by
        simpa using sub_eq_zero.mpr h⟩
  obtain ⟨s, hs⟩ := lift2 D.s (-UI.a₁) (UI.a₂ + 3 * r - (u : R) ^ 2 * VI.a₂) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, hu, hr]
    change _ = _ + (_ - _ * (VI.map (algebraMap R K)).a₂)
    rw [← hw, variableChange_a₂, Units.val_inv_eq_inv_val]
    simp only [map_a₁, map_a₂]; field_simp; ring
  obtain ⟨t, ht⟩ := lift2 D.t (-UI.a₃ - r * UI.a₁)
      (UI.a₆ + r * UI.a₄ + r ^ 2 * UI.a₂ + r ^ 3 - (u : R) ^ 6 * VI.a₆) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, hu, hr]
    change _ = _ + (_ - _ * (VI.map (algebraMap R K)).a₆)
    rw [← hw, variableChange_a₆, Units.val_inv_eq_inv_val]
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; field_simp; ring
  let C' : VariableChange R := ⟨u, r, s, t⟩
  have hC' : C'.map (algebraMap R K) = D := VariableChange.ext (Units.ext hu) hr hs ht
  have hi : C' • UI = VI := WeierstrassCurve.map_injective (IsFractionRing.injective R K) <| by
    change (C' • UI).map (algebraMap R K) = VI.map (algebraMap R K)
    rw [← map_variableChange, hC']; exact hw
  exact ⟨C', hC', hi⟩
lemma val_Δ_le_of_isMinimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (A : WeierstrassCurve K) [IsMinimal R A] (G : VariableChange K) [IsIntegral R (G • A)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (G • A).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) A.Δ := by
  have h : valuation_Δ_aux R (G • A) ≤ valuation_Δ_aux R ((1 : VariableChange K) • A) :=
    le_of_not_gt fun h ↦
      (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := A))).2 h inferInstance
  rw [one_smul] at h
  change (valuation_Δ_aux R (G • A)).val ≤ (valuation_Δ_aux R A).val at h
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using h
lemma isMinimal_of_val_Δ_ge (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hmax : ∀ G : VariableChange K, IsIntegral R (G • W) →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (G • W).Δ ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  refine ⟨⟨by simpa using (inferInstance : IsIntegral R W), ?_⟩⟩
  intro G hG _
  have : IsIntegral R (G • W) := hG
  change (valuation_Δ_aux R (G • W)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
  exact hmax G hG
lemma isMinimal_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  refine isMinimal_of_val_Δ_ge R W fun G hG => ?_
  rw [hΔ]
  obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (G • W)
  rw [← hr]
  exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

lemma localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (WR : WeierstrassCurve R) [(WR.map (algebraMap R K)).IsElliptic]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1) :
    (WR.map (algebraMap R K)).localPolynomial R =
      1 - C ((Nat.card (ResidueField R) : ℤ) + 1 -
        (Nat.card (WR.map (residue R)).toAffine.Point : ℤ)) * X +
        C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  classical
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W := WR.map (algebraMap R K)
  have hW_int : IsIntegral R W := ⟨WR, rfl⟩
  have hW_min : IsMinimal R W :=
    isMinimal_of_good R W (by change v (WR.map (algebraMap R K)).Δ = 1; rw [WeierstrassCurve.map_Δ]; exact hΔ)
  let U := W.minimal R
  let D := (W.exists_isMinimal R).choose
  have hD : D • W = U := rfl
  have hDi : D⁻¹ • U = W := by rw [← hD, inv_smul_smul]
  have : IsIntegral R (D • W) := hD ▸ inferInstance
  have : IsIntegral R (D⁻¹ • U) := hDi ▸ inferInstance
  have hΔD : v (D • W).Δ = v W.Δ :=
    le_antisymm (val_Δ_le_of_isMinimal R W D)
      (by simpa only [hDi, hD] using val_Δ_le_of_isMinimal R U D⁻¹)
  have hΔU : v U.Δ = 1 := by
    rw [← hD, hΔD]; change v (WR.map (algebraMap R K)).Δ = 1; rw [WeierstrassCurve.map_Δ]; exact hΔ
  have huV : v (D.u : K) = 1 := by
    rw [variableChange_Δ, map_mul, map_pow] at hΔD
    have hp : v ((D.u⁻¹ : Kˣ) : K) ^ 12 = 1 :=
      mul_right_cancel₀ ((map_ne_zero v).mpr W.isUnit_Δ.ne_zero) (by simpa using hΔD)
    simpa [v, Units.val_inv_eq_inv_val] using
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  let UI := U.integralModel R
  have hw : D • WR.map (algebraMap R K) = UI.map (algebraMap R K) := by
    change D • W = (U.integralModel R).baseChange K
    rwa [baseChange_integralModel_eq]
  obtain ⟨C', -, hi⟩ := exists_integral_vc_of_unit_u R WR UI D hw huV
  have hred : U.reduction R = C'.map (residue R) • WR.map (residue R) := by
    rw [reduction, map_variableChange, hi]
  have hU_min : IsMinimal R U := inferInstance
  have hgood : U.HasGoodReduction R := by
    rw [hasGoodReduction_iff]; exact ⟨hU_min, hΔU⟩
  have hEll_red : (WR.map (residue R)).IsElliptic := by
    have h1 : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    rw [hred] at h1
    have h2 : ((C'.map (residue R))⁻¹ • (C'.map (residue R) • WR.map (residue R))).IsElliptic :=
      inferInstance
    rwa [inv_smul_smul] at h2
  change W.localPolynomial R = _
  unfold localPolynomial
  rw [if_pos hgood]
  change 1 - C ((Nat.card (ResidueField R) : ℤ) + 1 -
      (Nat.card (U.reduction R).toAffine.Point : ℤ)) * X +
      C (Nat.card (ResidueField R) : ℤ) * X ^ 2 = _
  rw [hred, point_card_change]

lemma card_point_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve.Affine F₁) [W.IsElliptic] :
    Nat.card (W.map e.toRingHom).Point = Nat.card W.Point := by
  have hns (p : F₁ × F₁) :
      W.Nonsingular p.1 p.2 ↔ (W.map e.toRingHom).Nonsingular (e p.1) (e p.2) :=
    (W.map_nonsingular e.injective p.1 p.2).symm
  let eqP : F₁ × F₁ ≃ F₂ × F₂ := Equiv.prodCongr e.toEquiv e.toEquiv
  exact (Nat.card_congr <| W.nonsingularPointEquiv.trans <|
    (eqP.subtypeEquiv hns).optionCongr.trans
      (W.map e.toRingHom).nonsingularPointEquiv.symm).symm

end OMA_NFQuad_Local

/-!
Good-prime local Euler factor equality for a short Weierstrass curve and its quadratic twist
over a quadratic extension of number fields.
-/

namespace OMA_NFQuadGood

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open ArithmeticFunction (ofPowerSeries ofPowerSeries_apply ofPowerSeries_apply_pow
  tendsTo_eulerProduct_ofPowerSeries)
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2
open OMA_ArtinQuad_A OMA_NFQuad_Local
open scoped Classical WeierstrassCurve.Affine

/- ### Section 1: Residue field equivalence and good-reduction local polynomial -/

noncomputable def residueEquiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  let f0 : (𝓞 K ⧸ v.asIdeal) →+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
    Ideal.quotientMap (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers (K := K) v).symm)
  have hbij : Function.Bijective f0 :=
    ⟨Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers (K := K) v)),
     fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := exists_valued_sub_lt_one (K := K) v x
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      change Ideal.quotientMap (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
        (le_of_eq (comap_maximalIdeal_adicCompletionIntegers (K := K) v).symm)
        (Ideal.Quotient.mk v.asIdeal a) = _
      rw [Ideal.quotientMap_mk]
      refine (Ideal.Quotient.eq).mpr ?_
      refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
        (WithZero (Multiplicative ℤ))))).mpr ?_
      rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
        v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
        from rfl, Valuation.map_sub_swap]
      exact ha⟩
  RingEquiv.ofBijective
    (f := (f0 : (𝓞 K ⧸ v.asIdeal) →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    hbij

lemma residueEquiv_mk {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    residueEquiv v (Ideal.Quotient.mk v.asIdeal x) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) x) :=
  rfl

lemma isUnit_algebraMap_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ∉ v.asIdeal) :
    IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) x) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hmem
  exact hx ((comap_maximalIdeal_adicCompletionIntegers (K := K) v) ▸ hmem)

lemma valuation_eq_one_of_isUnit {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {u : R} (hu : IsUnit u) :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (algebraMap R K u) = 1 := by
  obtain ⟨U, rfl⟩ := hu
  set val := HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : val (algebraMap R K (U : R)) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (U : R)
  have h2 : val (algebraMap R K ((U⁻¹ : Rˣ) : R)) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) ((U⁻¹ : Rˣ) : R)
  have hmul : val (algebraMap R K (U : R)) * val (algebraMap R K ((U⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  have hlt' : val (algebraMap R K (U : R)) < 1 := lt_of_not_ge hlt
  have hprod : val (algebraMap R K (U : R)) * val (algebraMap R K ((U⁻¹ : Rˣ) : R)) < 1 := by
    have hle : val (algebraMap R K (U : R)) * val (algebraMap R K ((U⁻¹ : Rˣ) : R)) ≤
        val (algebraMap R K (U : R)) * 1 := by gcongr
    exact lt_of_le_of_lt hle (by simpa using hlt')
  exact ne_of_lt hprod hmul

lemma localPoly_short_good {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (a b : K) (na ma nb mb nΔ mΔ : 𝓞 K)
    (ha : a = algebraMap (𝓞 K) K na / algebraMap (𝓞 K) K ma)
    (hb : b = algebraMap (𝓞 K) K nb / algebraMap (𝓞 K) K mb)
    (W : WeierstrassCurve K) (hW : W = ⟨0, 0, 0, a, b⟩) [W.IsElliptic]
    (hΔ : W.Δ = algebraMap (𝓞 K) K nΔ / algebraMap (𝓞 K) K mΔ)
    (hma : ma ∉ v.asIdeal) (hmb : mb ∉ v.asIdeal)
    (hnΔ : nΔ ∉ v.asIdeal) (hmΔ : mΔ ∉ v.asIdeal) :
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let π := Ideal.Quotient.mk v.asIdeal
    let Wk : WeierstrassCurve.Affine (𝓞 K ⧸ v.asIdeal) := ⟨0, 0, 0, π na / π ma, π nb / π mb⟩
    Wk.IsElliptic ∧
    (W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      1 - C ((Nat.card (𝓞 K ⧸ v.asIdeal) : ℤ) + 1 - (Nat.card Wk.Point : ℤ)) * X +
        C (Nat.card (𝓞 K ⧸ v.asIdeal) : ℤ) * X ^ 2 := by
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let π := Ideal.Quotient.mk v.asIdeal
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let uma : Rˣ := (isUnit_algebraMap_adicCompletionIntegers v hma).unit
  let umb : Rˣ := (isUnit_algebraMap_adicCompletionIntegers v hmb).unit
  let unΔ : Rˣ := (isUnit_algebraMap_adicCompletionIntegers v hnΔ).unit
  let umΔ : Rˣ := (isUnit_algebraMap_adicCompletionIntegers v hmΔ).unit
  have huma : (uma : R) = algebraMap (𝓞 K) R ma := (isUnit_algebraMap_adicCompletionIntegers v hma).unit_spec
  have humb : (umb : R) = algebraMap (𝓞 K) R mb := (isUnit_algebraMap_adicCompletionIntegers v hmb).unit_spec
  have hunΔ : (unΔ : R) = algebraMap (𝓞 K) R nΔ := (isUnit_algebraMap_adicCompletionIntegers v hnΔ).unit_spec
  have humΔ : (umΔ : R) = algebraMap (𝓞 K) R mΔ := (isUnit_algebraMap_adicCompletionIntegers v hmΔ).unit_spec
  have hinv_map (u : Rˣ) :
      algebraMap R Kv ((u⁻¹ : Rˣ) : R) = (algebraMap R Kv (u : R))⁻¹ := by
    have hmul : algebraMap R Kv ((u⁻¹ : Rˣ) : R) * algebraMap R Kv (u : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hne : algebraMap R Kv (u : R) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hcomp (x : 𝓞 K) :
      algebraMap R Kv (algebraMap (𝓞 K) R x) = algebraMap K Kv (algebraMap (𝓞 K) K x) := rfl
  let aR : R := algebraMap (𝓞 K) R na * ((uma⁻¹ : Rˣ) : R)
  let bR : R := algebraMap (𝓞 K) R nb * ((umb⁻¹ : Rˣ) : R)
  let WR : WeierstrassCurve R := ⟨0, 0, 0, aR, bR⟩
  have hWR_map : WR.map (algebraMap R Kv) = W.baseChange Kv := by
    rw [hW]
    change WR.map (algebraMap R Kv) = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).map (algebraMap K Kv)
    ext <;> simp only [WeierstrassCurve.map, WR, aR, bR, map_zero, map_mul, map_inv₀,
      hinv_map, huma, humb, hcomp, ha, hb, div_eq_mul_inv]
  have hWR_Δ : WR.Δ = ((unΔ * umΔ⁻¹ : Rˣ) : R) := by
    apply IsFractionRing.injective R Kv
    rw [← WeierstrassCurve.map_Δ, hWR_map]
    change (W.map (algebraMap K Kv)).Δ = algebraMap R Kv ((unΔ * umΔ⁻¹ : Rˣ) : R)
    rw [WeierstrassCurve.map_Δ, hΔ, map_div₀, div_eq_mul_inv, Units.val_mul, map_mul,
      hinv_map, hunΔ, humΔ, hcomp, hcomp]
  have hΔ_unit : IsUnit WR.Δ := hWR_Δ ▸ Units.isUnit _
  have hΔ_val : HeightOneSpectrum.valuation Kv (IsDiscreteValuationRing.maximalIdeal R)
      (algebraMap R Kv WR.Δ) = 1 := valuation_eq_one_of_isUnit hΔ_unit
  let Wk : WeierstrassCurve.Affine (𝓞 K ⧸ v.asIdeal) := ⟨0, 0, 0, π na / π ma, π nb / π mb⟩
  let e := residueEquiv v
  have hWk_map : Wk.map e.toRingHom = WR.map (IsLocalRing.residue R) := by
    have hinv_res (u : Rˣ) :
        IsLocalRing.residue R ((u⁻¹ : Rˣ) : R) = (IsLocalRing.residue R (u : R))⁻¹ := by
      have hmul : IsLocalRing.residue R ((u⁻¹ : Rˣ) : R) * IsLocalRing.residue R (u : R) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      exact eq_inv_of_mul_eq_one_left hmul
    ext <;> (simp only [WeierstrassCurve.map, Wk, WR, aR, bR, map_zero, map_mul, map_inv₀,
      div_eq_mul_inv, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e, π, residueEquiv_mk,
      hinv_res, huma, humb]; try rfl)
  have hWk_ell : Wk.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr fun h0 => ?_⟩
    have h1 : (Wk.map e.toRingHom).Δ = 0 := by
      rw [WeierstrassCurve.map_Δ, h0, map_zero]
    rw [hWk_map, WeierstrassCurve.map_Δ] at h1
    have h2 : IsUnit (IsLocalRing.residue R WR.Δ) := hΔ_unit.map (IsLocalRing.residue R)
    exact h2.ne_zero h1
  have : Wk.IsElliptic := hWk_ell
  have : (WR.map (algebraMap R Kv)).IsElliptic := by
    rw [hWR_map]
    refine ⟨?_⟩
    change IsUnit (W.map (algebraMap K Kv)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map (algebraMap K Kv)
  have hloc := localPolynomial_of_good R WR hΔ_val
  rw [hWR_map] at hloc
  have hcard_k : Nat.card (IsLocalRing.ResidueField R) = Nat.card (𝓞 K ⧸ v.asIdeal) :=
    Nat.card_congr e.symm.toEquiv
  have hcard_pt : Nat.card (WR.map (IsLocalRing.residue R)).toAffine.Point = Nat.card Wk.Point := by
    have hpt := card_point_ringEquiv e Wk
    simpa only [← hWk_map] using hpt
  rw [hcard_k, hcard_pt] at hloc
  exact ⟨hWk_ell, hloc⟩

/- ### Section 2: `ofPowerSeries` identities for inert primes -/

lemma ofPowerSeries_C_eq (q₁ q₂ : ℕ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) (c : ℤ) :
    ofPowerSeries q₁ (PowerSeries.C c) = ofPowerSeries q₂ (PowerSeries.C c) := by
  ext n
  by_cases hn : n = 1
  · subst hn
    have h1 : (1 : ℕ) = q₁ ^ 0 := by simp
    have h2 : (1 : ℕ) = q₂ ^ 0 := by simp
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    rw [ofPowerSeries_apply_pow hq₁, ofPowerSeries_apply_pow hq₂]
  · have hside (q : ℕ) (hq : 1 < q) : ofPowerSeries q (PowerSeries.C c) n = 0 := by
      by_cases hr : n ∈ Set.range (fun i : ℕ => q ^ i)
      · obtain ⟨j, rfl⟩ := hr
        rw [ofPowerSeries_apply_pow hq]
        have hj : j ≠ 0 := by rintro rfl; exact hn rfl
        rw [PowerSeries.coeff_C, if_neg hj]
      · rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hr]; rfl
    rw [hside q₁ hq₁, hside q₂ hq₂]

lemma ofPowerSeries_sq_X (q : ℕ) (hq : 1 < q) :
    ofPowerSeries (q ^ 2) (PowerSeries.X : PowerSeries ℤ) =
      ofPowerSeries q (PowerSeries.X ^ 2 : PowerSeries ℤ) := by
  have hq2 : 1 < q ^ 2 := by nlinarith
  ext n
  by_cases hn : n = q ^ 2
  · subst hn
    rw [show ofPowerSeries (q ^ 2) (PowerSeries.X : PowerSeries ℤ) (q ^ 2) =
        ofPowerSeries (q ^ 2) (PowerSeries.X : PowerSeries ℤ) ((q ^ 2) ^ 1) by simp]
    rw [ofPowerSeries_apply_pow hq2, ofPowerSeries_apply_pow hq]
    simp
  · have hlhs : ofPowerSeries (q ^ 2) (PowerSeries.X : PowerSeries ℤ) n = 0 := by
      by_cases hr : n ∈ Set.range (fun i : ℕ => (q ^ 2) ^ i)
      · obtain ⟨j, rfl⟩ := hr
        rw [ofPowerSeries_apply_pow hq2]
        have hj : j ≠ 1 := by rintro rfl; exact hn (by ring)
        simp [PowerSeries.coeff_X, hj]
      · rw [ofPowerSeries_apply hq2, Function.extend_apply' _ _ _ hr]; rfl
    have hrhs : ofPowerSeries q (PowerSeries.X ^ 2 : PowerSeries ℤ) n = 0 := by
      by_cases hr : n ∈ Set.range (fun i : ℕ => q ^ i)
      · obtain ⟨j, rfl⟩ := hr
        rw [ofPowerSeries_apply_pow hq]
        have hj : j ≠ 2 := by rintro rfl; exact hn rfl
        simp [PowerSeries.coeff_X_pow, hj]
      · rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hr]; rfl
    rw [hlhs, hrhs]

lemma ofPowerSeries_inert_mul (q : ℕ) (hq : 1 < q) (a : ℤ) :
    let P1 : ℤ[X] := 1 - C a * X + C (q : ℤ) * X ^ 2
    let P2 : ℤ[X] := 1 + C a * X + C (q : ℤ) * X ^ 2
    let P3 : ℤ[X] := 1 - C (a ^ 2 - 2 * (q : ℤ)) * X + C ((q : ℤ) ^ 2) * X ^ 2
    ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1) =
      ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
        ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1) := by
  intro P1 P2 P3
  have hq2 : 1 < q ^ 2 := by nlinarith
  have hP12 : P1 * P2 = 1 - C (a ^ 2 - 2 * (q : ℤ)) * X ^ 2 + C ((q : ℤ) ^ 2) * X ^ 4 := by
    dsimp only [P1, P2]
    have h := inert_good_polynomial (C (q : ℤ)) (C a) (X : ℤ[X])
    simpa [map_pow, map_sub, map_mul, map_ofNat] using h
  have hPeq : ofPowerSeries (q ^ 2) (P3 : PowerSeries ℤ) =
      ofPowerSeries q (P1 : PowerSeries ℤ) * ofPowerSeries q (P2 : PowerSeries ℤ) := by
    rw [← map_mul, ← Polynomial.coe_mul, hP12]
    have hP3' : (P3 : PowerSeries ℤ) =
        1 - PowerSeries.C (a ^ 2 - 2 * (q : ℤ)) * PowerSeries.X +
          PowerSeries.C ((q : ℤ) ^ 2) * PowerSeries.X ^ 2 := by
      simp only [P3, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    have hP12' : ((1 - C (a ^ 2 - 2 * (q : ℤ)) * X ^ 2 + C ((q : ℤ) ^ 2) * X ^ 4 : ℤ[X]) :
        PowerSeries ℤ) =
        1 - PowerSeries.C (a ^ 2 - 2 * (q : ℤ)) * PowerSeries.X ^ 2 +
          PowerSeries.C ((q : ℤ) ^ 2) * (PowerSeries.X ^ 2) ^ 2 := by
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [hP3', hP12']
    simp only [map_add, map_sub, map_one, map_mul, map_pow,
      ofPowerSeries_C_eq (q ^ 2) q hq2 hq, ofPowerSeries_sq_X q hq]
  have hc1 : (P1 : PowerSeries ℤ).constantCoeff = 1 := by simp [P1]
  have hc2 : (P2 : PowerSeries ℤ).constantCoeff = 1 := by simp [P2]
  have hc3 : (P3 : PowerSeries ℤ).constantCoeff = 1 := by simp [P3]
  have hinv1 : ofPowerSeries q (P1 : PowerSeries ℤ) *
      ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ 1 hc1, map_one]
  have hinv2 : ofPowerSeries q (P2 : PowerSeries ℤ) *
      ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ 1 hc2, map_one]
  have hinv3 : ofPowerSeries (q ^ 2) (P3 : PowerSeries ℤ) *
      ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ 1 hc3, map_one]
  have hinv12 : ofPowerSeries (q ^ 2) (P3 : PowerSeries ℤ) *
      (ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
        ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1)) = 1 := by
    rw [hPeq]
    calc (ofPowerSeries q (P1 : PowerSeries ℤ) * ofPowerSeries q (P2 : PowerSeries ℤ)) *
          (ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
            ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1))
        = (ofPowerSeries q (P1 : PowerSeries ℤ) *
            ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1)) *
          (ofPowerSeries q (P2 : PowerSeries ℤ) *
            ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1)) := by ring
      _ = 1 * 1 := by rw [hinv1, hinv2]
      _ = 1 := one_mul 1
  calc ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1)
      = ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1) * 1 :=
        (mul_one _).symm
    _ = ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1) *
        (ofPowerSeries (q ^ 2) (P3 : PowerSeries ℤ) *
          (ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
            ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1))) := by
        rw [hinv12]
    _ = (ofPowerSeries (q ^ 2) (P3 : PowerSeries ℤ) *
          ofPowerSeries (q ^ 2) (PowerSeries.invOfUnit (P3 : PowerSeries ℤ) 1)) *
        (ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
          ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1)) := by ring
    _ = ofPowerSeries q (PowerSeries.invOfUnit (P1 : PowerSeries ℤ) 1) *
          ofPowerSeries q (PowerSeries.invOfUnit (P2 : PowerSeries ℤ) 1) := by
        rw [hinv3, one_mul]

/- ### Section 3: Explicit inclusion `𝓞 K →+* 𝓞 F` and prime-power Euler product -/

def ringOfIntegersMap {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] : 𝓞 K →+* 𝓞 F where
  toFun x := ⟨algebraMap K F x.1, x.2.map (algebraMap K F).toIntAlgHom⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma ringOfIntegersMap_injective {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] :
    Function.Injective (ringOfIntegersMap (K := K) (F := F)) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap K F).injective (congrArg Subtype.val h)

lemma exists_frac_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ n m : 𝓞 K, m ≠ 0 ∧ x = algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m := by
  obtain ⟨⟨n, m⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hm0 : (m : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero m.2
  have hmK : algebraMap (𝓞 K) K (m : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hm0
  exact ⟨n, m, hm0, (eq_div_iff hmK).mpr h⟩

lemma prime_eq_of_mem_asIdeal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) (hrv : (r : 𝓞 K) ∈ v.asIdeal) :
    p = r := by
  by_contra hne
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hne
  have hbez := Nat.gcd_eq_gcd_ab p r
  rw [hcop.gcd_eq_one] at hbez
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have hcast : (1 : 𝓞 K) = ((p : ℤ) : 𝓞 K) * (Nat.gcdA p r : 𝓞 K) +
        ((r : ℤ) : 𝓞 K) * (Nat.gcdB p r : 𝓞 K) := by
      exact_mod_cast hbez
    rw [hcast]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
    · simpa using hpv
    · simpa using hrv
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma char_residue_eq_of_mem {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) :
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    ringChar (𝓞 K ⧸ v.asIdeal) = p := by
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hp0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal) p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpv
  have hdvd : ringChar (𝓞 K ⧸ v.asIdeal) ∣ p := ringChar.dvd hp0
  have hne1 : ringChar (𝓞 K ⧸ v.asIdeal) ≠ 1 := by
    intro h1
    have hzero : ((1 : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 :=
      (ringChar.spec (𝓞 K ⧸ v.asIdeal) 1).mpr (by rw [h1])
    simp at hzero
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

noncomputable def placesAbovePrime (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (((Ring.HasFiniteQuotients.finite_setOfPred_mem (p : 𝓞 K)
      (by exact_mod_cast hp.ne_zero)).preimage
    (fun _ _ _ _ h => HeightOneSpectrum.ext h))).toFinset

lemma mem_placesAbovePrime {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ placesAbovePrime K p hp ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  simp [placesAbovePrime]

lemma LFunction_prime_pow_eq_prod {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    W.LFunction (p ^ k) =
      (∏ v ∈ placesAbovePrime K p hp,
        (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K))
        (p ^ k) := by
  let V := HeightOneSpectrum (𝓞 K)
  let q := fun v : V => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  let I := fun v : V =>
    (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F := fun v : V => ofPowerSeries (q v) (I v)
  have hi (v : V) : (I v).constantCoeff = 1 := by simp [I, WeierstrassCurve.localPowerSeries]
  haveI : Northcott q := local_card_northcott
  have hev : ∀ᶠ s : Finset V in atTop, (∏ v ∈ s, F v) (p ^ k) = W.LFunction (p ^ k) :=
    tendsTo_eulerProduct_ofPowerSeries q I hi (p ^ k)
  obtain ⟨s, hs, hsub⟩ := (hev.and (Filter.eventually_ge_atTop (placesAbovePrime K p hp))).exists
  rw [← hs, ← Finset.prod_sdiff hsub, mul_comm]
  apply mul_apply_prime_pow_of_trivial _ _ hp
  intro j
  apply prod_apply_prime_pow_of_trivial _ hp
  intro v hv i
  have hnot : (p : 𝓞 K) ∉ v.asIdeal := by
    intro hmem
    exact (Finset.mem_sdiff.mp hv).2 ((mem_placesAbovePrime hp v).mpr hmem)
  obtain ⟨r, e, he, hrmem, hr, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hne : r ≠ p := by
    rintro rfl
    exact hnot hrmem
  have hqv : q v = r ^ e := (local_card_eq_norm v).trans hnorm
  simpa only [F, hqv] using factor_trivial_other_prime p r e hp hr he hne (I v) (hi v) i

noncomputable def placeDown {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.comap (ringOfIntegersMap (K := K) (F := F))
  isPrime := w.isPrime.comap _
  ne_bot := by
    obtain ⟨r, -, -, hrmem, hr, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
    intro hbot
    have hmem : (r : 𝓞 K) ∈ w.asIdeal.comap (ringOfIntegersMap (K := K) (F := F)) := by
      simpa [Ideal.mem_comap] using hrmem
    rw [hbot, Ideal.mem_bot] at hmem
    have h0 : (r : ℕ) = 0 := by exact_mod_cast hmem
    exact hr.ne_zero h0

lemma placeDown_mem_prime {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) :
    (p : 𝓞 K) ∈ (placeDown (K := K) w).asIdeal ↔ (p : 𝓞 F) ∈ w.asIdeal := by
  simp [placeDown, Ideal.mem_comap]

/- ### Section 4: Quadratic integral structure and good-prime splitting/inertia -/

section QuadExtension

variable {K F : Type} [Field K] [NumberField K] [DecidableEq K]
  [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
  [IsScalarTower ℚ K F] [FiniteDimensional K F]

lemma quad_basis_and_conj
    (d : K) (t : F) (hdeg : Module.finrank K F = 2)
    (hd : ¬ IsSquare d) (ht2 : t ^ 2 = algebraMap K F d)
    (nd md : 𝓞 K) (hmd : md ≠ 0)
    (hd_eq : d = algebraMap (𝓞 K) K nd / algebraMap (𝓞 K) K md) :
    let ιO := ringOfIntegersMap (K := K) (F := F)
    let d' : 𝓞 K := nd * md
    ∃ t' : 𝓞 F,
      t' ^ 2 = ιO d' ∧
      (∀ u w : 𝓞 K, ιO u + ιO w * t' = 0 → u = 0 ∧ w = 0) ∧
      (∀ x : 𝓞 F, ∃ u w : 𝓞 K, ιO (2 * d') * x = ιO u + ιO w * t') := by
  intro ιO d'
  have hmdK : algebraMap (𝓞 K) K md ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hmd
  let tF : F := algebraMap K F (algebraMap (𝓞 K) K md) * t
  have htF2 : tF ^ 2 = algebraMap K F (d' : K) := by
    dsimp only [tF, d']
    rw [mul_pow, ht2, ← map_pow, ← map_mul, hd_eq]
    congr 1
    simp only [map_mul]
    field_simp [hmdK]
  have hd'_not_sq : ¬ IsSquare (d' : K) := by
    rintro ⟨u, hu⟩
    apply hd
    refine ⟨u / algebraMap (𝓞 K) K md, ?_⟩
    rw [hd_eq]
    have hu' : (algebraMap (𝓞 K) K nd) * (algebraMap (𝓞 K) K md) = u * u := by
      simpa [d', map_mul] using hu
    field_simp [hmdK]
    linear_combination hu'
  have htF_not_K : ∀ α : K, tF ≠ algebraMap K F α := by
    intro α hα
    apply hd'_not_sq
    refine ⟨α, ?_⟩
    apply (algebraMap K F).injective
    rw [map_mul, ← sq, ← hα, htF2]
  have hli : LinearIndependent K (![(1 : F), tF]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : algebraMap K F (g 0) + algebraMap K F (g 1) * tF = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply htF_not_K (-(g 0) / g 1)
      have h1F : algebraMap K F (g 1) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K F).injective).mpr h1
      rw [map_div₀, map_neg]
      exact (eq_div_iff h1F).mpr (by linear_combination h0)
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap K F).injective).mp h0
    intro i; fin_cases i <;> assumption
  have hspan : ∀ z : F, ∃ α β : K, z = algebraMap K F α + algebraMap K F β * tF := by
    have htop : Submodule.span K (Set.range (![(1 : F), tF])) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hdeg])
    intro z
    have hz : z ∈ Submodule.span K (Set.range (![(1 : F), tF])) := by rw [htop]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, hc⟩ := hz
    refine ⟨c 0, c 1, ?_⟩
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hc.symm
  have huniq : ∀ α₁ β₁ α₂ β₂ : K,
      algebraMap K F α₁ + algebraMap K F β₁ * tF =
        algebraMap K F α₂ + algebraMap K F β₂ * tF → α₁ = α₂ ∧ β₁ = β₂ := by
    intro α₁ β₁ α₂ β₂ h
    have h0 : algebraMap K F (α₁ - α₂) + algebraMap K F (β₁ - β₂) * tF = 0 := by
      rw [map_sub, map_sub]; linear_combination h
    have hβ : β₁ = β₂ := by
      by_contra hne
      have hne' : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hne
      apply htF_not_K (-(α₁ - α₂) / (β₁ - β₂))
      have hneF : algebraMap K F (β₁ - β₂) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K F).injective).mpr hne'
      rw [map_div₀, map_neg]
      exact (eq_div_iff hneF).mpr (by linear_combination h0)
    subst hβ
    have hα : α₁ = α₂ := (algebraMap K F).injective (by linear_combination h)
    exact ⟨hα, rfl⟩
  let reF : F → K := fun z => (hspan z).choose
  let imF : F → K := fun z => (hspan z).choose_spec.choose
  have hdecomp (z : F) : z = algebraMap K F (reF z) + algebraMap K F (imF z) * tF :=
    (hspan z).choose_spec.choose_spec
  have hre_im (α β : K) :
      reF (algebraMap K F α + algebraMap K F β * tF) = α ∧
      imF (algebraMap K F α + algebraMap K F β * tF) = β :=
    huniq _ _ _ _ (hdecomp _).symm
  let σ : F →+* F :=
    { toFun := fun z => algebraMap K F (reF z) - algebraMap K F (imF z) * tF
      map_one' := by
        have h1 := hre_im 1 0
        simp only [map_one, map_zero, zero_mul, add_zero] at h1
        rw [h1.1, h1.2]; simp
      map_zero' := by
        have h0 := hre_im 0 0
        simp only [map_zero, zero_mul, add_zero] at h0
        rw [h0.1, h0.2]; simp
      map_add' := fun x y => by
        have hxy : x + y = algebraMap K F (reF x + reF y) +
            algebraMap K F (imF x + imF y) * tF := by
          conv_lhs => rw [hdecomp x, hdecomp y]
          simp only [map_add]; ring
        have h := hre_im (reF x + reF y) (imF x + imF y)
        rw [← hxy] at h
        rw [h.1, h.2, map_add, map_add]; ring
      map_mul' := fun x y => by
        have hxy : x * y = algebraMap K F (reF x * reF y + imF x * imF y * (d' : K)) +
            algebraMap K F (reF x * imF y + imF x * reF y) * tF := by
          conv_lhs => rw [hdecomp x, hdecomp y]
          have : (algebraMap K F (reF x) + algebraMap K F (imF x) * tF) *
              (algebraMap K F (reF y) + algebraMap K F (imF y) * tF) =
              algebraMap K F (reF x) * algebraMap K F (reF y) +
              algebraMap K F (imF x) * algebraMap K F (imF y) * tF ^ 2 +
              (algebraMap K F (reF x) * algebraMap K F (imF y) +
                algebraMap K F (imF x) * algebraMap K F (reF y)) * tF := by ring
          rw [this, htF2]
          simp only [map_add, map_mul]
        have h := hre_im (reF x * reF y + imF x * imF y * (d' : K))
          (reF x * imF y + imF x * reF y)
        rw [← hxy] at h
        rw [h.1, h.2]
        simp only [map_add, map_mul]
        calc algebraMap K F (reF x) * algebraMap K F (reF y) +
              algebraMap K F (imF x) * algebraMap K F (imF y) * algebraMap K F (d' : K) -
              (algebraMap K F (reF x) * algebraMap K F (imF y) +
                algebraMap K F (imF x) * algebraMap K F (reF y)) * tF
            = algebraMap K F (reF x) * algebraMap K F (reF y) +
              algebraMap K F (imF x) * algebraMap K F (imF y) * tF ^ 2 -
              (algebraMap K F (reF x) * algebraMap K F (imF y) +
                algebraMap K F (imF x) * algebraMap K F (reF y)) * tF := by rw [htF2]
          _ = (algebraMap K F (reF x) - algebraMap K F (imF x) * tF) *
              (algebraMap K F (reF y) - algebraMap K F (imF y) * tF) := by ring }
  have htF_int : _root_.IsIntegral ℤ tF := by
    obtain ⟨p, hp_monic, hp_eval⟩ := d'.2.map (algebraMap K F).toIntAlgHom
    refine ⟨p.comp (Polynomial.X ^ 2),
      hp_monic.comp (Polynomial.monic_X_pow 2) (by norm_num), ?_⟩
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, htF2]
    exact hp_eval
  let t' : 𝓞 F := ⟨tF, htF_int⟩
  refine ⟨t', Subtype.ext htF2, ?_, ?_⟩
  · intro u w huw
    have hF : algebraMap K F (u : K) + algebraMap K F (w : K) * tF =
        algebraMap K F 0 + algebraMap K F 0 * tF := by
      have h1 : algebraMap K F (u : K) + algebraMap K F (w : K) * tF = 0 :=
        congrArg Subtype.val huw
      rw [h1]; simp
    obtain ⟨hu, hw⟩ := huniq _ _ _ _ hF
    exact ⟨Subtype.ext hu, Subtype.ext hw⟩
  · intro x
    let α := reF x.1
    let β := imF x.1
    have hx_decomp : x.1 = algebraMap K F α + algebraMap K F β * tF := hdecomp x.1
    have hσx : σ x.1 = algebraMap K F α - algebraMap K F β * tF := rfl
    have hσx_int : _root_.IsIntegral ℤ (σ x.1) := x.2.map σ.toIntAlgHom
    have hsum_int : _root_.IsIntegral ℤ (algebraMap K F (2 * α)) := by
      have heq : x.1 + σ x.1 = algebraMap K F (2 * α) := by
        rw [hσx, hx_decomp, map_mul, map_ofNat]; ring
      rw [← heq]
      exact x.2.add hσx_int
    have h2α_int : _root_.IsIntegral ℤ (2 * α) :=
      (isIntegral_algebraMap_iff (algebraMap K F).injective).mp hsum_int
    have hdiff_int : _root_.IsIntegral ℤ (algebraMap K F (2 * (d' : K) * β)) := by
      have heq : tF * (x.1 - σ x.1) = algebraMap K F (2 * (d' : K) * β) := by
        rw [hσx, hx_decomp]
        calc tF * (algebraMap K F α + algebraMap K F β * tF -
                (algebraMap K F α - algebraMap K F β * tF))
            = 2 * tF ^ 2 * algebraMap K F β := by ring
          _ = 2 * algebraMap K F (d' : K) * algebraMap K F β := by rw [htF2]
          _ = algebraMap K F (2 * (d' : K) * β) := by simp [map_mul, map_ofNat]
      rw [← heq]
      exact htF_int.mul (x.2.sub hσx_int)
    have h2dβ_int : _root_.IsIntegral ℤ (2 * (d' : K) * β) :=
      (isIntegral_algebraMap_iff (algebraMap K F).injective).mp hdiff_int
    let u0 : 𝓞 K := ⟨2 * α, h2α_int⟩
    let w0 : 𝓞 K := ⟨2 * (d' : K) * β, h2dβ_int⟩
    refine ⟨d' * u0, w0, Subtype.ext ?_⟩
    change algebraMap K F ((2 * d' : 𝓞 K) : K) * x.1 =
      algebraMap K F ((d' * u0 : 𝓞 K) : K) + algebraMap K F (w0 : K) * tF
    rw [hx_decomp]
    have h1 : ((2 * d' : 𝓞 K) : K) = 2 * (d' : K) := by
      change ((2 : 𝓞 K) : K) * (d' : K) = 2 * (d' : K); rfl
    have h2 : ((d' * u0 : 𝓞 K) : K) = (d' : K) * (2 * α) := rfl
    have h3 : (w0 : K) = 2 * (d' : K) * β := rfl
    rw [h1, h2, h3]
    simp only [map_mul, map_ofNat]
    ring

lemma quad_quotient_basis
    (d' : 𝓞 K) (t' : 𝓞 F)
    (ht'2 : t' ^ 2 = ringOfIntegersMap (K := K) (F := F) d')
    (huniq : ∀ u w : 𝓞 K,
      ringOfIntegersMap (K := K) (F := F) u + ringOfIntegersMap (K := K) (F := F) w * t' = 0 →
        u = 0 ∧ w = 0)
    (hspan : ∀ x : 𝓞 F, ∃ u w : 𝓞 K,
      ringOfIntegersMap (K := K) (F := F) (2 * d') * x =
        ringOfIntegersMap (K := K) (F := F) u + ringOfIntegersMap (K := K) (F := F) w * t')
    (v : HeightOneSpectrum (𝓞 K))
    (h2v : (2 : 𝓞 K) ∉ v.asIdeal) (hd'v : d' ∉ v.asIdeal) :
    let ιO := ringOfIntegersMap (K := K) (F := F)
    let I := Ideal.map ιO v.asIdeal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let j : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 F ⧸ I) := Ideal.quotientMap I ιO Ideal.le_comap_map
    let τ : 𝓞 F ⧸ I := Ideal.Quotient.mk I t'
    I ≠ ⊥ ∧
    τ ^ 2 = j (Ideal.Quotient.mk v.asIdeal d') ∧
    (∀ y : 𝓞 F ⧸ I, ∃ u w : 𝓞 K ⧸ v.asIdeal, y = j u + j w * τ) ∧
    (∀ u w : 𝓞 K ⧸ v.asIdeal, j u + j w * τ = 0 → u = 0 ∧ w = 0) := by
  intro ιO I
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let j : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 F ⧸ I) := Ideal.quotientMap I ιO Ideal.le_comap_map
  let τ : 𝓞 F ⧸ I := Ideal.Quotient.mk I t'
  have h2d'v : 2 * d' ∉ v.asIdeal := fun h =>
    (v.isPrime.mem_or_mem h).elim h2v hd'v
  have h2d'_ne0 : Ideal.Quotient.mk v.asIdeal (2 * d') ≠ 0 := by
    intro h0; exact h2d'v (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hne : v.asIdeal ≠ ⊥ := v.ne_bot
    obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hmem : ιO c ∈ I := Ideal.mem_map_of_mem ιO hc_mem
    rw [hbot, Ideal.mem_bot] at hmem
    exact hc0 (ringOfIntegersMap_injective (by simpa using hmem))
  have hτ2 : τ ^ 2 = j (Ideal.Quotient.mk v.asIdeal d') := by
    change Ideal.Quotient.mk I (t' ^ 2) = Ideal.Quotient.mk I (ιO d')
    rw [ht'2]
  have hspan_q : ∀ y : 𝓞 F ⧸ I, ∃ u w : 𝓞 K ⧸ v.asIdeal, y = j u + j w * τ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, w, hxw⟩ := hspan x
    let c := Ideal.Quotient.mk v.asIdeal (2 * d')
    refine ⟨Ideal.Quotient.mk v.asIdeal u / c, Ideal.Quotient.mk v.asIdeal w / c, ?_⟩
    have hmk : j c * Ideal.Quotient.mk I x =
        j (Ideal.Quotient.mk v.asIdeal u) + j (Ideal.Quotient.mk v.asIdeal w) * τ := by
      change Ideal.Quotient.mk I (ιO (2 * d')) * Ideal.Quotient.mk I x =
        Ideal.Quotient.mk I (ιO u) + Ideal.Quotient.mk I (ιO w) * Ideal.Quotient.mk I t'
      rw [← map_mul, ← map_mul, ← map_add, hxw]
    have hc_inv : j c⁻¹ * j c = 1 := by rw [← map_mul, inv_mul_cancel₀ h2d'_ne0, map_one]
    calc Ideal.Quotient.mk I x
        = 1 * Ideal.Quotient.mk I x := (one_mul _).symm
      _ = (j c⁻¹ * j c) * Ideal.Quotient.mk I x := by rw [hc_inv]
      _ = j c⁻¹ * (j c * Ideal.Quotient.mk I x) := by ring
      _ = j c⁻¹ * (j (Ideal.Quotient.mk v.asIdeal u) +
            j (Ideal.Quotient.mk v.asIdeal w) * τ) := by rw [hmk]
      _ = j (Ideal.Quotient.mk v.asIdeal u / c) +
            j (Ideal.Quotient.mk v.asIdeal w / c) * τ := by
          simp only [div_eq_mul_inv, map_mul]; ring
  have hmem_I : ∀ x : 𝓞 F, x ∈ I →
      ∃ u w : 𝓞 K, u ∈ v.asIdeal ∧ w ∈ v.asIdeal ∧
        ιO (2 * d') * x = ιO u + ιO w * t' := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      ∃ u w : 𝓞 K, u ∈ v.asIdeal ∧ w ∈ v.asIdeal ∧
        ιO (2 * d') * x = ιO u + ιO w * t') ?_ ?_ ?_ ?_ hx
    · rintro y ⟨a, ha, rfl⟩
      refine ⟨2 * d' * a, 0, Ideal.mul_mem_left _ _ ha, Ideal.zero_mem _, ?_⟩
      simp [map_mul]
    · exact ⟨0, 0, Ideal.zero_mem _, Ideal.zero_mem _, by simp⟩
    · rintro x₁ x₂ _ _ ⟨u₁, w₁, hu₁, hw₁, h₁⟩ ⟨u₂, w₂, hu₂, hw₂, h₂⟩
      refine ⟨u₁ + u₂, w₁ + w₂, Ideal.add_mem _ hu₁ hu₂, Ideal.add_mem _ hw₁ hw₂, ?_⟩
      rw [mul_add, h₁, h₂, map_add, map_add]; ring
    · rintro r x₁ _ ⟨u₁, w₁, hu₁, hw₁, h₁⟩
      obtain ⟨ur, wr, hr⟩ := hspan r
      have hmul : ιO (2 * d') * (ιO (2 * d') * (r * x₁)) =
          ιO (ur * u₁ + d' * (wr * w₁)) + ιO (ur * w₁ + wr * u₁) * t' := by
        calc ιO (2 * d') * (ιO (2 * d') * (r * x₁))
            = (ιO (2 * d') * r) * (ιO (2 * d') * x₁) := by ring
          _ = (ιO ur + ιO wr * t') * (ιO u₁ + ιO w₁ * t') := by rw [hr, h₁]
          _ = ιO ur * ιO u₁ + ιO wr * ιO w₁ * t' ^ 2 +
              (ιO ur * ιO w₁ + ιO wr * ιO u₁) * t' := by ring
          _ = ιO (ur * u₁ + d' * (wr * w₁)) + ιO (ur * w₁ + wr * u₁) * t' := by
              rw [ht'2]; simp only [map_add, map_mul]; ring
      obtain ⟨u2, w2, h2⟩ := hspan (r * x₁)
      have heq : ιO (2 * d' * u2 - (ur * u₁ + d' * (wr * w₁))) +
          ιO (2 * d' * w2 - (ur * w₁ + wr * u₁)) * t' = 0 := by
        have hstep : ιO (2 * d') * (ιO u2 + ιO w2 * t') =
            ιO (ur * u₁ + d' * (wr * w₁)) + ιO (ur * w₁ + wr * u₁) * t' := by
          rw [← h2]; exact hmul
        simp only [map_sub, map_mul, map_add] at hstep ⊢
        linear_combination hstep
      obtain ⟨hu_eq, hw_eq⟩ := huniq _ _ heq
      have hu2_mem : u2 ∈ v.asIdeal := by
        have hmul_mem : 2 * d' * u2 ∈ v.asIdeal := by
          rw [sub_eq_zero.mp hu_eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu₁)
            (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hw₁))
        exact (v.isPrime.mem_or_mem hmul_mem).resolve_left h2d'v
      have hw2_mem : w2 ∈ v.asIdeal := by
        have hmul_mem : 2 * d' * w2 ∈ v.asIdeal := by
          rw [sub_eq_zero.mp hw_eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw₁)
            (Ideal.mul_mem_left _ _ hu₁)
        exact (v.isPrime.mem_or_mem hmul_mem).resolve_left h2d'v
      exact ⟨u2, w2, hu2_mem, hw2_mem, h2⟩
  have hind : ∀ u w : 𝓞 K ⧸ v.asIdeal, j u + j w * τ = 0 → u = 0 ∧ w = 0 := by
    intro u w huw
    obtain ⟨u0, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hmem : ιO u0 + ιO w0 * t' ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [j, τ, map_add, map_mul, Ideal.quotientMap_mk] using huw
    obtain ⟨u1, w1, hu1, hw1, h1⟩ := hmem_I _ hmem
    have hzero : ιO (2 * d' * u0 - u1) + ιO (2 * d' * w0 - w1) * t' = 0 := by
      simp only [map_sub, map_mul] at h1 ⊢
      linear_combination h1
    obtain ⟨hu_eq, hw_eq⟩ := huniq _ _ hzero
    have hu0 : u0 ∈ v.asIdeal := by
      have : 2 * d' * u0 ∈ v.asIdeal := by rw [sub_eq_zero.mp hu_eq]; exact hu1
      exact (v.isPrime.mem_or_mem this).resolve_left h2d'v
    have hw0 : w0 ∈ v.asIdeal := by
      have : 2 * d' * w0 ∈ v.asIdeal := by rw [sub_eq_zero.mp hw_eq]; exact hw1
      exact (v.isPrime.mem_or_mem this).resolve_left h2d'v
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr hu0, Ideal.Quotient.eq_zero_iff_mem.mpr hw0⟩
  exact ⟨hI_ne_bot, hτ2, hspan_q, hind⟩

lemma local_fiber_eq_of_good
    (a b d : K) (t : F) (hdeg : Module.finrank K F = 2)
    (hd : ¬ IsSquare d) (ht2 : t ^ 2 = algebraMap K F d)
    (na ma nb mb nd md nΔA mΔA nΔD mΔD : 𝓞 K)
    (hmd : md ≠ 0)
    (ha_eq : a = algebraMap (𝓞 K) K na / algebraMap (𝓞 K) K ma)
    (hb_eq : b = algebraMap (𝓞 K) K nb / algebraMap (𝓞 K) K mb)
    (hd_eq : d = algebraMap (𝓞 K) K nd / algebraMap (𝓞 K) K md)
    (A : Affine K) (hA : A = ⟨0, 0, 0, a, b⟩) [A.IsElliptic]
    (D : Affine K) (hD : D = ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩) [D.IsElliptic]
    (hΔA : A.Δ = algebraMap (𝓞 K) K nΔA / algebraMap (𝓞 K) K mΔA)
    (hΔD : D.Δ = algebraMap (𝓞 K) K nΔD / algebraMap (𝓞 K) K mΔD)
    (t' : 𝓞 F)
    (ht'2 : t' ^ 2 = ringOfIntegersMap (K := K) (F := F) (nd * md))
    (huniq : ∀ u w : 𝓞 K,
      ringOfIntegersMap (K := K) (F := F) u + ringOfIntegersMap (K := K) (F := F) w * t' = 0 →
        u = 0 ∧ w = 0)
    (hspan : ∀ x : 𝓞 F, ∃ u w : 𝓞 K,
      ringOfIntegersMap (K := K) (F := F) (2 * (nd * md)) * x =
        ringOfIntegersMap (K := K) (F := F) u + ringOfIntegersMap (K := K) (F := F) w * t')
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (v : HeightOneSpectrum (𝓞 K)) (hvℓ : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (hma : ma ∉ v.asIdeal) (hmb : mb ∉ v.asIdeal)
    (hnd : nd ∉ v.asIdeal) (hmdv : md ∉ v.asIdeal)
    (hnΔA : nΔA ∉ v.asIdeal) (hmΔA : mΔA ∉ v.asIdeal)
    (hnΔD : nΔD ∉ v.asIdeal) (hmΔD : mΔD ∉ v.asIdeal) :
    (∏ w ∈ (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v),
      ((A⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F)) =
    (A.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) *
      (D.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) := by
  let ιO := ringOfIntegersMap (K := K) (F := F)
  let d' : 𝓞 K := nd * md
  let I := Ideal.map ιO v.asIdeal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let kv := 𝓞 K ⧸ v.asIdeal
  let π : 𝓞 K →+* kv := Ideal.Quotient.mk v.asIdeal
  have hchar : ringChar kv = ℓ := char_residue_eq_of_mem v hℓ hvℓ
  have hodd : ringChar kv ≠ 2 := by rw [hchar]; exact hℓ2
  have h2v : (2 : 𝓞 K) ∉ v.asIdeal := by
    intro h2mem
    exact hℓ2 (prime_eq_of_mem_asIdeal v hℓ Nat.prime_two hvℓ h2mem)
  have h2kv : (2 : kv) ≠ 0 := by
    intro h0
    apply h2v
    have h0' : Ideal.Quotient.mk v.asIdeal (2 : 𝓞 K) = 0 := by
      simpa only [map_ofNat] using h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0'
  have hd'v : d' ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim hnd hmdv
  have hmd_ne0 : π md ≠ 0 := fun h => hmdv (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hnd_ne0 : π nd ≠ 0 := fun h => hnd (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd'_ne0 : π d' ≠ 0 := fun h => hd'v (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hfin_kv : Finite kv := by
    obtain ⟨r, e, he, -, hr, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hcard : Nat.card kv ≠ 0 := by
      have : Nat.card kv = v.asIdeal.absNorm := by
        rw [← local_card_eq_norm v]
        exact Nat.card_congr (residueEquiv v).toEquiv
      rw [this, hnorm]
      exact pow_ne_zero e hr.ne_zero
    exact Nat.finite_of_card_ne_zero hcard
  letI : Fintype kv := Fintype.ofFinite kv
  have hq_gt1 : 1 < Nat.card kv := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let a_bar : kv := π na / π ma
  let b_bar : kv := π nb / π mb
  let d_bar : kv := π nd / π md
  have hd_bar_ne0 : d_bar ≠ 0 := div_ne_zero hnd_ne0 hmd_ne0
  let Ak : Affine kv := ⟨0, 0, 0, a_bar, b_bar⟩
  let Dk : Affine kv := ⟨0, 0, 0, d_bar ^ 2 * a_bar, d_bar ^ 3 * b_bar⟩
  -- Good reduction for A at v
  obtain ⟨hAk_ell, hPA⟩ := localPoly_short_good v a b na ma nb mb nΔA mΔA ha_eq hb_eq
    A hA hΔA hma hmb hnΔA hmΔA
  have : Ak.IsElliptic := hAk_ell
  -- Good reduction for D at v
  have hmaD : md ^ 2 * ma ∉ v.asIdeal := fun h =>
    (v.isPrime.mem_or_mem h).elim (fun h2 => hmdv (v.isPrime.mem_of_pow_mem 2 h2)) hma
  have hmbD : md ^ 3 * mb ∉ v.asIdeal := fun h =>
    (v.isPrime.mem_or_mem h).elim (fun h3 => hmdv (v.isPrime.mem_of_pow_mem 3 h3)) hmb
  have hDa_eq : d ^ 2 * a = algebraMap (𝓞 K) K (nd ^ 2 * na) / algebraMap (𝓞 K) K (md ^ 2 * ma) := by
    rw [hd_eq, ha_eq]; simp only [map_mul, map_pow]; ring
  have hDb_eq : d ^ 3 * b = algebraMap (𝓞 K) K (nd ^ 3 * nb) / algebraMap (𝓞 K) K (md ^ 3 * mb) := by
    rw [hd_eq, hb_eq]; simp only [map_mul, map_pow]; ring
  obtain ⟨hDk'_ell, hPD'⟩ := localPoly_short_good v (d ^ 2 * a) (d ^ 3 * b)
    (nd ^ 2 * na) (md ^ 2 * ma) (nd ^ 3 * nb) (md ^ 3 * mb) nΔD mΔD hDa_eq hDb_eq
    D hD hΔD hmaD hmbD hnΔD hmΔD
  have hDk_eq : (⟨0, 0, 0, π (nd ^ 2 * na) / π (md ^ 2 * ma),
      π (nd ^ 3 * nb) / π (md ^ 3 * mb)⟩ : Affine kv) = Dk := by
    ext <;> simp only [Dk, d_bar, a_bar, b_bar, map_mul, map_pow] <;> ring
  rw [hDk_eq] at hDk'_ell hPD'
  have : Dk.IsElliptic := hDk'_ell
  -- Good reduction helper for A⁄F at any place w above v
  have hAF_good (w : HeightOneSpectrum (𝓞 F)) (hwv : placeDown (K := K) w = v) :
      letI : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      let πw := Ideal.Quotient.mk w.asIdeal
      let Aw : Affine (𝓞 F ⧸ w.asIdeal) := ⟨0, 0, 0, πw (ιO na) / πw (ιO ma), πw (ιO nb) / πw (ιO mb)⟩
      Aw.IsElliptic ∧
      ((A⁄F).baseChange (w.adicCompletion F)).localPolynomial (w.adicCompletionIntegers F) =
        1 - C ((Nat.card (𝓞 F ⧸ w.asIdeal) : ℤ) + 1 - (Nat.card Aw.Point : ℤ)) * X +
          C (Nat.card (𝓞 F ⧸ w.asIdeal) : ℤ) * X ^ 2 := by
    have hnot (c : 𝓞 K) (hc : c ∉ v.asIdeal) : ιO c ∉ w.asIdeal := by
      intro hmem
      have : c ∈ (placeDown (K := K) w).asIdeal := hmem
      rw [hwv] at this; exact hc this
    have hAF_eq : (A⁄F) =
        ⟨0, 0, 0, algebraMap K F a, algebraMap K F b⟩ := by
      change A.map (algebraMap K F) = _
      rw [hA]; ext <;> simp [WeierstrassCurve.map]
    have hAF_a : algebraMap K F a = algebraMap (𝓞 F) F (ιO na) / algebraMap (𝓞 F) F (ιO ma) := by
      rw [ha_eq, map_div₀]; rfl
    have hAF_b : algebraMap K F b = algebraMap (𝓞 F) F (ιO nb) / algebraMap (𝓞 F) F (ιO mb) := by
      rw [hb_eq, map_div₀]; rfl
    have hAF_Δ : (A⁄F).Δ =
        algebraMap (𝓞 F) F (ιO nΔA) / algebraMap (𝓞 F) F (ιO mΔA) := by
      change (A.map (algebraMap K F)).Δ = _
      rw [WeierstrassCurve.map_Δ, hΔA, map_div₀]; rfl
    have : (A⁄F).IsElliptic := by
      refine ⟨?_⟩
      change IsUnit (A.map (algebraMap K F)).Δ
      rw [WeierstrassCurve.map_Δ]
      exact A.isUnit_Δ.map (algebraMap K F)
    exact localPoly_short_good w (algebraMap K F a) (algebraMap K F b)
      (ιO na) (ιO ma) (ιO nb) (ιO mb) (ιO nΔA) (ιO mΔA) hAF_a hAF_b
      (A⁄F) hAF_eq hAF_Δ
      (hnot ma hma) (hnot mb hmb) (hnot nΔA hnΔA) (hnot mΔA hmΔA)
  -- Quotient structure of 𝓞 F ⧸ I
  obtain ⟨hI_ne_bot, hτ2, hspan_q, hind_q⟩ :=
    quad_quotient_basis d' t' ht'2 huniq hspan v h2v hd'v
  let j : kv →+* (𝓞 F ⧸ I) := Ideal.quotientMap I ιO Ideal.le_comap_map
  let τ : 𝓞 F ⧸ I := Ideal.Quotient.mk I t'
  have hI_comap : I.comap ιO = v.asIdeal := by
    ext c
    refine ⟨fun hc => ?_, fun hc => Ideal.mem_map_of_mem ιO hc⟩
    have h0 : j (π c) + j 0 * τ = 0 := by
      simp only [map_zero, zero_mul, add_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hind_q (π c) 0 h0).1
  have hcard_kv_eq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Nat.card kv := Nat.card_congr (residueEquiv v).symm.toEquiv
  -- Split vs Inert dichotomy on π d' in kv
  by_cases hsq : IsSquare (π d')
  · -- SPLIT CASE
    obtain ⟨r, hr⟩ := hsq
    have hr2 : r ^ 2 = π d' := by rw [sq, ← hr]
    have hr_ne0 : r ≠ 0 := by
      intro h0; apply hd'_ne0; rw [← hr2, h0]; ring
    have hsq_dbar : IsSquare d_bar := by
      refine ⟨r / π md, ?_⟩
      dsimp only [d_bar]
      rw [div_mul_div_comm, ← sq, hr2, map_mul, mul_div_mul_right _ _ hmd_ne0]
    have hchi : quadraticChar kv d_bar = 1 :=
      (quadraticChar_one_iff_isSquare hd_bar_ne0).mpr hsq_dbar
    let uq : (𝓞 F ⧸ I) → kv := fun y => (hspan_q y).choose
    let wq : (𝓞 F ⧸ I) → kv := fun y => (hspan_q y).choose_spec.choose
    have hdecomp_q (y : 𝓞 F ⧸ I) : y = j (uq y) + j (wq y) * τ :=
      (hspan_q y).choose_spec.choose_spec
    have huq_wq (u w : kv) : uq (j u + j w * τ) = u ∧ wq (j u + j w * τ) = w := by
      have h0 : j (uq (j u + j w * τ) - u) + j (wq (j u + j w * τ) - w) * τ = 0 := by
        simp only [map_sub]
        linear_combination (hdecomp_q (j u + j w * τ)).symm
      obtain ⟨hu0, hw0⟩ := hind_q _ _ h0
      exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hw0⟩
    let mk_ψ (ε : kv) (hε : ε ^ 2 = π d') : (𝓞 F ⧸ I) →+* kv :=
      { toFun := fun y => uq y + wq y * ε
        map_one' := by
          have h := huq_wq 1 0
          simp only [map_one, map_zero, zero_mul, add_zero] at h
          rw [h.1, h.2]; ring
        map_zero' := by
          have h := huq_wq 0 0
          simp only [map_zero, zero_mul, add_zero] at h
          rw [h.1, h.2]; ring
        map_add' := fun x y => by
          have hxy : x + y = j (uq x + uq y) + j (wq x + wq y) * τ := by
            conv_lhs => rw [hdecomp_q x, hdecomp_q y]
            simp only [map_add]; ring
          have h := huq_wq (uq x + uq y) (wq x + wq y)
          rw [← hxy] at h
          rw [h.1, h.2]; ring
        map_mul' := fun x y => by
          have hxy : x * y = j (uq x * uq y + wq x * wq y * π d') +
              j (uq x * wq y + wq x * uq y) * τ := by
            conv_lhs => rw [hdecomp_q x, hdecomp_q y]
            calc (j (uq x) + j (wq x) * τ) * (j (uq y) + j (wq y) * τ)
                = j (uq x) * j (uq y) + j (wq x) * j (wq y) * τ ^ 2 +
                  (j (uq x) * j (wq y) + j (wq x) * j (uq y)) * τ := by ring
              _ = j (uq x * uq y + wq x * wq y * π d') +
                  j (uq x * wq y + wq x * uq y) * τ := by
                  rw [hτ2]; simp only [map_add, map_mul]; rfl
          have h := huq_wq (uq x * uq y + wq x * wq y * π d') (uq x * wq y + wq x * uq y)
          rw [← hxy] at h
          rw [h.1, h.2, ← hε]; ring }
    let ψ₁ := mk_ψ r hr2
    let ψ₂ := mk_ψ (-r) (by rw [neg_sq]; exact hr2)
    let φ₁ : 𝓞 F →+* kv := ψ₁.comp (Ideal.Quotient.mk I)
    let φ₂ : 𝓞 F →+* kv := ψ₂.comp (Ideal.Quotient.mk I)
    have hψ_j (ε : kv) (hε : ε ^ 2 = π d') (c : kv) : mk_ψ ε hε (j c) = c := by
      have h := huq_wq c 0
      simp only [map_zero, zero_mul, add_zero] at h
      change uq (j c) + wq (j c) * ε = c
      rw [h.1, h.2]; ring
    have hψ_τ (ε : kv) (hε : ε ^ 2 = π d') : mk_ψ ε hε τ = ε := by
      have h := huq_wq 0 1
      simp only [map_zero, map_one, zero_add, one_mul] at h
      change uq τ + wq τ * ε = ε
      rw [h.1, h.2]; ring
    have hφ₁_ιO (c : 𝓞 K) : φ₁ (ιO c) = π c := hψ_j r hr2 (π c)
    have hφ₂_ιO (c : 𝓞 K) : φ₂ (ιO c) = π c := hψ_j (-r) (by rw [neg_sq]; exact hr2) (π c)
    have hφ₁_surj : Function.Surjective φ₁ := fun y => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨ιO c, hφ₁_ιO c⟩
    have hφ₂_surj : Function.Surjective φ₂ := fun y => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨ιO c, hφ₂_ιO c⟩
    have hI_le_ker₁ : I ≤ RingHom.ker φ₁ := by
      intro x hx
      rw [RingHom.mem_ker]
      change ψ₁ (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have hI_le_ker₂ : I ≤ RingHom.ker φ₂ := by
      intro x hx
      rw [RingHom.mem_ker]
      change ψ₂ (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have hker₁_max : (RingHom.ker φ₁).IsMaximal := RingHom.ker_isMaximal_of_surjective φ₁ hφ₁_surj
    have hker₂_max : (RingHom.ker φ₂).IsMaximal := RingHom.ker_isMaximal_of_surjective φ₂ hφ₂_surj
    let w₁ : HeightOneSpectrum (𝓞 F) :=
      ⟨RingHom.ker φ₁, hker₁_max.isPrime, fun h => hI_ne_bot (le_bot_iff.mp (h ▸ hI_le_ker₁))⟩
    let w₂ : HeightOneSpectrum (𝓞 F) :=
      ⟨RingHom.ker φ₂, hker₂_max.isPrime, fun h => hI_ne_bot (le_bot_iff.mp (h ▸ hI_le_ker₂))⟩
    have hw₁_down : placeDown (K := K) w₁ = v := by
      apply HeightOneSpectrum.ext
      ext c
      change ιO c ∈ RingHom.ker φ₁ ↔ c ∈ v.asIdeal
      rw [RingHom.mem_ker, hφ₁_ιO, Ideal.Quotient.eq_zero_iff_mem]
    have hw₂_down : placeDown (K := K) w₂ = v := by
      apply HeightOneSpectrum.ext
      ext c
      change ιO c ∈ RingHom.ker φ₂ ↔ c ∈ v.asIdeal
      rw [RingHom.mem_ker, hφ₂_ιO, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨r0, hr0⟩ := Ideal.Quotient.mk_surjective r
    have hw₁_ne_w₂ : w₁ ≠ w₂ := by
      intro heq
      have hmem1 : t' - ιO r0 ∈ w₁.asIdeal := by
        change φ₁ (t' - ιO r0) = 0
        rw [map_sub, hφ₁_ιO, hr0]
        change ψ₁ τ - r = 0
        rw [hψ_τ r hr2, sub_self]
      rw [heq] at hmem1
      have hmem2 : φ₂ (t' - ιO r0) = 0 := hmem1
      rw [map_sub, hφ₂_ιO, hr0] at hmem2
      change ψ₂ τ - r = 0 at hmem2
      rw [hψ_τ (-r) (by rw [neg_sq]; exact hr2)] at hmem2
      have h2r : (2 : kv) * r = 0 := by linear_combination -hmem2
      exact (mul_eq_zero.mp h2r).elim h2kv hr_ne0
    have hw₁_mem : w₁ ∈ (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v) := by
      rw [Finset.mem_filter, mem_placesAbovePrime, ← placeDown_mem_prime (K := K) w₁ ℓ, hw₁_down]
      exact ⟨hvℓ, rfl⟩
    have hw₂_mem : w₂ ∈ (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v) := by
      rw [Finset.mem_filter, mem_placesAbovePrime, ← placeDown_mem_prime (K := K) w₂ ℓ, hw₂_down]
      exact ⟨hvℓ, rfl⟩
    have hfib_eq : (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v) =
        {w₁, w₂} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hwv⟩
        have hIw : I ≤ w.asIdeal := by
          rw [Ideal.map_le_iff_le_comap]
          exact le_of_eq (congrArg HeightOneSpectrum.asIdeal hwv).symm
        have hprod_mem : (t' - ιO r0) * (t' + ιO r0) ∈ w.asIdeal := by
          have hsq' : (t' - ιO r0) * (t' + ιO r0) = ιO (d' - r0 ^ 2) := by
            rw [show (t' - ιO r0) * (t' + ιO r0) = t' ^ 2 - (ιO r0) ^ 2 by ring, ht'2,
              map_sub, map_pow]
          rw [hsq']
          apply hIw
          apply Ideal.mem_map_of_mem
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          rw [map_sub, map_pow, hr0, hr2, sub_self]
        rcases w.isPrime.mem_or_mem hprod_mem with h1 | h2
        · left
          apply HeightOneSpectrum.ext
          refine (hker₁_max.eq_of_le w.isPrime.ne_top ?_).symm
          intro x hx
          have hφx : uq (Ideal.Quotient.mk I x) + wq (Ideal.Quotient.mk I x) * r = 0 := hx
          obtain ⟨w0, hw0⟩ := Ideal.Quotient.mk_surjective (wq (Ideal.Quotient.mk I x))
          have hsub : x - ιO w0 * (t' - ιO r0) ∈ I := by
            apply Ideal.Quotient.eq_zero_iff_mem.mp
            rw [map_sub, map_mul, map_sub]
            have hx_eq := hdecomp_q (Ideal.Quotient.mk I x)
            have hu_eq : uq (Ideal.Quotient.mk I x) = -(wq (Ideal.Quotient.mk I x) * r) :=
              eq_neg_of_add_eq_zero_left hφx
            rw [hx_eq, hu_eq, ← hw0, ← hr0]
            change j (-(π w0 * π r0)) + j (π w0) * τ - j (π w0) * (τ - j (π r0)) = 0
            simp only [map_neg, map_mul]
            ring
          have hmem_diff : x - ιO w0 * (t' - ιO r0) ∈ w.asIdeal := hIw hsub
          have hmem_term : ιO w0 * (t' - ιO r0) ∈ w.asIdeal := Ideal.mul_mem_left _ _ h1
          simpa using Ideal.add_mem _ hmem_diff hmem_term
        · right
          apply HeightOneSpectrum.ext
          refine (hker₂_max.eq_of_le w.isPrime.ne_top ?_).symm
          intro x hx
          have hφx : uq (Ideal.Quotient.mk I x) + wq (Ideal.Quotient.mk I x) * (-r) = 0 := hx
          obtain ⟨w0, hw0⟩ := Ideal.Quotient.mk_surjective (wq (Ideal.Quotient.mk I x))
          have hsub : x - ιO w0 * (t' + ιO r0) ∈ I := by
            apply Ideal.Quotient.eq_zero_iff_mem.mp
            rw [map_sub, map_mul, map_add]
            have hx_eq := hdecomp_q (Ideal.Quotient.mk I x)
            have hu_eq : uq (Ideal.Quotient.mk I x) = wq (Ideal.Quotient.mk I x) * r := by
              linear_combination hφx
            rw [hx_eq, hu_eq, ← hw0, ← hr0]
            change j (π w0 * π r0) + j (π w0) * τ - j (π w0) * (τ + j (π r0)) = 0
            simp only [map_mul]
            ring
          have hmem_diff : x - ιO w0 * (t' + ιO r0) ∈ w.asIdeal := hIw hsub
          have hmem_term : ιO w0 * (t' + ιO r0) ∈ w.asIdeal := Ideal.mul_mem_left _ _ h2
          simpa using Ideal.add_mem _ hmem_diff hmem_term
      · rintro (rfl | rfl)
        · exact Finset.mem_filter.mp hw₁_mem
        · exact Finset.mem_filter.mp hw₂_mem
    -- Compare localEulerFactor at w₁ and w₂ with A at v
    have hloc_split (w : HeightOneSpectrum (𝓞 F)) (hwv : placeDown (K := K) w = v)
        (ew : (𝓞 F ⧸ w.asIdeal) ≃+* kv)
        (hew : ∀ c : 𝓞 K, ew (Ideal.Quotient.mk w.asIdeal (ιO c)) = π c) :
        ((A⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F) =
          (A.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) := by
      letI : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      obtain ⟨hAw_ell, hPw⟩ := hAF_good w hwv
      let πw := Ideal.Quotient.mk w.asIdeal
      let Aw : Affine (𝓞 F ⧸ w.asIdeal) :=
        ⟨0, 0, 0, πw (ιO na) / πw (ιO ma), πw (ιO nb) / πw (ιO mb)⟩
      haveI : Aw.IsElliptic := hAw_ell
      have hAw_map : Aw.map ew.toRingHom = Ak := by
        ext <;> simp only [WeierstrassCurve.map, Aw, Ak, a_bar, b_bar, map_zero, map_div₀,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, πw, hew]
      have hcard_w : Nat.card (𝓞 F ⧸ w.asIdeal) = Nat.card kv := Nat.card_congr ew.toEquiv
      have hcard_pt : Nat.card Aw.Point = Nat.card Ak.Point := by
        have h := card_point_ringEquiv ew Aw
        rw [hAw_map] at h
        exact h.symm
      have hcard_res_w : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) =
          Nat.card kv := (Nat.card_congr (residueEquiv w).symm.toEquiv).trans hcard_w
      have hpoly_eq :
          ((A⁄F).baseChange (w.adicCompletion F)).localPolynomial (w.adicCompletionIntegers F) =
            (A.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) := by
        rw [hPw, hPA, hcard_w, hcard_pt]
      unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
      rw [hcard_res_w, hcard_kv_eq, hpoly_eq]
    have hloc1 := hloc_split w₁ hw₁_down
      (RingHom.quotientKerEquivOfSurjective hφ₁_surj) (fun c =>
        (RingHom.quotientKerEquivOfSurjective_apply_mk hφ₁_surj (ιO c)).trans (hφ₁_ιO c))
    have hloc2 := hloc_split w₂ hw₂_down
      (RingHom.quotientKerEquivOfSurjective hφ₂_surj) (fun c =>
        (RingHom.quotientKerEquivOfSurjective_apply_mk hφ₂_surj (ιO c)).trans (hφ₂_ιO c))
    have htrace_D : (Nat.card kv : ℤ) + 1 - (Nat.card Dk.Point : ℤ) =
        (Nat.card kv : ℤ) + 1 - (Nat.card Ak.Point : ℤ) := by
      have ht := short_twist_trace hodd a_bar b_bar d_bar hd_bar_ne0
      rw [hchi, one_mul] at ht
      exact ht
    have hlocD : (D.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) =
        (A.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) := by
      unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
      rw [hPD', hPA, htrace_D]
    rw [hfib_eq, Finset.prod_pair hw₁_ne_w₂, hloc1, hloc2, hlocD]
  · -- INERT CASE
    have hnot_sq_dbar : ¬ IsSquare d_bar := by
      rintro ⟨r, hr⟩
      apply hsq
      refine ⟨r * π md, ?_⟩
      have h1 : π d' = π nd * π md := map_mul π nd md
      rw [h1]
      have hr' : π nd = (r * r) * π md := by
        dsimp only [d_bar] at hr
        exact (div_eq_iff hmd_ne0).mp hr
      rw [hr']; ring
    have hchi : quadraticChar kv d_bar = -1 :=
      (quadraticChar_neg_one_iff_not_isSquare.mpr hnot_sq_dbar)
    -- Show 𝓞 F ⧸ I is a field, so I is maximal
    have hI_field : IsField (𝓞 F ⧸ I) := by
      refine
        { exists_pair_ne := ⟨0, 1, fun h01 => by
            have h0 : j 1 + j 0 * τ = 0 := by
              simpa [map_one, map_zero] using h01.symm
            exact one_ne_zero (hind_q 1 0 h0).1⟩
          mul_comm := mul_comm
          mul_inv_cancel := fun {y} hy => by
            obtain ⟨u, w, rfl⟩ := hspan_q y
            have hΔ_ne0 : u ^ 2 - π d' * w ^ 2 ≠ 0 := by
              intro h0
              by_cases hw : w = 0
              · subst hw
                have hu : u = 0 := by
                  have : u ^ 2 = 0 := by simpa using h0
                  exact sq_eq_zero_iff.mp this
                subst hu; exact hy (by simp)
              · apply hsq
                refine ⟨u / w, ?_⟩
                have h1 : u ^ 2 = π d' * w ^ 2 := sub_eq_zero.mp h0
                rw [div_mul_div_comm, ← sq, ← sq, h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
            let Δ := u ^ 2 - π d' * w ^ 2
            refine ⟨j (u / Δ) + j (-(w / Δ)) * τ, ?_⟩
            calc (j u + j w * τ) * (j (u / Δ) + j (-(w / Δ)) * τ)
                = j u * j (u / Δ) + j w * j (-(w / Δ)) * τ ^ 2 +
                  (j u * j (-(w / Δ)) + j w * j (u / Δ)) * τ := by ring
              _ = j (u * (u / Δ) + w * (-(w / Δ)) * π d') +
                  j (u * (-(w / Δ)) + w * (u / Δ)) * τ := by
                  rw [hτ2]; simp only [map_add, map_mul]; rfl
              _ = j 1 + j 0 * τ := by
                  congr 2
                  · rw [show u * (u / Δ) + w * (-(w / Δ)) * π d' = Δ / Δ by
                      dsimp only [Δ]; ring, div_self hΔ_ne0]
                  · ring
              _ = 1 := by simp }
    have hI_max : I.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hI_field
    let w0 : HeightOneSpectrum (𝓞 F) := ⟨I, hI_max.isPrime, hI_ne_bot⟩
    have hw0_down : placeDown (K := K) w0 = v := HeightOneSpectrum.ext hI_comap
    have hw0_mem : w0 ∈ (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v) := by
      rw [Finset.mem_filter, mem_placesAbovePrime, ← placeDown_mem_prime (K := K) w0 ℓ, hw0_down]
      exact ⟨hvℓ, rfl⟩
    have hfib_eq : (placesAbovePrime F ℓ hℓ).filter (fun w => placeDown (K := K) w = v) = {w0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hwv⟩
        have hIw : I ≤ w.asIdeal := by
          rw [Ideal.map_le_iff_le_comap]
          exact le_of_eq (congrArg HeightOneSpectrum.asIdeal hwv).symm
        exact HeightOneSpectrum.ext (hI_max.eq_of_le w.isPrime.ne_top hIw).symm
      · rintro rfl; exact Finset.mem_filter.mp hw0_mem
    -- Set up Algebra kv (𝓞 F ⧸ w0.asIdeal) and QuadBasis
    letI : Field (𝓞 F ⧸ w0.asIdeal) := Ideal.Quotient.field w0.asIdeal
    let kw := 𝓞 F ⧸ w0.asIdeal
    letI : Algebra kv kw := j.toAlgebra
    have halg (c : kv) : algebraMap kv kw c = j c := rfl
    let qb : QuadBasis kv kw :=
      { d := d_bar
        hd := hnot_sq_dbar
        α := τ * j (π md)⁻¹
        hα := by
          rw [mul_pow, hτ2, ← map_pow, ← map_mul, halg]
          congr 1
          dsimp only [d_bar]
          rw [show π d' = π nd * π md from map_mul π nd md]
          field_simp [hmd_ne0]
        span := fun z => by
          obtain ⟨u, w, rfl⟩ := hspan_q z
          refine ⟨u, w * π md, ?_⟩
          rw [halg, halg, map_mul]
          calc j u + j w * τ
              = j u + j w * (j (π md) * j (π md)⁻¹) * τ := by
                rw [← map_mul, mul_inv_cancel₀ hmd_ne0, map_one, mul_one]
            _ = j u + j w * j (π md) * (τ * j (π md)⁻¹) := by ring }
    have hcard_kw : Nat.card kw = (Nat.card kv) ^ 2 := by
      let eqP : kv × kv ≃ kw :=
        Equiv.ofBijective (fun p => j p.1 + j p.2 * τ)
          ⟨fun p₁ p₂ h => by
            have h0 : j (p₁.1 - p₂.1) + j (p₁.2 - p₂.2) * τ = 0 := by
              simp only [map_sub]; linear_combination h
            obtain ⟨h1, h2⟩ := hind_q _ _ h0
            exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2),
           fun y => by obtain ⟨u, w, rfl⟩ := hspan_q y; exact ⟨(u, w), rfl⟩⟩
      rw [← Nat.card_congr eqP, Nat.card_prod, sq]
    have hfin_kw : Finite kw := by
      apply Nat.finite_of_card_ne_zero
      rw [hcard_kw]
      exact pow_ne_zero 2 (Nat.zero_lt_of_lt hq_gt1).ne'
    letI : Fintype kw := Fintype.ofFinite kw
    -- Good reduction of A⁄F at w0
    obtain ⟨hAw_ell, hPw0⟩ := hAF_good w0 hw0_down
    let πw := Ideal.Quotient.mk w0.asIdeal
    let Aw : Affine kw := ⟨0, 0, 0, πw (ιO na) / πw (ιO ma), πw (ιO nb) / πw (ιO mb)⟩
    haveI : Aw.IsElliptic := hAw_ell
    have hAw_eq : Aw = (Ak⁄kw) := by
      change Aw = Ak.map (algebraMap kv kw)
      ext <;> simp only [WeierstrassCurve.map, Aw, Ak, a_bar, b_bar, halg, map_zero, map_div₀,
        j, π, πw] <;> rfl
    have hpt_quad : Nat.card Aw.Point = Nat.card Ak.Point * Nat.card Dk.Point := by
      rw [hAw_eq]
      exact card_point_quadExt_odd h2kv qb 0 a_bar b_bar Ak rfl Dk (by simp [Dk, qb])
    -- Trace arithmetic
    let qv : ℕ := Nat.card kv
    let a_tr : ℤ := (qv : ℤ) + 1 - (Nat.card Ak.Point : ℤ)
    have htrace_D : (qv : ℤ) + 1 - (Nat.card Dk.Point : ℤ) = -a_tr := by
      have ht := short_twist_trace hodd a_bar b_bar d_bar hd_bar_ne0
      rw [hchi] at ht
      dsimp only [a_tr, qv]
      linarith
    have htrace_w0 : (Nat.card kw : ℤ) + 1 - (Nat.card Aw.Point : ℤ) =
        a_tr ^ 2 - 2 * (qv : ℤ) := by
      rw [hcard_kw, hpt_quad]
      push_cast
      have hNA : (Nat.card Ak.Point : ℤ) = (qv : ℤ) + 1 - a_tr := by
        dsimp only [a_tr]; ring
      have hND : (Nat.card Dk.Point : ℤ) = (qv : ℤ) + 1 + a_tr := by
        linarith [htrace_D]
      rw [hNA, hND]
      ring
    -- Assemble Euler factor identity
    have hcard_res_w0 : Nat.card (IsLocalRing.ResidueField (w0.adicCompletionIntegers F)) = qv ^ 2 :=
      (Nat.card_congr (residueEquiv w0).symm.toEquiv).trans hcard_kw
    have hPA' : (A.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        1 - C a_tr * X + C (qv : ℤ) * X ^ 2 := hPA
    have hPD'' : (D.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        1 + C a_tr * X + C (qv : ℤ) * X ^ 2 := by
      rw [hPD', htrace_D, map_neg]; ring
    have hPw0' : ((A⁄F).baseChange (w0.adicCompletion F)).localPolynomial (w0.adicCompletionIntegers F) =
        1 - C (a_tr ^ 2 - 2 * (qv : ℤ)) * X + C ((qv : ℤ) ^ 2) * X ^ 2 := by
      rw [hPw0, htrace_w0, hcard_kw]
      push_cast; rfl
    rw [hfib_eq, Finset.prod_singleton]
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    rw [hcard_res_w0, hcard_kv_eq, hPw0', hPA', hPD'']
    exact ofPowerSeries_inert_mul qv hq_gt1 a_tr

/- ### Section 5: Main good-prime theorem for H1 -/

theorem good_prime_euler_eq
    (a b d : K) (t : F)
    (hdeg : Module.finrank K F = 2) (hd : ¬ IsSquare d)
    (_ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K F d)
    (hA_ell : (⟨0, 0, 0, a, b⟩ : Affine K).IsElliptic)
    (hD_ell : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : Affine K).IsElliptic) :
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    ∃ S : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∀ k : ℕ,
      (A⁄F).LFunction (ℓ ^ k) = (A.LFunction * D.LFunction) (ℓ ^ k) := by
  let A : Affine K := ⟨0, 0, 0, a, b⟩
  let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  haveI : A.IsElliptic := hA_ell
  haveI : D.IsElliptic := hD_ell
  obtain ⟨na, ma, hma0, ha_eq⟩ := exists_frac_ringOfIntegers a
  obtain ⟨nb, mb, hmb0, hb_eq⟩ := exists_frac_ringOfIntegers b
  obtain ⟨nd, md, hmd0, hd_eq⟩ := exists_frac_ringOfIntegers d
  obtain ⟨nΔA, mΔA, hmΔA0, hΔA_eq⟩ := exists_frac_ringOfIntegers A.Δ
  obtain ⟨nΔD, mΔD, hmΔD0, hΔD_eq⟩ := exists_frac_ringOfIntegers D.Δ
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  have hnd0 : nd ≠ 0 := by
    intro h0; apply hd0; rw [hd_eq, h0, map_zero, zero_div]
  have hnΔA0 : nΔA ≠ 0 := by
    intro h0; apply A.isUnit_Δ.ne_zero; rw [hΔA_eq, h0, map_zero, zero_div]
  have hnΔD0 : nΔD ≠ 0 := by
    intro h0; apply D.isUnit_Δ.ne_zero; rw [hΔD_eq, h0, map_zero, zero_div]
  obtain ⟨t', ht'2, huniq, hspan⟩ := quad_basis_and_conj d t hdeg hd ht2 nd md hmd0 hd_eq
  -- Collect finitely many excluded rational primes
  let badPrimesOf (c : 𝓞 K) (hc : c ≠ 0) : Finset ℕ :=
    ((((Ring.HasFiniteQuotients.finite_setOfPred_mem c hc).preimage
      (fun _ _ _ _ h => HeightOneSpectrum.ext h))).toFinset).image
        (fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal).minFac)
  have hnot_mem_of_not_bad (c : 𝓞 K) (hc : c ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime)
      (hnot : ℓ ∉ badPrimesOf c hc) (v : HeightOneSpectrum (𝓞 K))
      (hvℓ : (ℓ : 𝓞 K) ∈ v.asIdeal) : c ∉ v.asIdeal := by
    intro hcv
    apply hnot
    rw [Finset.mem_image]
    refine ⟨v, ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
      exact hcv
    · obtain ⟨r, e, he, hrmem, hr, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
      have hrℓ : r = ℓ := prime_eq_of_mem_asIdeal v hr hℓ hrmem hvℓ
      rw [hnorm, hrℓ]
      have hfac_prime : (ℓ ^ e).minFac.Prime :=
        Nat.minFac_prime (Nat.one_lt_pow he.ne' hℓ.one_lt).ne'
      exact (Nat.prime_dvd_prime_iff_eq hfac_prime hℓ).mp
        (hfac_prime.dvd_of_dvd_pow (Nat.minFac_dvd _))
  let S : Finset ℕ :=
    {2} ∪ badPrimesOf ma hma0 ∪ badPrimesOf mb hmb0 ∪ badPrimesOf nd hnd0 ∪
      badPrimesOf md hmd0 ∪ badPrimesOf nΔA hnΔA0 ∪ badPrimesOf mΔA hmΔA0 ∪
      badPrimesOf nΔD hnΔD0 ∪ badPrimesOf mΔD hmΔD0
  refine ⟨S, fun ℓ hℓ hℓS k => ?_⟩
  have hℓ2 : ℓ ≠ 2 := by
    intro h; subst h; apply hℓS; simp [S]
  have hnb (c : 𝓞 K) (hc : c ≠ 0) (hsub : badPrimesOf c hc ⊆ S)
      (v : HeightOneSpectrum (𝓞 K)) (hvℓ : (ℓ : 𝓞 K) ∈ v.asIdeal) : c ∉ v.asIdeal :=
    hnot_mem_of_not_bad c hc hℓ (fun h => hℓS (hsub h)) v hvℓ
  have hprod_eq :
      (∏ w ∈ placesAbovePrime F ℓ hℓ,
        ((A⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F)) =
      (∏ v ∈ placesAbovePrime K ℓ hℓ,
        (A.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) *
      (∏ v ∈ placesAbovePrime K ℓ hℓ,
        (D.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) := by
    rw [← Finset.prod_mul_distrib]
    rw [← Finset.prod_fiberwise_of_maps_to (g := placeDown (K := K))
      (t := placesAbovePrime K ℓ hℓ)
      (fun w hw => by
        rw [mem_placesAbovePrime, placeDown_mem_prime]
        exact (mem_placesAbovePrime hℓ w).mp hw)]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvℓ : (ℓ : 𝓞 K) ∈ v.asIdeal := (mem_placesAbovePrime hℓ v).mp hv
    exact local_fiber_eq_of_good a b d t hdeg hd ht2
      na ma nb mb nd md nΔA mΔA nΔD mΔD hmd0 ha_eq hb_eq hd_eq
      A rfl D rfl hΔA_eq hΔD_eq t' ht'2 huniq hspan hℓ hℓ2 v hvℓ
      (hnb ma hma0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb mb hmb0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb nd hnd0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb md hmd0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb nΔA hnΔA0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb mΔA hmΔA0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb nΔD hnΔD0 (by intro x hx; simp [S, hx]) v hvℓ)
      (hnb mΔD hmΔD0 (by intro x hx; simp [S, hx]) v hvℓ)
  rw [LFunction_prime_pow_eq_prod (A⁄F) hℓ k, hprod_eq]
  exact prime_power_congr_mul ℓ hℓ _ _ A.LFunction D.LFunction k
    (fun i _ => (LFunction_prime_pow_eq_prod A hℓ i).symm)
    (fun i _ => (LFunction_prime_pow_eq_prod D hℓ i).symm)

end QuadExtension
end OMA_NFQuadGood

private lemma oma_abscissa_le_three_halves {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    LSeries.abscissaOfAbsConv (E.LFunction : ArithmeticFunction ℂ) ≤ ((3 / 2 : ℝ) : EReal) := by
  have h : (⇑(E.LFunction : ArithmeticFunction ℂ)) = ((↑) ∘ E.LFunction) := by
    funext n
    rfl
  rw [h]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ =>
    HasseWeilR2H1.LSeriesSummable_of_gt_three_halves_from_bounds E
      (HasseWeilR2H1.localPowerSeries_coeff_bounds E) hσ

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  dsimp only
  intro hA hD
  exact ⟨oma_abscissa_le_three_halves _, oma_abscissa_le_three_halves _,
    oma_abscissa_le_three_halves _,
    OMA_NFQuadGood.good_prime_euler_eq a b d t hdeg hd ht ht2 hA hD⟩
