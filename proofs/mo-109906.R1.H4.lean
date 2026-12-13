import OMAReductions.R_mo_109906_R1

-- Step mo-109906.R1.H4: hypothesis H4 of reduction mo-109906.R1
-- Credit: @shirasemory

noncomputable section

open Finset Polynomial Real

namespace OMA.Proof_mo_109906_R1_H4

open OMA.S_mo_109906

private lemma coeff_L (n k : ℕ) :
    (L n).coeff k =
      if k ≤ n then (-1 : ℝ) ^ k * ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) else 0 := by
  unfold L
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k ≤ n
  · have hmem : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact if_neg hbk
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hbk : b ≠ k := by omega
    exact if_neg hbk

private lemma choose_absorb_real (n k : ℕ) (hk : k < n) :
    ((k + 2 : ℕ) : ℝ) * ((n + 1).choose (k + 2) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n + 1).choose (k + 1) : ℝ) := by
  have hnat : (k + 2) * (n + 1).choose (k + 2) = (n - k) * (n + 1).choose (k + 1) := by
    have h1 := Nat.choose_succ_right_eq (n + 1) (k + 1)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    linarith
  have hcast :
      (((k + 2) * (n + 1).choose (k + 2) : ℕ) : ℝ) =
        (((n - k) * (n + 1).choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (Nat.le_of_lt hk)] at hcast
  push_cast
  exact hcast

private lemma laguerre_ode_poly (n : ℕ) :
    X * (L n).derivative.derivative + (C (2 : ℝ) - X) * (L n).derivative + C (n : ℝ) * L n = 0 := by
  rw [sub_mul]
  ext k
  cases k with
  | zero =>
    simp only [coeff_add, coeff_sub, coeff_zero, coeff_X_mul_zero, coeff_C_mul, coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, zero_add, sub_zero]
    by_cases hn : 0 < n
    · have h0 : (L n).coeff 0 = ((n + 1).choose 1 : ℝ) := by
        rw [coeff_L, if_pos (Nat.zero_le n)]
        simp
      have h1 : (L n).coeff 1 = -((n + 1).choose 2 : ℝ) := by
        rw [coeff_L, if_pos (Nat.succ_le_of_lt hn)]
        simp
      have habs := choose_absorb_real n 0 hn
      simp only [zero_add, Nat.cast_zero, sub_zero] at habs
      norm_num at habs
      rw [h0, h1, Nat.choose_one_right]
      push_cast
      linarith
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [coeff_L, if_neg (by omega)]
      simp
  | succ m =>
    simp only [coeff_add, coeff_sub, coeff_zero, coeff_X_mul, coeff_C_mul, coeff_derivative]
    have hcomb :
        (L n).coeff (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1) * ((m : ℝ) + 1) +
            (2 * ((L n).coeff (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1)) -
              (L n).coeff (m + 1) * ((m : ℝ) + 1)) +
            (n : ℝ) * (L n).coeff (m + 1) =
          (L n).coeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) +
            ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (L n).coeff (m + 1) := by
      push_cast
      ring
    rw [hcomb]
    by_cases hlt : m + 1 < n
    · have hm2 : m + 2 ≤ n := hlt
      have hm1 : m + 1 ≤ n := Nat.le_of_lt hlt
      rw [coeff_L n (m + 2), if_pos hm2, coeff_L n (m + 1), if_pos hm1]
      have hfact : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfact_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have habs := choose_absorb_real n (m + 1) hlt
      have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      rw [hfact, hpow]
      have hsimp1 :
          -((-1 : ℝ) ^ (m + 1)) * ((n + 1).choose (m + 3) : ℝ) /
                (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) *
              ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) =
            -((-1 : ℝ) ^ (m + 1)) * (((m + 3 : ℕ) : ℝ) * ((n + 1).choose (m + 3) : ℝ)) /
              ((m + 1).factorial : ℝ) := by
        field_simp [hm2_ne, hfact_ne]
      rw [hsimp1, habs]
      ring
    · by_cases heq : m + 1 = n
      · rw [coeff_L n (m + 2), if_neg (by omega), heq]
        ring
      · rw [coeff_L n (m + 2), if_neg (by omega), coeff_L n (m + 1), if_neg (by omega)]
        ring

private lemma laguerre_ode_eval (n : ℕ) (x : ℝ) :
    x * (L n).derivative.derivative.eval x +
      (2 - x) * (L n).derivative.eval x + (n : ℝ) * (L n).eval x = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (laguerre_ode_poly n)
  simpa [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] using h

private def energy (n : ℕ) (x : ℝ) : ℝ :=
  ((L n).derivative.eval x) ^ 2
    - 2 * x⁻¹ * ((L n).eval x * (L n).derivative.eval x)
    + (((n : ℝ) + 1) * x⁻¹ - 3 * (x ^ 2)⁻¹) * ((L n).eval x) ^ 2

private lemma hasDerivAt_energy (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (energy n)
      (2 * (x - 3) / x * ((L n).derivative.eval x) ^ 2 +
        (((n : ℝ) - 1) / x ^ 2 + 6 / x ^ 3) * ((L n).eval x) ^ 2) x := by
  have hy : HasDerivAt (fun t => (L n).eval t) ((L n).derivative.eval x) x :=
    (L n).hasDerivAt x
  have hdy : HasDerivAt (fun t => (L n).derivative.eval t) ((L n).derivative.derivative.eval x) x :=
    (L n).derivative.hasDerivAt x
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hinv2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
    hsq.inv (pow_ne_zero 2 hx)
  have ht1 : HasDerivAt (fun t => ((L n).derivative.eval t) ^ 2)
      (2 * (L n).derivative.eval x * (L n).derivative.derivative.eval x) x := by
    have h := (hasDerivAt_pow 2 ((L n).derivative.eval x)).comp x hdy
    simpa [Function.comp_def, mul_assoc] using h
  have ht2 : HasDerivAt (fun t => 2 * t⁻¹ * ((L n).eval t * (L n).derivative.eval t))
      (2 * (-(x ^ 2)⁻¹) * ((L n).eval x * (L n).derivative.eval x) +
        2 * x⁻¹ * ((L n).derivative.eval x * (L n).derivative.eval x +
          (L n).eval x * (L n).derivative.derivative.eval x)) x :=
    (hinv.const_mul 2).mul (hy.mul hdy)
  have hcoef : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1) * t⁻¹ - 3 * (t ^ 2)⁻¹)
      (((n : ℝ) + 1) * (-(x ^ 2)⁻¹) - 3 * (-(2 * x) / (x ^ 2) ^ 2)) x :=
    (hinv.const_mul ((n : ℝ) + 1)).sub (hinv2.const_mul 3)
  have hy2 : HasDerivAt (fun t => ((L n).eval t) ^ 2)
      (2 * (L n).eval x * (L n).derivative.eval x) x := by
    have h := (hasDerivAt_pow 2 ((L n).eval x)).comp x hy
    simpa [Function.comp_def, mul_assoc] using h
  have ht3 : HasDerivAt (fun t => (((n : ℝ) + 1) * t⁻¹ - 3 * (t ^ 2)⁻¹) * ((L n).eval t) ^ 2)
      ((((n : ℝ) + 1) * (-(x ^ 2)⁻¹) - 3 * (-(2 * x) / (x ^ 2) ^ 2)) * ((L n).eval x) ^ 2 +
        (((n : ℝ) + 1) * x⁻¹ - 3 * (x ^ 2)⁻¹) * (2 * (L n).eval x * (L n).derivative.eval x)) x :=
    hcoef.mul hy2
  have htot := (ht1.sub ht2).add ht3
  apply htot.congr_deriv
  have hode := laguerre_ode_eval n x
  field_simp [hx]
  linear_combination (2 * x ^ 2 * (L n).derivative.eval x - 2 * x * (L n).eval x) * hode

private lemma energy_monotoneOn (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (energy n) (Set.Ici (3 : ℝ)) := by
  have hdiff : ∀ x ∈ Set.Ici (3 : ℝ),
      HasDerivAt (energy n)
        (2 * (x - 3) / x * ((L n).derivative.eval x) ^ 2 +
          (((n : ℝ) - 1) / x ^ 2 + 6 / x ^ 3) * ((L n).eval x) ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (3 : ℝ) ≤ x := hx
      linarith
    exact hasDerivAt_energy n hx0
  apply monotoneOn_of_deriv_nonneg (convex_Ici (3 : ℝ))
  · intro x hx
    exact (hdiff x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx3 : (3 : ℝ) ≤ x := interior_subset hx
    rw [(hdiff x hx3).deriv]
    have hxpos : (0 : ℝ) < x := by linarith
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hterm1 : 0 ≤ 2 * (x - 3) / x * ((L n).derivative.eval x) ^ 2 := by
      have h1 : 0 ≤ 2 * (x - 3) / x := div_nonneg (by linarith) hxpos.le
      exact mul_nonneg h1 (sq_nonneg _)
    have hterm2 : 0 ≤ (((n : ℝ) - 1) / x ^ 2 + 6 / x ^ 3) * ((L n).eval x) ^ 2 := by
      have h1 : 0 ≤ ((n : ℝ) - 1) / x ^ 2 := div_nonneg hn1 (sq_nonneg x)
      have h2 : 0 ≤ 6 / x ^ 3 := div_nonneg (by norm_num) (pow_nonneg hxpos.le 3)
      exact mul_nonneg (add_nonneg h1 h2) (sq_nonneg _)
    exact add_nonneg hterm1 hterm2

end OMA.Proof_mo_109906_R1_H4

theorem OMA.solution : OMA.R_mo_109906_R1.H4 := by
  intro n hn a c ha hac hLa hLc
  have hle : OMA.Proof_mo_109906_R1_H4.energy n a ≤ OMA.Proof_mo_109906_R1_H4.energy n c :=
    OMA.Proof_mo_109906_R1_H4.energy_monotoneOn n hn ha (le_trans ha hac) hac
  simp only [OMA.Proof_mo_109906_R1_H4.energy, hLa, hLc, zero_mul, mul_zero, sub_zero, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
  exact sq_le_sq.mp hle
