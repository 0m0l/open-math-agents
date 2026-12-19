import OMAReductions.R_mo_109906_R1

-- Step mo-109906.R1.H2: hypothesis H2 of reduction mo-109906.R1
-- Credit: @shirasemory

noncomputable section

open Finset Polynomial Real

namespace OMA.Proof_mo_109906_R1_H2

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

private lemma L_eval_eq_sum (n : ℕ) (x : ℝ) :
    (L n).eval x =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k) := by
  unfold L
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial]
  ring

private lemma L_eval_pos_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    0 < (L n).eval x := by
  rw [L_eval_eq_sum]
  have hterm_nonneg : ∀ k ∈ range (n + 1),
      0 ≤ (-1 : ℝ) ^ k * (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k) := by
    intro k _
    have hpow : (-1 : ℝ) ^ k * x ^ k = (-x) ^ k := by
      rw [← mul_pow]
      ring_nf
    have hre : (-1 : ℝ) ^ k * (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k) =
        (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ)) * (-x) ^ k := by
      rw [← hpow]
      ring
    rw [hre]
    have hnx : 0 ≤ -x := by linarith
    positivity
  have h0mem : 0 ∈ range (n + 1) := mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum hterm_nonneg h0mem
  have h0val :
      (-1 : ℝ) ^ 0 * (((n + 1).choose (0 + 1) : ℝ) / ((0 : ℕ).factorial : ℝ) * x ^ 0) =
        (n : ℝ) + 1 := by
    simp [Nat.choose_one_right]
  rw [h0val] at hle
  linarith

private lemma alt_sum_nonneg :
    ∀ (N : ℕ) (g : ℕ → ℝ),
      (∀ k < N, 0 ≤ g k) →
      (∀ k, k + 1 < N → g (k + 1) ≤ g k) →
      0 ≤ ∑ k ∈ range N, (-1 : ℝ) ^ k * g k := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro g hnn hdec
    match N with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one, pow_zero, one_mul]
      exact hnn 0 (by omega)
    | M + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h01 : 0 ≤ g 0 - g 1 := by linarith [hdec 0 (by omega)]
      have hrest : 0 ≤ ∑ k ∈ range M, (-1 : ℝ) ^ k * g (k + 2) :=
        ih M (by omega) (fun k => g (k + 2))
          (fun k hk => hnn (k + 2) (by omega))
          (fun k hk => hdec (k + 2) (by omega))
      have hre :
          ∑ x ∈ range M, (-1 : ℝ) ^ (x + 1 + 1) * g (x + 1 + 1) =
            ∑ k ∈ range M, (-1 : ℝ) ^ k * g (k + 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hp : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
          rw [pow_succ, pow_succ]
          ring
        rw [hp]
      rw [hre]
      simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul]
      linarith

private lemma L_eval_ge_half (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ ((n : ℝ) + 1)⁻¹) :
    ((n : ℝ) + 1) / 2 ≤ (L n).eval x := by
  rw [L_eval_eq_sum]
  let g : ℕ → ℝ := fun k => ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; positivity
  have hg_dec : ∀ k < n, g (k + 1) ≤ g k := by
    intro k hk
    dsimp only [g]
    have habs := choose_absorb_real n k hk
    have hfact : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep :
        ((n + 1).choose (k + 2) : ℝ) / ((k + 1).factorial : ℝ) * x ^ (k + 1) =
          (((n : ℝ) - (k : ℝ)) * x / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
            (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k) := by
      rw [hfact, pow_succ]
      have hc : ((n + 1).choose (k + 2) : ℝ) =
          ((n : ℝ) - (k : ℝ)) * ((n + 1).choose (k + 1) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        rw [eq_div_iff hk2]
        linarith
      rw [hc]
      field_simp [hfne, hk1, hk2]
    rw [hstep]
    have hratio : ((n : ℝ) - (k : ℝ)) * x / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hnk : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hprod : ((n : ℝ) - (k : ℝ)) * x ≤ 1 := by
        calc
          ((n : ℝ) - (k : ℝ)) * x ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ :=
            mul_le_mul hnk hx1 hx0 (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hden : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
        have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        nlinarith
      linarith
    have hgk_nn : 0 ≤ ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k := by positivity
    calc
      (((n : ℝ) - (k : ℝ)) * x / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
          (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k)
          ≤ 1 * (((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k) :=
        mul_le_mul_of_nonneg_right hratio hgk_nn
      _ = ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) * x ^ k := one_mul _
  have hsplit : n + 1 = (n - 1) + 2 := by omega
  change ((n : ℝ) + 1) / 2 ≤ ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * g k
  rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : 0 ≤ ∑ k ∈ range (n - 1), (-1 : ℝ) ^ k * g (k + 2) :=
    alt_sum_nonneg (n - 1) (fun k => g (k + 2))
      (fun k _ => hg_nn (k + 2))
      (fun k hk => hg_dec (k + 2) (by omega))
  have hre :
      ∑ k ∈ range (n - 1), (-1 : ℝ) ^ (k + 1 + 1) * g (k + 1 + 1) =
        ∑ k ∈ range (n - 1), (-1 : ℝ) ^ k * g (k + 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
      rw [pow_succ, pow_succ]
      ring
    rw [hp]
  rw [hre]
  have hg0 : g 0 = (n : ℝ) + 1 := by
    dsimp only [g]
    simp [Nat.choose_one_right]
  have hg1 : g 1 ≤ ((n : ℝ) + 1) / 2 := by
    dsimp only [g]
    have hch2 : ((n + 1).choose 2 : ℝ) = ((n : ℝ) + 1) * (n : ℝ) / 2 := by
      have hnat : 2 * (n + 1).choose 2 = (n + 1) * n := by
        have := Nat.choose_two_right (n + 1)
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at this
        have hdiv : 2 ∣ (n + 1) * n := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + m + 1) * m, by ring⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
        omega
      have hc : (2 : ℝ) * ((n + 1).choose 2 : ℝ) = ((n : ℝ) + 1) * (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    rw [hch2]
    have hnx : (n : ℝ) * x ≤ 1 := by
      calc
        (n : ℝ) * x ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ :=
          mul_le_mul (by linarith) hx1 hx0 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hrew : ((n : ℝ) + 1) * (n : ℝ) / 2 * x = (((n : ℝ) + 1) / 2) * ((n : ℝ) * x) := by ring
    rw [hrew]
    nlinarith
  simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul]
  linarith

private lemma root_gt_inv (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : (L n).eval r = 0) :
    ((n : ℝ) + 1)⁻¹ < r := by
  by_contra hle
  have hle' : r ≤ ((n : ℝ) + 1)⁻¹ := le_of_not_gt hle
  by_cases hr0 : r ≤ 0
  · linarith [L_eval_pos_of_nonpos n hr0]
  · have hpos : 0 < r := lt_of_not_ge hr0
    have hhalf := L_eval_ge_half n hn hpos.le hle'
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

private def w (n : ℕ) (t : ℝ) : ℝ :=
  t * sqrt t * exp (-(t ^ 2 / 2)) * (L n).eval (t ^ 2)

private def w' (n : ℕ) (t : ℝ) : ℝ :=
  sqrt t * exp (-(t ^ 2 / 2)) *
    ((3 / 2 - t ^ 2) * (L n).eval (t ^ 2) + 2 * t ^ 2 * (L n).derivative.eval (t ^ 2))

private def P (n : ℕ) (t : ℝ) : ℝ :=
  4 * ((n : ℝ) + 1) - t ^ 2 - 3 / (4 * t ^ 2)

private lemma hasDerivAt_w (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (w n) (w' n t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsqrt := Real.hasDerivAt_sqrt ht.ne'
  have htsqrt : HasDerivAt (fun s : ℝ => s * sqrt s) (1 * sqrt t + t * (1 / (2 * sqrt t))) t :=
    (hasDerivAt_id' t).mul hsqrt
  have hexp_arg : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
    have h := (hsq.div_const 2).neg
    apply h.congr_deriv
    ring
  have hexp : HasDerivAt (fun s : ℝ => exp (-(s ^ 2 / 2))) (exp (-(t ^ 2 / 2)) * (-t)) t :=
    hexp_arg.exp
  have hy : HasDerivAt (fun s : ℝ => (L n).eval (s ^ 2))
      ((L n).derivative.eval (t ^ 2) * (2 * t)) t :=
    ((L n).hasDerivAt (t ^ 2)).comp (h := fun s : ℝ => s ^ 2) t hsq
  have htot : HasDerivAt (w n) _ t := ((htsqrt.mul hexp).mul hy)
  apply htot.congr_deriv
  simp only [Pi.mul_apply]
  unfold w'
  have hspos : 0 < sqrt t := Real.sqrt_pos.mpr ht
  field_simp [hspos.ne']
  rw [Real.sq_sqrt ht.le]
  ring

private lemma hasDerivAt_w' (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (w' n) (-(P n t) * w n t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsqrt := Real.hasDerivAt_sqrt ht.ne'
  have hexp_arg : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
    have h := (hsq.div_const 2).neg
    apply h.congr_deriv
    ring
  have hexp : HasDerivAt (fun s : ℝ => exp (-(s ^ 2 / 2))) (exp (-(t ^ 2 / 2)) * (-t)) t :=
    hexp_arg.exp
  have hy : HasDerivAt (fun s : ℝ => (L n).eval (s ^ 2))
      ((L n).derivative.eval (t ^ 2) * (2 * t)) t :=
    ((L n).hasDerivAt (t ^ 2)).comp (h := fun s : ℝ => s ^ 2) t hsq
  have hdy : HasDerivAt (fun s : ℝ => (L n).derivative.eval (s ^ 2))
      ((L n).derivative.derivative.eval (t ^ 2) * (2 * t)) t :=
    ((L n).derivative.hasDerivAt (t ^ 2)).comp (h := fun s : ℝ => s ^ 2) t hsq
  have hc1 : HasDerivAt (fun s : ℝ => 3 / 2 - s ^ 2) (-(2 * t)) t := by
    simpa using hsq.const_sub (3 / 2 : ℝ)
  have hc2 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
    have h := hsq.const_mul (2 : ℝ)
    apply h.congr_deriv
    ring
  have hbr := (hc1.mul hy).add (hc2.mul hdy)
  have htot : HasDerivAt (w' n) _ t := (hsqrt.mul hexp).mul hbr
  apply htot.congr_deriv
  simp only [Pi.mul_apply]
  unfold P w
  have hspos : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hode := laguerre_ode_eval n (t ^ 2)
  have hdd : (L n).derivative.derivative.eval (t ^ 2) =
      ((t ^ 2 - 2) * (L n).derivative.eval (t ^ 2) - (n : ℝ) * (L n).eval (t ^ 2)) / t ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ht.ne')]
    linarith
  rw [hdd]
  field_simp [hspos.ne', ht.ne']
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

private lemma hasDerivAt_P (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (P n) ((3 - 4 * t ^ 4) / (2 * t ^ 3)) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hden : HasDerivAt (fun s : ℝ => 4 * s ^ 2) (8 * t) t := by
    have h := hsq.const_mul (4 : ℝ)
    apply h.congr_deriv
    ring
  have hfrac : HasDerivAt (fun s : ℝ => 3 / (4 * s ^ 2)) (-(3 * (8 * t)) / (4 * t ^ 2) ^ 2) t := by
    have h := (hasDerivAt_const t (3 : ℝ)).div hden (by positivity)
    apply h.congr_deriv
    field_simp [ht.ne']
    ring
  have h1 : HasDerivAt (fun s : ℝ => 4 * ((n : ℝ) + 1) - s ^ 2) (-(2 * t)) t := by
    simpa using hsq.const_sub (4 * ((n : ℝ) + 1))
  have htot : HasDerivAt (P n) _ t := h1.sub hfrac
  apply htot.congr_deriv
  field_simp [ht.ne']
  ring

private def E_left (n : ℕ) (t : ℝ) : ℝ :=
  (w' n t) ^ 2 + P n t * (w n t) ^ 2

private lemma hasDerivAt_E_left (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (E_left n) ((3 - 4 * t ^ 4) / (2 * t ^ 3) * (w n t) ^ 2) t := by
  have hw := hasDerivAt_w n ht
  have hw' := hasDerivAt_w' n ht
  have hP := hasDerivAt_P n ht
  have h1 : HasDerivAt (fun s => (w' n s) ^ 2) (2 * w' n t * (-(P n t) * w n t)) t := by
    have h := (hasDerivAt_pow 2 (w' n t)).comp t hw'
    simpa [Function.comp_def, mul_assoc] using h
  have h2 : HasDerivAt (fun s => (w n s) ^ 2) (2 * w n t * w' n t) t := by
    have h := (hasDerivAt_pow 2 (w n t)).comp t hw
    simpa [Function.comp_def, mul_assoc] using h
  have htot : HasDerivAt (E_left n) _ t := h1.add (hP.mul h2)
  apply htot.congr_deriv
  ring

private def E_right (n : ℕ) (t : ℝ) : ℝ :=
  (w' n t) ^ 2 / P n t + (w n t) ^ 2

private lemma hasDerivAt_E_right (n : ℕ) {t : ℝ} (ht : 0 < t) (hPne : P n t ≠ 0) :
    HasDerivAt (E_right n) ((4 * t ^ 4 - 3) / (2 * t ^ 3 * (P n t) ^ 2) * (w' n t) ^ 2) t := by
  have hw := hasDerivAt_w n ht
  have hw' := hasDerivAt_w' n ht
  have hP := hasDerivAt_P n ht
  have h1 : HasDerivAt (fun s => (w' n s) ^ 2) (2 * w' n t * (-(P n t) * w n t)) t := by
    have h := (hasDerivAt_pow 2 (w' n t)).comp t hw'
    simpa [Function.comp_def, mul_assoc] using h
  have h2 : HasDerivAt (fun s => (w n s) ^ 2) (2 * w n t * w' n t) t := by
    have h := (hasDerivAt_pow 2 (w n t)).comp t hw
    simpa [Function.comp_def, mul_assoc] using h
  have htot : HasDerivAt (E_right n) _ t := (h1.div hP hPne).add h2
  apply htot.congr_deriv
  field_simp [ht.ne', hPne]
  ring

private def tStar : ℝ := sqrt (sqrt 3 / 2)

private lemma tStar_pos : 0 < tStar := by
  unfold tStar
  apply Real.sqrt_pos.mpr
  positivity

private lemma tStar_sq : tStar ^ 2 = sqrt 3 / 2 := by
  unfold tStar
  exact Real.sq_sqrt (by positivity)

private lemma tStar_pow4 : tStar ^ 4 = 3 / 4 := by
  have h : tStar ^ 4 = (tStar ^ 2) ^ 2 := by ring
  rw [h, tStar_sq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma tStar_le_sqrt3 : tStar ≤ sqrt 3 := by
  have hsq : tStar ^ 2 ≤ (sqrt 3) ^ 2 := by
    rw [tStar_sq, Real.sq_sqrt (by norm_num)]
    have hs3 : sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  nlinarith [tStar_pos, Real.sqrt_nonneg 3]

private lemma t0_lt_tStar (n : ℕ) (hn : 1 ≤ n) :
    (sqrt ((n : ℝ) + 1))⁻¹ < tStar := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq_lt : ((sqrt ((n : ℝ) + 1))⁻¹) ^ 2 < tStar ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), tStar_sq]
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      linarith
    have h2 : (1 : ℝ) < sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  nlinarith [tStar_pos, inv_pos.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity))]

private lemma P_bounds_right (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht1 : tStar ≤ t) (ht2 : t ≤ sqrt 3) :
    2 * ((n : ℝ) + 1) ≤ P n t ∧ P n t ≤ 4 * ((n : ℝ) + 1) := by
  have htpos : 0 < t := lt_of_lt_of_le tStar_pos ht1
  have htsq_lo : 3 / 4 ≤ t ^ 2 := by
    have h1 : tStar ^ 2 ≤ t ^ 2 := by nlinarith [tStar_pos]
    rw [tStar_sq] at h1
    have h2 : (3 / 2 : ℝ) ≤ sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have htsq_hi : t ^ 2 ≤ 3 := by
    have h1 : t ^ 2 ≤ (sqrt 3) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hfrac_le : 3 / (4 * t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hfrac_nn : 0 ≤ 3 / (4 * t ^ 2) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold P
  constructor <;> linarith

private lemma E_left_monotoneOn (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (E_left n) (Set.Icc (sqrt ((n : ℝ) + 1))⁻¹ tStar) := by
  have hpos_lo : 0 < (sqrt ((n : ℝ) + 1))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hdiff : ∀ t ∈ Set.Icc (sqrt ((n : ℝ) + 1))⁻¹ tStar,
      HasDerivAt (E_left n) ((3 - 4 * t ^ 4) / (2 * t ^ 3) * (w n t) ^ 2) t := by
    intro t ht
    exact hasDerivAt_E_left n (lt_of_lt_of_le hpos_lo ht.1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hmem := interior_subset ht
    rw [(hdiff t hmem).deriv]
    have htpos : 0 < t := lt_of_lt_of_le hpos_lo hmem.1
    have ht4 : t ^ 4 ≤ 3 / 4 := by
      have hle : t ^ 4 ≤ tStar ^ 4 := pow_le_pow_left₀ htpos.le hmem.2 4
      rwa [tStar_pow4] at hle
    have hnum : 0 ≤ 3 - 4 * t ^ 4 := by linarith
    exact mul_nonneg (div_nonneg hnum (by positivity)) (sq_nonneg _)

private lemma E_right_monotoneOn (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (E_right n) (Set.Icc tStar (sqrt 3)) := by
  have hdiff : ∀ t ∈ Set.Icc tStar (sqrt 3),
      HasDerivAt (E_right n) ((4 * t ^ 4 - 3) / (2 * t ^ 3 * (P n t) ^ 2) * (w' n t) ^ 2) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le tStar_pos ht.1
    have hPpos : 0 < P n t := lt_of_lt_of_le (by positivity) (P_bounds_right n hn ht.1 ht.2).1
    exact hasDerivAt_E_right n htpos hPpos.ne'
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hmem := interior_subset ht
    rw [(hdiff t hmem).deriv]
    have htpos : 0 < t := lt_of_lt_of_le tStar_pos hmem.1
    have ht4 : 3 / 4 ≤ t ^ 4 := by
      have hge : tStar ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ tStar_pos.le hmem.1 4
      rwa [tStar_pow4] at hge
    have hnum : 0 ≤ 4 * t ^ 4 - 3 := by linarith
    exact mul_nonneg (div_nonneg hnum (by positivity)) (sq_nonneg _)

private lemma E_left_t0_ge (n : ℕ) (hn : 1 ≤ n) :
    exp (-1) / 4 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤
      E_left n (sqrt ((n : ℝ) + 1))⁻¹ := by
  set t0 : ℝ := (sqrt ((n : ℝ) + 1))⁻¹
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hspos : 0 < sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ht0_pos : 0 < t0 := inv_pos.mpr hspos
  have ht0_sq : t0 ^ 2 = ((n : ℝ) + 1)⁻¹ := by
    dsimp only [t0]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hP0 : (n : ℝ) + 1 ≤ P n t0 := by
    unfold P
    rw [ht0_sq]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith
    have h34 : 3 / (4 * ((n : ℝ) + 1)⁻¹) = 3 / 4 * ((n : ℝ) + 1) := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    rw [h34]
    linarith
  have hL0 : ((n : ℝ) + 1) / 2 ≤ (L n).eval (t0 ^ 2) := by
    rw [ht0_sq]
    exact L_eval_ge_half n hn (by positivity) le_rfl
  have hexp_ge : exp (-1) ≤ exp (-(t0 ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [ht0_sq]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith
    linarith
  have hw0_sq :
      (w n t0) ^ 2 =
        t0 ^ 2 * t0 * exp (-(t0 ^ 2 / 2)) ^ 2 * ((L n).eval (t0 ^ 2)) ^ 2 := by
    unfold w
    have hssq : sqrt t0 ^ 2 = t0 := Real.sq_sqrt ht0_pos.le
    calc
      (t0 * sqrt t0 * exp (-(t0 ^ 2 / 2)) * (L n).eval (t0 ^ 2)) ^ 2
          = t0 ^ 2 * sqrt t0 ^ 2 * exp (-(t0 ^ 2 / 2)) ^ 2 * ((L n).eval (t0 ^ 2)) ^ 2 := by ring
      _ = t0 ^ 2 * t0 * exp (-(t0 ^ 2 / 2)) ^ 2 * ((L n).eval (t0 ^ 2)) ^ 2 := by rw [hssq]
  have hw0_ge : exp (-1) / 4 * sqrt ((n : ℝ) + 1) ≤ (w n t0) ^ 2 := by
    rw [hw0_sq, ht0_sq]
    have hLsq : (((n : ℝ) + 1) / 2) ^ 2 ≤ ((L n).eval ((n : ℝ) + 1)⁻¹) ^ 2 := by
      rw [← ht0_sq]
      nlinarith
    have hexp_ge' : exp (-1) ≤ exp (-(((n : ℝ) + 1)⁻¹ / 2)) ^ 2 := by
      rwa [ht0_sq] at hexp_ge
    have hprod :
        ((n : ℝ) + 1)⁻¹ * t0 * exp (-1) * (((n : ℝ) + 1) / 2) ^ 2 ≤
          ((n : ℝ) + 1)⁻¹ * t0 * exp (-(((n : ℝ) + 1)⁻¹ / 2)) ^ 2 *
            ((L n).eval ((n : ℝ) + 1)⁻¹) ^ 2 := by
      have ha : ((n : ℝ) + 1)⁻¹ * t0 * exp (-1) ≤
          ((n : ℝ) + 1)⁻¹ * t0 * exp (-(((n : ℝ) + 1)⁻¹ / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_ge' (by positivity)
      exact mul_le_mul ha hLsq (by positivity) (by positivity)
    have heq :
        ((n : ℝ) + 1)⁻¹ * t0 * exp (-1) * (((n : ℝ) + 1) / 2) ^ 2 =
          exp (-1) / 4 * sqrt ((n : ℝ) + 1) := by
      dsimp only [t0]
      have hssq : sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hspos.ne', hne]
      nlinarith [hssq]
    linarith
  have hPw : exp (-1) / 4 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤ P n t0 * (w n t0) ^ 2 := by
    have h := mul_le_mul hP0 hw0_ge (by positivity) (le_trans (by positivity) hP0)
    linarith
  unfold E_left
  nlinarith [sq_nonneg (w' n t0)]

private lemma E_right_ge_on_right (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht1 : tStar ≤ t) (ht2 : t ≤ sqrt 3) :
    exp (-1) / 16 * sqrt ((n : ℝ) + 1) ≤ E_right n t := by
  have hmono_r := E_right_monotoneOn n hn
  have hle1 : E_right n tStar ≤ E_right n t :=
    hmono_r ⟨le_rfl, tStar_le_sqrt3⟩ ⟨ht1, ht2⟩ ht1
  have hPstar := P_bounds_right n hn le_rfl tStar_le_sqrt3
  have hPstar_pos : 0 < P n tStar := lt_of_lt_of_le (by positivity) hPstar.1
  have hEr_star : E_right n tStar = E_left n tStar / P n tStar := by
    unfold E_right E_left
    field_simp [hPstar_pos.ne']
  have hmono_l := E_left_monotoneOn n hn
  have ht0_lt := t0_lt_tStar n hn
  have hEl_star : E_left n (sqrt ((n : ℝ) + 1))⁻¹ ≤ E_left n tStar :=
    hmono_l ⟨le_rfl, ht0_lt.le⟩ ⟨ht0_lt.le, le_rfl⟩ ht0_lt.le
  have hEl_ge := le_trans (E_left_t0_ge n hn) hEl_star
  have hdiv :
      exp (-1) / 16 * sqrt ((n : ℝ) + 1) ≤ E_left n tStar / P n tStar := by
    rw [le_div_iff₀ hPstar_pos]
    have h1 : exp (-1) / 16 * sqrt ((n : ℝ) + 1) * P n tStar ≤
        exp (-1) / 16 * sqrt ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hPstar.2 (by positivity)
    linarith
  linarith

private lemma w'_sq_le_at_root (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr3 : r ≤ 3)
    (hLr : (L n).eval r = 0) :
    (w' n (sqrt r)) ^ 2 ≤ 108 * ((L n).derivative.eval r) ^ 2 := by
  unfold w'
  rw [Real.sq_sqrt hr0.le, hLr]
  have hspos : 0 < sqrt r := Real.sqrt_pos.mpr hr0
  have hexp_le : exp (-(r / 2)) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsq : sqrt (sqrt r) ^ 2 = sqrt r := Real.sq_sqrt hspos.le
  have hrew :
      (sqrt (sqrt r) * exp (-(r / 2)) * ((3 / 2 - r) * 0 + 2 * r * (L n).derivative.eval r)) ^ 2 =
        4 * r ^ 2 * sqrt r * exp (-(r / 2)) ^ 2 * ((L n).derivative.eval r) ^ 2 := by
    calc
      (sqrt (sqrt r) * exp (-(r / 2)) * ((3 / 2 - r) * 0 + 2 * r * (L n).derivative.eval r)) ^ 2
          = 4 * r ^ 2 * sqrt (sqrt r) ^ 2 * exp (-(r / 2)) ^ 2 * ((L n).derivative.eval r) ^ 2 := by
            ring
      _ = 4 * r ^ 2 * sqrt r * exp (-(r / 2)) ^ 2 * ((L n).derivative.eval r) ^ 2 := by rw [hsq]
  rw [hrew]
  have hs3 : sqrt r ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hcoef : 4 * r ^ 2 * sqrt r * exp (-(r / 2)) ^ 2 ≤ 108 := by
    have h1 : 4 * r ^ 2 * sqrt r ≤ 4 * 3 ^ 2 * 3 := by
      have ha : 4 * r ^ 2 ≤ 4 * 3 ^ 2 := by nlinarith
      exact mul_le_mul ha hs3 hspos.le (by positivity)
    have h2 : 4 * r ^ 2 * sqrt r * exp (-(r / 2)) ^ 2 ≤ 4 * r ^ 2 * sqrt r * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

private lemma P_E_right_le_energy3 (n : ℕ) (hn : 1 ≤ n) :
    P n (sqrt 3) * E_right n (sqrt 3) ≤ 225 * energy n 3 := by
  have hP3 := P_bounds_right n hn tStar_le_sqrt3 le_rfl
  have hP3_pos : 0 < P n (sqrt 3) := lt_of_lt_of_le (by positivity) hP3.1
  have hPE : P n (sqrt 3) * E_right n (sqrt 3) =
      (w' n (sqrt 3)) ^ 2 + P n (sqrt 3) * (w n (sqrt 3)) ^ 2 := by
    unfold E_right
    field_simp [hP3_pos.ne']
  rw [hPE]
  set y : ℝ := (L n).eval 3
  set dy : ℝ := (L n).derivative.eval 3
  set A : ℝ := dy - y / 3
  have hs3_pos : 0 < sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_le2 : sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hexp_le : exp (-(3 / 2 : ℝ)) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hw'_le : (w' n (sqrt 3)) ^ 2 ≤ 144 * A ^ 2 + y ^ 2 := by
    unfold w'
    rw [hs3_sq]
    have hssq : sqrt (sqrt 3) ^ 2 = sqrt 3 := Real.sq_sqrt hs3_pos.le
    have hrew :
        (sqrt (sqrt 3) * exp (-(3 / 2)) * ((3 / 2 - 3) * y + 2 * 3 * dy)) ^ 2 =
          sqrt 3 * exp (-(3 / 2)) ^ 2 * (6 * A + y / 2) ^ 2 := by
      dsimp only [A]
      calc
        (sqrt (sqrt 3) * exp (-(3 / 2)) * ((3 / 2 - 3) * y + 2 * 3 * dy)) ^ 2
            = sqrt (sqrt 3) ^ 2 * exp (-(3 / 2)) ^ 2 * (6 * (dy - y / 3) + y / 2) ^ 2 := by ring
        _ = sqrt 3 * exp (-(3 / 2)) ^ 2 * (6 * (dy - y / 3) + y / 2) ^ 2 := by rw [hssq]
    rw [hrew]
    have hcs : (6 * A + y / 2) ^ 2 ≤ 72 * A ^ 2 + y ^ 2 / 2 := by
      nlinarith [sq_nonneg (6 * A - y / 2)]
    have hcoef : sqrt 3 * exp (-(3 / 2)) ^ 2 ≤ 2 := by
      have := mul_le_mul hs3_le2 hexp_le (by positivity) (by norm_num)
      linarith
    have h1 : sqrt 3 * exp (-(3 / 2)) ^ 2 * (6 * A + y / 2) ^ 2 ≤
        2 * (72 * A ^ 2 + y ^ 2 / 2) :=
      mul_le_mul hcoef hcs (sq_nonneg _) (by norm_num)
    linarith
  have hw_le : (w n (sqrt 3)) ^ 2 ≤ 6 * y ^ 2 := by
    unfold w
    rw [hs3_sq]
    have hssq : sqrt (sqrt 3) ^ 2 = sqrt 3 := Real.sq_sqrt hs3_pos.le
    have hrew :
        (sqrt 3 * sqrt (sqrt 3) * exp (-(3 / 2)) * y) ^ 2 =
          3 * sqrt 3 * exp (-(3 / 2)) ^ 2 * y ^ 2 := by
      calc
        (sqrt 3 * sqrt (sqrt 3) * exp (-(3 / 2)) * y) ^ 2
            = sqrt 3 ^ 2 * sqrt (sqrt 3) ^ 2 * exp (-(3 / 2)) ^ 2 * y ^ 2 := by ring
        _ = 3 * sqrt 3 * exp (-(3 / 2)) ^ 2 * y ^ 2 := by rw [hs3_sq, hssq]
    rw [hrew]
    have hcoef : 3 * sqrt 3 * exp (-(3 / 2)) ^ 2 ≤ 6 := by
      have := mul_le_mul (show 3 * sqrt 3 ≤ 6 by linarith) hexp_le (by positivity) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hPw_le : P n (sqrt 3) * (w n (sqrt 3)) ^ 2 ≤ 24 * ((n : ℝ) + 1) * y ^ 2 := by
    have h := mul_le_mul hP3.2 hw_le (sq_nonneg _) (by positivity)
    linarith
  have henergy3 : A ^ 2 + ((n : ℝ) + 1) / 9 * y ^ 2 ≤ energy n 3 := by
    unfold energy
    dsimp only [A, y, dy]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiff :
        dy ^ 2 - 2 * (3 : ℝ)⁻¹ * (y * dy) + (((n : ℝ) + 1) * (3 : ℝ)⁻¹ - 3 * ((3 : ℝ) ^ 2)⁻¹) * y ^ 2 -
          ((dy - y / 3) ^ 2 + ((n : ℝ) + 1) / 9 * y ^ 2) =
          (2 * ((n : ℝ) - 1) / 9) * y ^ 2 := by
      ring
    have hnn : 0 ≤ (2 * ((n : ℝ) - 1) / 9) * y ^ 2 := by
      exact mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcomb :
      144 * A ^ 2 + y ^ 2 + 24 * ((n : ℝ) + 1) * y ^ 2 ≤
        225 * (A ^ 2 + ((n : ℝ) + 1) / 9 * y ^ 2) := by
    nlinarith [sq_nonneg A, sq_nonneg y]
  linarith

private lemma K_le_bound : K ≤ exp (-1) / 1800 := by
  unfold K
  have he3 : exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he1 : exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsq : (exp (-1) / 2) ^ 2 ≤ exp (-1) / 4 := by
    have : exp (-1) ^ 2 ≤ exp (-1) := by nlinarith [Real.exp_pos (-1)]
    linarith
  have hprod : exp (-3) * (exp (-1) / 2) ^ 2 ≤ 1 * (exp (-1) / 4) :=
    mul_le_mul he3 hsq (by positivity) (by norm_num)
  linarith [Real.exp_pos (-1)]

end OMA.Proof_mo_109906_R1_H2

open OMA.S_mo_109906 OMA.Proof_mo_109906_R1_H2 in
theorem OMA.solution : OMA.R_mo_109906_R1.H2 := by
  intro n hn r hLr
  have hr_gt := root_gt_inv n hn hLr
  have hr0 : 0 < r := lt_trans (inv_pos.mpr (by positivity)) hr_gt
  have hK := K_le_bound
  have hns_nn : 0 ≤ ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) := by positivity
  have hens : 0 ≤ exp (-1) * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) := by positivity
  by_cases hr3 : r ≤ 3
  · have h108 := w'_sq_le_at_root n hr0 hr3 hLr
    by_cases hrstar : r ≤ sqrt 3 / 2
    · have ht0_le : (sqrt ((n : ℝ) + 1))⁻¹ ≤ sqrt r := by
        rw [← Real.sqrt_inv]
        exact Real.sqrt_le_sqrt hr_gt.le
      have ht_le_star : sqrt r ≤ tStar := by
        unfold tStar
        exact Real.sqrt_le_sqrt hrstar
      have hmono := E_left_monotoneOn n hn
      have hEl : E_left n (sqrt ((n : ℝ) + 1))⁻¹ ≤ E_left n (sqrt r) :=
        hmono ⟨le_rfl, (t0_lt_tStar n hn).le⟩ ⟨ht0_le, ht_le_star⟩ ht0_le
      have hEl_r : E_left n (sqrt r) = (w' n (sqrt r)) ^ 2 := by
        unfold E_left w
        rw [Real.sq_sqrt hr0.le, hLr]
        ring
      have hw'_ge := le_trans (E_left_t0_ge n hn) (hEl.trans_eq hEl_r)
      have hbase : exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤
          ((L n).derivative.eval r) ^ 2 := by
        linarith
      calc
        K * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)
            = K * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) := by ring
        _ ≤ (exp (-1) / 1800) * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hK hns_nn
        _ = exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) := by ring
        _ ≤ ((L n).derivative.eval r) ^ 2 := hbase
    · have hrstar_ge : sqrt 3 / 2 ≤ r := le_of_not_ge hrstar
      have ht_ge_star : tStar ≤ sqrt r := by
        unfold tStar
        exact Real.sqrt_le_sqrt hrstar_ge
      have ht_le_3 : sqrt r ≤ sqrt 3 := Real.sqrt_le_sqrt hr3
      have hEr := E_right_ge_on_right n hn ht_ge_star ht_le_3
      have hP := P_bounds_right n hn ht_ge_star ht_le_3
      have hPpos : 0 < P n (sqrt r) := lt_of_lt_of_le (by positivity) hP.1
      have hEr_r : E_right n (sqrt r) = (w' n (sqrt r)) ^ 2 / P n (sqrt r) := by
        unfold E_right w
        rw [Real.sq_sqrt hr0.le, hLr]
        ring
      rw [hEr_r, le_div_iff₀ hPpos] at hEr
      have hprod :
          exp (-1) / 8 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤ (w' n (sqrt r)) ^ 2 := by
        have h1 : exp (-1) / 16 * sqrt ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) ≤
            exp (-1) / 16 * sqrt ((n : ℝ) + 1) * P n (sqrt r) :=
          mul_le_mul_of_nonneg_left hP.1 (by positivity)
        linarith
      have hbase : exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤
          ((L n).derivative.eval r) ^ 2 := by
        linarith
      calc
        K * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)
            = K * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) := by ring
        _ ≤ (exp (-1) / 1800) * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hK hns_nn
        _ = exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) := by ring
        _ ≤ ((L n).derivative.eval r) ^ 2 := hbase
  · have hr3_ge : 3 ≤ r := le_of_not_ge hr3
    have hmono := energy_monotoneOn n hn
    have hE3_le : energy n 3 ≤ energy n r :=
      hmono Set.self_mem_Ici hr3_ge hr3_ge
    have hEr : energy n r = ((L n).derivative.eval r) ^ 2 := by
      unfold energy
      rw [hLr]
      ring
    rw [hEr] at hE3_le
    have h225 := P_E_right_le_energy3 n hn
    have hEr3 := E_right_ge_on_right n hn tStar_le_sqrt3 le_rfl
    have hP3 := P_bounds_right n hn tStar_le_sqrt3 le_rfl
    have hPE3 : exp (-1) / 8 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤
        P n (sqrt 3) * E_right n (sqrt 3) := by
      have h := mul_le_mul hP3.1 hEr3 (by positivity) (le_trans (by positivity) hP3.1)
      linarith
    have hbase : exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) ≤
        ((L n).derivative.eval r) ^ 2 := by
      linarith
    calc
      K * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)
          = K * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) := by ring
      _ ≤ (exp (-1) / 1800) * (((n : ℝ) + 1) * sqrt ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hK hns_nn
      _ = exp (-1) / 1800 * ((n : ℝ) + 1) * sqrt ((n : ℝ) + 1) := by ring
      _ ≤ ((L n).derivative.eval r) ^ 2 := hbase
