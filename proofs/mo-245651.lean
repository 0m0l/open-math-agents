import OMAStatements.S_mo_245651
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Bertrand

namespace OMA.S_mo_245651

/-! ### Section 1: Elementary Positivity & Factorial Tail Bounds -/

private lemma effectiveLWPrimeThreshold_pos (n D d q : ℕ) (A B : ℝ) (hd : 0 < d) :
    0 < effectiveLWPrimeThreshold n D d q A B := by
  unfold effectiveLWPrimeThreshold
  exact lt_of_lt_of_le hd (le_max_left _ _)

private lemma effectiveLWBound_pos (n D d q : ℕ) (A B : ℝ)
    (hn : 0 < n) (hD : 0 < D) (hd : 0 < d) (hq : 0 < q) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    0 < effectiveLWBound n D d q A B := by
  unfold effectiveLWBound
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA' : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA
  have hB' : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB
  have hfac : (0 : ℝ) < (Nat.factorial (2 * n ^ D * effectiveLWPrimeThreshold n D d q A B) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma pow_div_factorial_le_exp_mul_half_pow (R : ℝ) (hR : 1 ≤ R) (k : ℕ)
    (hk : Nat.ceil (2 * R) ≤ k) :
    R ^ k / (Nat.factorial k : ℝ) ≤ Real.exp R * (1 / 2 : ℝ) ^ (k - Nat.ceil (2 * R)) := by
  set N₁ := Nat.ceil (2 * R)
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction t with
  | zero =>
    simp only [add_zero, pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.range (N₁ + 1), R ^ i / (Nat.factorial i : ℝ) ≤ Real.exp R :=
      Real.sum_le_exp_of_nonneg hR0 (N₁ + 1)
    have hmem : N₁ ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N₁)
    exact le_trans
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hR0 i) (Nat.cast_nonneg _)) hmem)
      hsum
  | succ t ih =>
    have hstep : R ^ (N₁ + (t + 1)) / (Nat.factorial (N₁ + (t + 1)) : ℝ) =
        (R ^ (N₁ + t) / (Nat.factorial (N₁ + t) : ℝ)) * (R / ((N₁ + t + 1 : ℕ) : ℝ)) := by
      rw [div_mul_div_comm, ← add_assoc, pow_succ, Nat.factorial_succ]
      push_cast
      rw [mul_comm ((N₁ + t : ℝ) + 1)]
    rw [hstep, pow_succ]
    have hN1 : 2 * R ≤ (N₁ : ℝ) := Nat.le_ceil (2 * R)
    have hden : 2 * R ≤ ((N₁ + t + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpos_den : (0 : ℝ) < ((N₁ + t + 1 : ℕ) : ℝ) := by positivity
    have hfrac : R / ((N₁ + t + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc
      (R ^ (N₁ + t) / (Nat.factorial (N₁ + t) : ℝ)) * (R / ((N₁ + t + 1 : ℕ) : ℝ))
          ≤ (Real.exp R * (1 / 2 : ℝ) ^ t) * (1 / 2) :=
        mul_le_mul ih hfrac (by positivity) (by positivity)
      _ = Real.exp R * ((1 / 2 : ℝ) ^ t * (1 / 2)) := by ring

private lemma exp_le_four_pow_ceil (R : ℝ) :
    Real.exp R ≤ (4 : ℝ) ^ (Nat.ceil R) := by
  have he1 : Real.exp 1 ≤ 4 := by
    have h := Real.exp_one_lt_d9
    linarith
  have h1 : Real.exp R ≤ Real.exp (Nat.ceil R : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil R)
  have h2 : Real.exp (Nat.ceil R : ℝ) = (Real.exp 1) ^ (Nat.ceil R) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h2] at h1
  exact le_trans h1 (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 _)

private lemma tail_bound_le_half (C₀ R₀ : ℝ) (hC₀ : 0 ≤ C₀) (hR₀ : 1 ≤ R₀) (p : ℕ)
    (hp : 1 + 4 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀) ≤ p) :
    C₀ * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)) ≤ 1 / 2 := by
  have hp1 : 1 ≤ p := by omega
  have hN1 : Nat.ceil (2 * R₀) ≤ 2 * Nat.ceil R₀ := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    linarith [Nat.le_ceil R₀]
  have hk_ge : Nat.ceil (2 * R₀) ≤ p - 1 := by omega
  have htail := pow_div_factorial_le_exp_mul_half_pow R₀ hR₀ (p - 1) hk_ge
  have hexp_diff : 2 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀) ≤ (p - 1) - Nat.ceil (2 * R₀) := by
    omega
  have hpow_le : (1 / 2 : ℝ) ^ ((p - 1) - Nat.ceil (2 * R₀)) ≤
      (1 / 2 : ℝ) ^ (2 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_diff
  have hsplit : (1 / 2 : ℝ) ^ (2 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀)) =
      ((4 : ℝ) ^ (Nat.ceil R₀))⁻¹ * ((2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)))⁻¹ := by
    rw [pow_add, pow_mul]
    have h14 : ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [h14, one_div, inv_pow, inv_pow]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (Nat.ceil R₀) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)) := by positivity
  have hexp4 : Real.exp R₀ ≤ (4 : ℝ) ^ (Nat.ceil R₀) :=
    exp_le_four_pow_ceil R₀
  have h2ge : 2 * C₀ * R₀ ≤ (2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)) := by
    have hlt : Nat.ceil (2 * C₀ * R₀) < 2 ^ (Nat.ceil (2 * C₀ * R₀)) := Nat.lt_two_pow_self
    have hle : (Nat.ceil (2 * C₀ * R₀) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)) := by
      exact_mod_cast le_of_lt hlt
    exact le_trans (Nat.le_ceil (2 * C₀ * R₀)) hle
  have hpow_eq : R₀ ^ p = R₀ * R₀ ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
  calc
    C₀ * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ))
        = (C₀ * R₀) * (R₀ ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) := by
          rw [hpow_eq]; ring
    _ ≤ (C₀ * R₀) * (Real.exp R₀ * (1 / 2 : ℝ) ^ ((p - 1) - Nat.ceil (2 * R₀))) := by
          exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (C₀ * R₀) * (Real.exp R₀ *
          (((4 : ℝ) ^ (Nat.ceil R₀))⁻¹ * ((2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)))⁻¹)) := by
          rw [← hsplit]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg R₀)) (by positivity)
    _ = ((C₀ * R₀) * ((2 : ℝ) ^ (Nat.ceil (2 * C₀ * R₀)))⁻¹) *
          (Real.exp R₀ * ((4 : ℝ) ^ (Nat.ceil R₀))⁻¹) := by ring
    _ ≤ (1 / 2) * 1 := by
          refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
          · rw [← div_eq_mul_inv, div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          · rw [← div_eq_mul_inv, div_le_one h4pos]
            exact hexp4
    _ = 1 / 2 := mul_one _

/-! ### Section 2: Polynomial Derivative Sum, Mean Value Bound & Coefficient L1 Norm -/

private noncomputable def polyDerivSum (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), (Polynomial.derivative^[k] P).eval z

private lemma iterate_derivative_eq_zero_of_lt (P : Polynomial ℂ) (k : ℕ)
    (hk : P.natDegree < k) : Polynomial.derivative^[k] P = 0 := by
  induction k generalizing P with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      clear ih h0 hk
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_zero]
    · apply ih
      have hdeg := Polynomial.natDegree_derivative_lt h0
      omega

private lemma hasDerivAt_polyDerivSum (P : Polynomial ℂ) (z : ℂ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => Complex.exp ((1 - (t : ℂ)) * z) * polyDerivSum P ((t : ℂ) * z))
      (-z * Complex.exp ((1 - (s : ℂ)) * z) * P.eval ((s : ℂ) * z)) s := by
  have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt
  have htz : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
    simpa using hofReal.mul_const z
  have hexp_arg : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * z) (-z) s := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1 : ℂ) s := by
      simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub hofReal
    simpa using h1.mul_const z
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((1 - (t : ℂ)) * z))
      (Complex.exp ((1 - (s : ℂ)) * z) * (-z)) s :=
    (Complex.hasDerivAt_exp ((1 - (s : ℂ)) * z)).comp s hexp_arg
  have hsum : HasDerivAt (fun t : ℝ => polyDerivSum P ((t : ℂ) * z))
      (∑ k ∈ Finset.range (P.natDegree + 1),
        (Polynomial.derivative^[k + 1] P).eval ((s : ℂ) * z) * z) s := by
    unfold polyDerivSum
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp : HasDerivAt (fun w : ℂ => (Polynomial.derivative^[k] P).eval w)
        ((Polynomial.derivative (Polynomial.derivative^[k] P)).eval ((s : ℂ) * z))
        ((s : ℂ) * z) :=
      (Polynomial.derivative^[k] P).hasDerivAt ((s : ℂ) * z)
    have hcomp := hp.comp s htz
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using hcomp
  have hprod := hexp.fun_mul hsum
  have htele :
      (Complex.exp ((1 - (s : ℂ)) * z) * (-z)) * polyDerivSum P ((s : ℂ) * z) +
        Complex.exp ((1 - (s : ℂ)) * z) *
          (∑ k ∈ Finset.range (P.natDegree + 1),
            (Polynomial.derivative^[k + 1] P).eval ((s : ℂ) * z) * z) =
      -z * Complex.exp ((1 - (s : ℂ)) * z) * P.eval ((s : ℂ) * z) := by
    have hsum_tele :
        (∑ k ∈ Finset.range (P.natDegree + 1),
          (Polynomial.derivative^[k + 1] P).eval ((s : ℂ) * z)) -
        polyDerivSum P ((s : ℂ) * z) = - P.eval ((s : ℂ) * z) := by
      unfold polyDerivSum
      have hsub := Finset.sum_range_sub
        (fun k => (Polynomial.derivative^[k] P).eval ((s : ℂ) * z)) (P.natDegree + 1)
      have hzero : (Polynomial.derivative^[P.natDegree + 1] P).eval ((s : ℂ) * z) = 0 := by
        rw [iterate_derivative_eq_zero_of_lt P (P.natDegree + 1) (Nat.lt_succ_self _),
          Polynomial.eval_zero]
      rw [hzero, Function.iterate_zero_apply] at hsub
      simpa using hsub
    rw [← Finset.sum_mul]
    calc
      (Complex.exp ((1 - (s : ℂ)) * z) * (-z)) * polyDerivSum P ((s : ℂ) * z) +
          Complex.exp ((1 - (s : ℂ)) * z) *
            ((∑ k ∈ Finset.range (P.natDegree + 1),
              (Polynomial.derivative^[k + 1] P).eval ((s : ℂ) * z)) * z)
          = Complex.exp ((1 - (s : ℂ)) * z) * z *
              ((∑ k ∈ Finset.range (P.natDegree + 1),
                (Polynomial.derivative^[k + 1] P).eval ((s : ℂ) * z)) -
                polyDerivSum P ((s : ℂ) * z)) := by ring
      _ = Complex.exp ((1 - (s : ℂ)) * z) * z * (- P.eval ((s : ℂ) * z)) := by rw [hsum_tele]
      _ = -z * Complex.exp ((1 - (s : ℂ)) * z) * P.eval ((s : ℂ) * z) := by ring
  simpa only [htele] using hprod

private lemma norm_polyDerivSum_sub_exp_mul (P : Polynomial ℂ) (z : ℂ) (M : ℝ)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖P.eval ((s : ℂ) * z)‖ ≤ M) :
    ‖polyDerivSum P z - Complex.exp z * polyDerivSum P 0‖ ≤ ‖z‖ * Real.exp ‖z‖ * M := by
  let g : ℝ → ℂ := fun t => Complex.exp ((1 - (t : ℂ)) * z) * polyDerivSum P ((t : ℂ) * z)
  let g' : ℝ → ℂ := fun t => -z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Icc (0 : ℝ) 1) s :=
    fun s _ => (hasDerivAt_polyDerivSum P z s).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g' s‖ ≤ ‖z‖ * Real.exp ‖z‖ * M := by
    intro s hs
    simp only [g', norm_mul, norm_neg, Complex.norm_exp]
    have hre : (((1 - (s : ℂ)) * z).re) ≤ ‖z‖ := by
      have h1 : (((1 - (s : ℂ)) * z).re) = (1 - s) * z.re := by simp
      rw [h1]
      have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have h1s1 : 1 - s ≤ 1 := by linarith [hs.1]
      calc
        (1 - s) * z.re ≤ (1 - s) * ‖z‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm z) h1s0
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right h1s1 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    have hexp : Real.exp (((1 - (s : ℂ)) * z).re) ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hexp (norm_nonneg z))
      (hM s hs) (norm_nonneg _) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = polyDerivSum P z := by simp [g]
  have hg0 : g 0 = Complex.exp z * polyDerivSum P 0 := by simp [g]
  rw [hg1, hg0] at hmvt
  simpa using hmvt

private noncomputable def polyL1Norm (P : Polynomial ℂ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖

private lemma polyL1Norm_eq_sum (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    polyL1Norm P = ∑ k ∈ Finset.range (N + 1), ‖P.coeff k‖ := by
  unfold polyL1Norm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]

private lemma polyL1Norm_nonneg (P : Polynomial ℂ) : 0 ≤ polyL1Norm P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma polyL1Norm_one : polyL1Norm (1 : Polynomial ℂ) = 1 := by
  unfold polyL1Norm
  simp

private lemma polyL1Norm_mul_le (P Q : Polynomial ℂ) :
    polyL1Norm (P * Q) ≤ polyL1Norm P * polyL1Norm Q := by
  have hdeg : (P * Q).natDegree ≤ P.natDegree + Q.natDegree := Polynomial.natDegree_mul_le
  rw [polyL1Norm_eq_sum (P * Q) (P.natDegree + Q.natDegree) hdeg]
  have hstep : ∑ k ∈ Finset.range (P.natDegree + Q.natDegree + 1), ‖(P * Q).coeff k‖ ≤
      ∑ k ∈ Finset.range (P.natDegree + Q.natDegree + 1),
        ∑ x ∈ Finset.antidiagonal k, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Polynomial.coeff_mul]
    calc
      ‖∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2‖
          ≤ ∑ x ∈ Finset.antidiagonal k, ‖P.coeff x.1 * Q.coeff x.2‖ := norm_sum_le _ _
      _ = ∑ x ∈ Finset.antidiagonal k, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
          simp only [norm_mul]
  refine le_trans hstep ?_
  unfold polyL1Norm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hreidx : ∑ k ∈ Finset.range (P.natDegree + Q.natDegree + 1),
      ∑ x ∈ Finset.antidiagonal k, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ =
      ∑ x ∈ (Finset.range (P.natDegree + Q.natDegree + 1)).biUnion Finset.antidiagonal,
        ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
    rw [Finset.sum_biUnion]
    intro k₁ _ k₂ _ hne
    change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_antidiagonal] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  rw [hreidx]
  let s₁ := (Finset.range (P.natDegree + Q.natDegree + 1)).biUnion Finset.antidiagonal
  let s₂ := Finset.range (P.natDegree + 1) ×ˢ Finset.range (Q.natDegree + 1)
  have hfilt : ∑ x ∈ s₁, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ ≤
      ∑ x ∈ s₂, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
    have heq : ∑ x ∈ s₁, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ =
        ∑ x ∈ s₁ ∩ s₂, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro x hx hnot
      rw [Finset.mem_inter] at hnot
      have hnot2 : x ∉ s₂ := fun h => hnot ⟨hx, h⟩
      simp only [s₂, Finset.mem_product, Finset.mem_range, not_and_or] at hnot2
      rcases hnot2 with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega), norm_zero, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), norm_zero, mul_zero]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact hfilt

private lemma polyL1Norm_pow_le (P : Polynomial ℂ) (k : ℕ) :
    polyL1Norm (P ^ k) ≤ (polyL1Norm P) ^ k := by
  induction k with
  | zero => simp [polyL1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (polyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg P))

private lemma polyL1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyL1Norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (polyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (polyL1Norm_nonneg _))

private lemma polyL1Norm_linear_le (a b : ℂ) :
    polyL1Norm (Polynomial.C a * Polynomial.X - Polynomial.C b) ≤ ‖a‖ + ‖b‖ := by
  have hdeg : (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    have hcx : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    simpa [Polynomial.natDegree_C] using hcx
  rw [polyL1Norm_eq_sum _ 1 hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    Nat.zero_ne_one, one_ne_zero, ↓reduceIte, zero_sub, norm_neg, sub_zero]
  linarith

private lemma iterate_derivative_eval_zero (P : Polynomial ℂ) (k : ℕ) :
    (Polynomial.derivative^[k] P).eval 0 = (Nat.factorial k : ℂ) * P.coeff k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

private lemma norm_polyDerivSum_zero_le (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    ‖polyDerivSum P 0‖ ≤ (Nat.factorial N : ℝ) * polyL1Norm P := by
  unfold polyDerivSum polyL1Norm
  rw [Finset.mul_sum]
  calc
    ‖∑ k ∈ Finset.range (P.natDegree + 1), (Polynomial.derivative^[k] P).eval 0‖
        ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖(Polynomial.derivative^[k] P).eval 0‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), (Nat.factorial k : ℝ) * ‖P.coeff k‖ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterate_derivative_eval_zero, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), (Nat.factorial N : ℝ) * ‖P.coeff k‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial N : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)

/-! ### Section 3: Integrality & Modulo-`p` Divisibility for Auxiliary Polynomials -/

private lemma rat_isIntegral_mem_int (r : ℚ) (hr : IsIntegral ℤ r) :
    ∃ m : ℤ, (m : ℚ) = r := by
  rcases hr with ⟨P, hP_monic, hP_eval⟩
  set N := P.natDegree
  let num : ℤ := r.num
  let den : ℕ := r.den
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.pos)
  have hrat : r = (num : ℚ) / (den : ℚ) := (Rat.num_div_den r).symm
  have h0 : (den : ℚ) ^ N * Polynomial.eval₂ (algebraMap ℤ ℚ) r P = 0 := by
    rw [hP_eval, mul_zero]
  have hsum : (num : ℚ) ^ N +
      ∑ k ∈ Finset.range N,
        ((P.coeff k : ℚ) * (num : ℚ) ^ k * (den : ℚ) ^ (N - k)) = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum] at h0
    have hlead : P.coeff N = 1 := hP_monic.leadingCoeff
    rw [hlead, map_one, one_mul] at h0
    have hterm_top : (den : ℚ) ^ N * r ^ N = (num : ℚ) ^ N := by
      rw [hrat, div_pow, mul_div_cancel₀ _ (pow_ne_zero N hden_ne)]
    rw [hterm_top, add_comm] at h0
    convert h0 using 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsplit : (den : ℚ) ^ N = (den : ℚ) ^ (N - k) * (den : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    rw [hrat, div_pow, hsplit, eq_intCast]
    field_simp [hden_ne]
  have hint_eq : (r.num : ℤ) ^ N +
      ∑ k ∈ Finset.range N, P.coeff k * r.num ^ k * (r.den : ℤ) ^ (N - k) = 0 := by
    exact_mod_cast hsum
  have hdvd_sum : (r.den : ℤ) ∣
      ∑ k ∈ Finset.range N, P.coeff k * r.num ^ k * (r.den : ℤ) ^ (N - k) := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : 1 ≤ N - k := by omega
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hdvd_num : (r.den : ℤ) ∣ r.num ^ N := by
    have hneg : r.num ^ N = - ∑ k ∈ Finset.range N, P.coeff k * r.num ^ k * (r.den : ℤ) ^ (N - k) := by
      linarith
    rw [hneg]
    exact dvd_neg.mpr hdvd_sum
  have hdvd_nat : r.den ∣ r.num.natAbs ^ N := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_num
    simpa [Int.natAbs_pow] using h1
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ N) := r.reduced.symm.pow_right N
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  refine ⟨r.num, ?_⟩
  conv_rhs => rw [hrat]
  change (r.num : ℚ) = (r.num : ℚ) / (r.den : ℚ)
  rw [hden1, Nat.cast_one, div_one]

private lemma galois_invariant_isIntegral_mem_int
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [Normal ℚ K]
    (x : K) (hfix : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) (hint : IsIntegral ℤ (x : ℂ)) :
    ∃ m : ℤ, (m : ℂ) = (x : ℂ) := by
  have : IsGalois ℚ K := IsGalois.mk
  have hmem : x ∈ Set.range (algebraMap ℚ K) :=
    (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hfix
  rcases hmem with ⟨r, hr⟩
  have hrc : (r : ℂ) = (x : ℂ) := by
    have h1 := congrArg (fun y : K => (y : ℂ)) hr
    simpa using h1
  have hint_r : IsIntegral ℤ r := by
    rw [← hrc] at hint
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint
  rcases rat_isIntegral_mem_int r hint_r with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [← hrc, ← hm]
  simp

private lemma int_dvd_of_div_isIntegral (a : ℤ) (p : ℕ) (hp : 0 < p)
    (hint : IsIntegral ℤ ((a : ℂ) / (p : ℂ))) : (p : ℤ) ∣ a := by
  have hq : IsIntegral ℤ ((a : ℚ) / (p : ℚ)) := by
    have h1 : (algebraMap ℚ ℂ) ((a : ℚ) / (p : ℚ)) = (a : ℂ) / (p : ℂ) := by
      simp
    rw [← h1] at hint
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint
  rcases rat_isIntegral_mem_int _ hq with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hmul : (m : ℚ) * (p : ℚ) = (a : ℚ) := by
    rw [hm, div_mul_cancel₀ _ hpq]
  exact_mod_cast (by linarith : (a : ℚ) = (p : ℚ) * (m : ℚ))

private lemma isIntegral_eval_of_coeff {P : Polynomial ℂ} (hP : ∀ k, IsIntegral ℤ (P.coeff k))
    {x : ℂ} (hx : IsIntegral ℤ x) : IsIntegral ℤ (P.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsIntegral.sum _ fun k _ => ?_
  exact (hP k).mul (hx.pow k)

private lemma isIntegral_coeff_derivative {P : Polynomial ℂ} (hP : ∀ k, IsIntegral ℤ (P.coeff k)) :
    ∀ k, IsIntegral ℤ ((Polynomial.derivative P).coeff k) := by
  intro k
  rw [Polynomial.coeff_derivative]
  exact (hP (k + 1)).mul (by exact_mod_cast (isIntegral_natCast (R := ℤ) (a := k + 1) : IsIntegral ℤ ((k + 1 : ℕ) : ℂ)))

private lemma isIntegral_coeff_iterate_derivative {P : Polynomial ℂ}
    (hP : ∀ k, IsIntegral ℤ (P.coeff k)) (m : ℕ) :
    ∀ k, IsIntegral ℤ ((Polynomial.derivative^[m] P).coeff k) := by
  induction m with
  | zero => exact hP
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isIntegral_coeff_derivative ih

private lemma isIntegral_coeff_mul {P Q : Polynomial ℂ}
    (hP : ∀ k, IsIntegral ℤ (P.coeff k)) (hQ : ∀ k, IsIntegral ℤ (Q.coeff k)) :
    ∀ k, IsIntegral ℤ ((P * Q).coeff k) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact IsIntegral.sum _ fun x _ => (hP x.1).mul (hQ x.2)

private lemma isIntegral_coeff_pow {P : Polynomial ℂ}
    (hP : ∀ k, IsIntegral ℤ (P.coeff k)) (m : ℕ) :
    ∀ k, IsIntegral ℤ ((P ^ m).coeff k) := by
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | succ m ih =>
    rw [pow_succ]
    exact isIntegral_coeff_mul ih hP

private lemma isIntegral_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ k, IsIntegral ℤ ((f i).coeff k)) :
    ∀ k, IsIntegral ℤ ((∏ i ∈ s, f i).coeff k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isIntegral_coeff_mul
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isIntegral_coeff_X_sub_C {a : ℂ} (ha : IsIntegral ℤ a) :
    ∀ k, IsIntegral ℤ ((Polynomial.X - Polynomial.C a).coeff k) := by
  intro k
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs
  · exact isIntegral_one.sub ha
  · exact isIntegral_one.sub isIntegral_zero
  · exact isIntegral_zero.sub ha
  · exact isIntegral_zero.sub isIntegral_zero

private lemma iterate_derivative_X_sub_C_pow (a : ℂ) (r k : ℕ) :
    (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ r)) =
      Polynomial.C ((Nat.descFactorial r k : ℕ) : ℂ) *
        (Polynomial.X - Polynomial.C a) ^ (r - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    by_cases hkr : k < r
    · have hsub : r - k - 1 = r - (k + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast
      rw [map_mul, ← mul_assoc]
      ring
    · have h0 : r - k = 0 := by omega
      have h0' : r - (k + 1) = 0 := by omega
      have hdf : Nat.descFactorial r (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, h0', hdf]
      simp

private lemma eval_iterate_derivative_X_sub_C_pow (a : ℂ) (r k : ℕ) :
    (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ r)).eval a =
      if k = r then (Nat.factorial r : ℂ) else 0 := by
  rw [iterate_derivative_X_sub_C_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  by_cases hkr : k = r
  · subst hkr
    simp [Nat.descFactorial_self]
  · simp only [hkr, ↓reduceIte]
    by_cases hlt : k < r
    · have hne : r - k ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    · have hdf : Nat.descFactorial r k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hdf]
      simp

private lemma eval_iterate_derivative_comp_mul (Q : Polynomial ℂ) (d : ℂ) (k : ℕ) (x : ℂ) :
    (Polynomial.derivative^[k] (Q.comp (Polynomial.C d * Polynomial.X))).eval x =
      d ^ k * (Polynomial.derivative^[k] Q).eval (d * x) := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hcomp : Polynomial.derivative (Q.comp (Polynomial.C d * Polynomial.X)) =
        Polynomial.C d * (Polynomial.derivative Q).comp (Polynomial.C d * Polynomial.X) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, mul_comm]
    rw [hcomp]
    have hcmul : ∀ (c : ℂ) (R : Polynomial ℂ) (m : ℕ),
        Polynomial.derivative^[m] (Polynomial.C c * R) =
          Polynomial.C c * Polynomial.derivative^[m] R := by
      intro c R m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_C_mul,
          Function.iterate_succ_apply']
    rw [hcmul, Polynomial.eval_mul, Polynomial.eval_C, ih, pow_succ]
    ring

private lemma aux_poly_deriv_div_p_of_ne (p : ℕ) (hp : 0 < p) (d : ℕ)
    (a : ℂ) (ha : IsIntegral ℤ a) (Q : Polynomial ℂ) (hQ : ∀ k, IsIntegral ℤ (Q.coeff k))
    (k : ℕ) :
    IsIntegral ℤ
      (((d : ℂ) ^ k *
        (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ p * Q)).eval a) /
        ((Nat.factorial (p - 1) : ℂ) * (p : ℂ))) := by
  have hfacN : Nat.factorial (p - 1) * p = Nat.factorial p := by
    cases p with
    | zero => omega
    | succ m => simp [Nat.factorial_succ, mul_comm]
  have hfac : (Nat.factorial (p - 1) : ℂ) * (p : ℂ) = (Nat.factorial p : ℂ) := by
    exact_mod_cast hfacN
  rw [hfac, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  have hsum :
      ∑ i ∈ Finset.range k.succ,
        (k.choose i •
          (Polynomial.derivative^[k - i] ((Polynomial.X - Polynomial.C a) ^ p) *
            Polynomial.derivative^[i] Q)).eval a =
      if p ≤ k then
        ((Nat.choose k p : ℕ) : ℂ) * (Nat.factorial p : ℂ) *
          (Polynomial.derivative^[k - p] Q).eval a
      else 0 := by
    simp only [nsmul_eq_mul, Polynomial.eval_mul,
      eval_iterate_derivative_X_sub_C_pow]
    by_cases hpk : p ≤ k
    · simp only [hpk, ↓reduceIte]
      rw [Finset.sum_eq_single (k - p)]
      · have hsub : k - (k - p) = p := Nat.sub_sub_self hpk
        rw [hsub, Nat.choose_symm hpk]
        simp [mul_assoc]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        have hki : k - i ≠ p := by omega
        simp [hki]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hpk, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hki : k - i ≠ p := by omega
      simp [hki]
  rw [hsum]
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte]
    have hpne : (Nat.factorial p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hsimp : (d : ℂ) ^ k *
        (((Nat.choose k p : ℕ) : ℂ) * (Nat.factorial p : ℂ) *
          (Polynomial.derivative^[k - p] Q).eval a) / (Nat.factorial p : ℂ) =
        (d : ℂ) ^ k * ((Nat.choose k p : ℕ) : ℂ) * (Polynomial.derivative^[k - p] Q).eval a := by
      field_simp [hpne]
    rw [hsimp]
    exact (((isIntegral_natCast (R := ℤ) d).pow k).mul (isIntegral_natCast (R := ℤ) _)).mul
      (isIntegral_eval_of_coeff (isIntegral_coeff_iterate_derivative hQ (k - p)) ha)
  · simp only [hpk, ↓reduceIte, mul_zero, zero_div]
    exact isIntegral_zero

private lemma aux_poly_deriv_self_high (p : ℕ) (hp : 0 < p) (d : ℕ)
    (a : ℂ) (ha : IsIntegral ℤ a) (R : Polynomial ℂ) (hR : ∀ k, IsIntegral ℤ (R.coeff k))
    (k : ℕ) (hk : p ≤ k) :
    IsIntegral ℤ
      (((d : ℂ) ^ k *
        (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ (p - 1) * R ^ p)).eval a) /
        ((Nat.factorial (p - 1) : ℂ) * (p : ℂ))) := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  have hsum :
      ∑ i ∈ Finset.range k.succ,
        (k.choose i •
          (Polynomial.derivative^[k - i] ((Polynomial.X - Polynomial.C a) ^ (p - 1)) *
            Polynomial.derivative^[i] (R ^ p))).eval a =
      ((Nat.choose k (p - 1) : ℕ) : ℂ) * (Nat.factorial (p - 1) : ℂ) *
        (Polynomial.derivative^[k - (p - 1)] (R ^ p)).eval a := by
    simp only [nsmul_eq_mul, Polynomial.eval_mul,
      eval_iterate_derivative_X_sub_C_pow]
    rw [Finset.sum_eq_single (k - (p - 1))]
    · have hsub : k - (k - (p - 1)) = p - 1 := Nat.sub_sub_self (by omega)
      rw [hsub, Nat.choose_symm (by omega)]
      simp [mul_assoc]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hki : k - i ≠ p - 1 := by omega
      simp [hki]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum]
  have hs : k - (p - 1) = (k - p) + 1 := by omega
  rw [hs, Function.iterate_succ_apply, Polynomial.derivative_pow]
  have hcmul : ∀ (c : ℂ) (T : Polynomial ℂ) (m : ℕ),
      Polynomial.derivative^[m] (Polynomial.C c * T) =
        Polynomial.C c * Polynomial.derivative^[m] T := by
    intro c T m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']
  rw [mul_assoc (Polynomial.C (p : ℂ)), hcmul, Polynomial.eval_mul, Polynomial.eval_C]
  have hfacne : (Nat.factorial (p - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hsimp :
      (d : ℂ) ^ k * (((Nat.choose k (p - 1) : ℕ) : ℂ) * (Nat.factorial (p - 1) : ℂ) *
        ((p : ℂ) * (Polynomial.derivative^[k - p] (R ^ (p - 1) * Polynomial.derivative R)).eval a)) /
        ((Nat.factorial (p - 1) : ℂ) * (p : ℂ)) =
      (d : ℂ) ^ k * ((Nat.choose k (p - 1) : ℕ) : ℂ) *
        (Polynomial.derivative^[k - p] (R ^ (p - 1) * Polynomial.derivative R)).eval a := by
    field_simp [hfacne, hpne]
  rw [hsimp]
  have hT : ∀ j, IsIntegral ℤ ((R ^ (p - 1) * Polynomial.derivative R).coeff j) :=
    isIntegral_coeff_mul (isIntegral_coeff_pow hR (p - 1)) (isIntegral_coeff_derivative hR)
  exact (((isIntegral_natCast (R := ℤ) d).pow k).mul (isIntegral_natCast (R := ℤ) _)).mul
    (isIntegral_eval_of_coeff (isIntegral_coeff_iterate_derivative hT (k - p)) ha)

private lemma aux_poly_deriv_self_low (p : ℕ) (hp : 0 < p) (d : ℕ)
    (a : ℂ) (R : Polynomial ℂ) (k : ℕ) (hk : k < p) :
    (d : ℂ) ^ k *
      (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ (p - 1) * R ^ p)).eval a =
    if k = p - 1 then
      (Nat.factorial (p - 1) : ℂ) * (d : ℂ) ^ (p - 1) * (R.eval a) ^ p
    else 0 := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  simp only [nsmul_eq_mul, Polynomial.eval_mul,
    eval_iterate_derivative_X_sub_C_pow]
  by_cases hkp : k = p - 1
  · subst hkp
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
        Function.iterate_zero_apply, Polynomial.eval_pow, Polynomial.eval_one]
      ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hki : p - 1 - i ≠ p - 1 := by omega
      simp [hki]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  · simp only [hkp, ↓reduceIte]
    have hlt : k < p - 1 := by omega
    rw [Finset.sum_eq_zero, mul_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    have hki : k - i ≠ p - 1 := by omega
    simp [hki]

/-! ### Section 4: Galois Symmetrization & Effective Lower Bound (Part 2 of `main`) -/

private lemma exists_unique_lex_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℂ) (hf : Set.InjOn f s) :
    ∃ i₀ ∈ s, ∀ i ∈ s, i ≠ i₀ →
      (f i).re < (f i₀).re ∨ ((f i).re = (f i₀).re ∧ (f i).im < (f i₀).im) := by
  let leLex : ℂ → ℂ → Prop := fun z w => z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)
  have htrans : ∀ x y z, leLex x y → leLex y z → leLex x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1r, h1i⟩ <;> rcases h2 with h2 | ⟨h2r, h2i⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2r ▸ h1)
    · exact Or.inl (h1r.symm ▸ h2)
    · exact Or.inr ⟨h1r.trans h2r, le_trans h1i h2i⟩
  have htotal : ∀ x y, leLex x y ∨ leLex y x := by
    intro x y
    rcases lt_trichotomy x.re y.re with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total x.im y.im with hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
    · exact Or.inr (Or.inl h)
  have hex : ∃ i₀ ∈ s, ∀ i ∈ s, leLex (f i) (f i₀) := by
    classical
    induction s using Finset.induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a t ha ih =>
      by_cases ht : t.Nonempty
      · rcases ih ht (hf.mono (Finset.subset_insert a t)) with ⟨i₀, hi₀, hmax⟩
        rcases htotal (f a) (f i₀) with hle | hle
        · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hit
          · exact hle
          · exact hmax i hit
        · refine ⟨a, Finset.mem_insert_self a t, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hit
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact htrans _ _ _ (hmax i hit) hle
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        refine ⟨a, Finset.mem_singleton_self a, fun i hi => ?_⟩
        rw [Finset.mem_singleton.mp hi]
        exact Or.inr ⟨rfl, le_rfl⟩
  rcases hex with ⟨i₀, hi₀, hmax⟩
  refine ⟨i₀, hi₀, fun i hi hne => ?_⟩
  rcases hmax i hi with hlt | ⟨hre, him⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨hre, lt_of_le_of_ne him ?_⟩
    intro him_eq
    exact hne (hf hi hi₀ (Complex.ext hre him_eq))

private lemma hermite_hilbert_symm_lower_bound
    (n : ℕ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [Normal ℚ K]
    (d q : ℕ) (A B : ℝ) (hn : 0 < n) (hd : 0 < d) (hq : 0 < q) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (S' : Finset K) (c : K → K)
    (hS'_ne : S'.Nonempty)
    (hc_ne : ∀ γ ∈ S', c γ ≠ 0)
    (hc_equiv : ∀ (ρ : K ≃ₐ[ℚ] K) (γ : K), c (ρ γ) = ρ (c γ))
    (hS'_inv : ∀ (ρ : K ≃ₐ[ℚ] K) (γ : K), γ ∈ S' ↔ ρ γ ∈ S')
    (hm_le : S'.card ≤ n ^ Module.finrank ℚ K)
    (hγ_int : ∀ γ ∈ S', IsIntegral ℤ ((d : ℂ) * (γ : ℂ)))
    (hc_int : ∀ γ ∈ S', IsIntegral ℤ (((q : ℂ) ^ Module.finrank ℚ K) * ((c γ : K) : ℂ)))
    (hγ_bd : ∀ γ ∈ S', ‖(γ : ℂ)‖ ≤ (Module.finrank ℚ K : ℝ) * A)
    (hc_bd : ∀ γ ∈ S', ‖((q : ℂ) ^ Module.finrank ℚ K) * ((c γ : K) : ℂ)‖ ≤
      ((n : ℝ) * (q : ℝ) * B) ^ Module.finrank ℚ K) :
    (1 / 2 : ℝ) ≤
      ((q : ℝ) ^ Module.finrank ℚ K *
        (Nat.factorial (2 * n ^ Module.finrank ℚ K *
          effectiveLWPrimeThreshold n (Module.finrank ℚ K) d q A B) : ℝ) *
        ((2 * (d : ℝ) * (Module.finrank ℚ K : ℝ) * A) ^ (n ^ Module.finrank ℚ K)) ^
          (2 * effectiveLWPrimeThreshold n (Module.finrank ℚ K) d q A B)) *
        ‖∑ γ ∈ S', ((c γ : K) : ℂ) * Complex.exp ((γ : K) : ℂ)‖ := by
  classical
  set D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  set M₀ : ℕ := n ^ D
  have hm_pos : 0 < S'.card := Finset.Nonempty.card_pos hS'_ne
  set Pprod : ℂ := ∑ γ ∈ S', ((c γ : K) : ℂ) * Complex.exp ((γ : K) : ℂ)
  have hPprod_expand : Pprod = ∑ γ ∈ S', ((c γ : K) : ℂ) * Complex.exp ((γ : K) : ℂ) := rfl
  -- Norms of N_c and Δ (Galois-invariant nonzero rational integers!)
  let NcK : K := ∏ γ ∈ S', ((q : K) ^ D * c γ)
  let ΔK : K := ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : K) * γ - (d : K) * δ)
  have hNc_fix : ∀ ρ : K ≃ₐ[ℚ] K, ρ NcK = NcK := by
    intro ρ
    simp only [NcK, map_prod, map_mul, map_pow, map_natCast]
    refine Finset.prod_bij (fun γ _ => ρ γ) ?_ ?_ ?_ ?_
    · intro γ hγ; exact (hS'_inv ρ γ).mp hγ
    · intro γ₁ _ γ₂ _ h; exact ρ.injective h
    · intro γ hγ
      exact ⟨ρ.symm γ, (hS'_inv ρ (ρ.symm γ)).mpr (by simpa using hγ), by simp⟩
    · intro γ _; rw [hc_equiv]
  have hΔ_fix : ∀ ρ : K ≃ₐ[ℚ] K, ρ ΔK = ΔK := by
    intro ρ
    simp only [ΔK, map_prod, map_sub, map_mul, map_natCast]
    refine Finset.prod_bij (fun γ _ => ρ γ) ?_ ?_ ?_ ?_
    · intro γ hγ; exact (hS'_inv ρ γ).mp hγ
    · intro γ₁ _ γ₂ _ h; exact ρ.injective h
    · intro γ hγ
      exact ⟨ρ.symm γ, (hS'_inv ρ (ρ.symm γ)).mpr (by simpa using hγ), by simp⟩
    · intro γ _
      refine Finset.prod_bij (fun δ _ => ρ δ) ?_ ?_ ?_ ?_
      · intro δ hδ
        rw [Finset.mem_erase] at hδ ⊢
        exact ⟨fun h => hδ.1 (ρ.injective h), (hS'_inv ρ δ).mp hδ.2⟩
      · intro δ₁ _ δ₂ _ h; exact ρ.injective h
      · intro δ hδ
        rw [Finset.mem_erase] at hδ
        refine ⟨ρ.symm δ, Finset.mem_erase.mpr ⟨fun h => hδ.1 (by
          have := congrArg ρ h; simpa using this),
          (hS'_inv ρ (ρ.symm δ)).mpr (by simpa using hδ.2)⟩, by simp⟩
      · intro δ _; rfl
  have hNc_int : IsIntegral ℤ (NcK : ℂ) := by
    have hcoe : (NcK : ℂ) = ∏ γ ∈ S', ((q : ℂ) ^ D * (c γ : ℂ)) := by
      simp [NcK]
    rw [hcoe]
    exact IsIntegral.prod _ fun γ hγ => hc_int γ hγ
  have hΔ_int : IsIntegral ℤ (ΔK : ℂ) := by
    have hcoe : (ΔK : ℂ) = ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) := by
      simp [ΔK]
    rw [hcoe]
    refine IsIntegral.prod _ fun γ hγ => IsIntegral.prod _ fun δ hδ => ?_
    exact (hγ_int γ hγ).sub (hγ_int δ (Finset.mem_of_mem_erase hδ))
  rcases galois_invariant_isIntegral_mem_int K NcK hNc_fix hNc_int with ⟨NcZ, hNcZ⟩
  rcases galois_invariant_isIntegral_mem_int K ΔK hΔ_fix hΔ_int with ⟨ΔZ, hΔZ⟩
  have hNcZ_ne : NcZ ≠ 0 := by
    intro h0
    have hK0 : NcK = 0 := Subtype.ext (by rw [← hNcZ, h0, Int.cast_zero]; rfl)
    have hne : NcK ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ hγ =>
      mul_ne_zero (pow_ne_zero D (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)))
        (hc_ne γ hγ)
    exact hne hK0
  have hΔZ_ne : ΔZ ≠ 0 := by
    intro h0
    have hK0 : ΔK = 0 := Subtype.ext (by rw [← hΔZ, h0, Int.cast_zero]; rfl)
    have hne : ΔK ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ _ =>
      Finset.prod_ne_zero_iff.mpr fun δ hδ => by
        rw [← mul_sub]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hδ).symm)
    exact hne hK0
  have h2dDA_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) * (D : ℝ) * A := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h1 : (1 : ℝ) ≤ (d : ℝ) * (D : ℝ) := one_le_mul_of_one_le_of_one_le hd1 hD1
    nlinarith
  have hnqB_ge1 : (1 : ℝ) ≤ (n : ℝ) * (q : ℝ) * B := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (q : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hq1
    nlinarith
  have hNcZ_abs : (|NcZ| : ℝ) ≤ ((n : ℝ) * (q : ℝ) * B) ^ (D * M₀) := by
    have hnorm : (|NcZ| : ℝ) = ‖(NcK : ℂ)‖ := by
      rw [← hNcZ, Complex.norm_intCast]
    rw [hnorm]
    have hcoe : (NcK : ℂ) = ∏ γ ∈ S', ((q : ℂ) ^ D * (c γ : ℂ)) := by simp [NcK]
    rw [hcoe, norm_prod]
    calc
      ∏ γ ∈ S', ‖(q : ℂ) ^ D * (c γ : ℂ)‖
          ≤ ∏ _γ ∈ S', ((n : ℝ) * (q : ℝ) * B) ^ D :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun γ hγ => hc_bd γ hγ)
      _ = (((n : ℝ) * (q : ℝ) * B) ^ D) ^ S'.card := by simp
      _ ≤ (((n : ℝ) * (q : ℝ) * B) ^ D) ^ M₀ :=
        pow_le_pow_right₀ (one_le_pow₀ hnqB_ge1) hm_le
      _ = ((n : ℝ) * (q : ℝ) * B) ^ (D * M₀) := by rw [← pow_mul]
  have hΔZ_abs : (|ΔZ| : ℝ) ≤ (2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ ^ 2) := by
    have hnorm : (|ΔZ| : ℝ) = ‖(ΔK : ℂ)‖ := by
      rw [← hΔZ, Complex.norm_intCast]
    rw [hnorm]
    have hcoe : (ΔK : ℂ) = ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) := by
      simp [ΔK]
    rw [hcoe, norm_prod]
    simp_rw [norm_prod]
    have hpair : ∀ γ ∈ S', ∀ δ ∈ S'.erase γ,
        ‖(d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)‖ ≤ 2 * (d : ℝ) * (D : ℝ) * A := by
      intro γ hγ δ hδ
      calc
        ‖(d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)‖
            ≤ ‖(d : ℂ) * (γ : ℂ)‖ + ‖(d : ℂ) * (δ : ℂ)‖ := norm_sub_le _ _
        _ = (d : ℝ) * ‖(γ : ℂ)‖ + (d : ℝ) * ‖(δ : ℂ)‖ := by
          simp
        _ ≤ (d : ℝ) * ((D : ℝ) * A) + (d : ℝ) * ((D : ℝ) * A) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hγ_bd γ hγ) (Nat.cast_nonneg d))
            (mul_le_mul_of_nonneg_left (hγ_bd δ (Finset.mem_of_mem_erase hδ)) (Nat.cast_nonneg d))
        _ = 2 * (d : ℝ) * (D : ℝ) * A := by ring
    calc
      ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ‖(d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)‖
          ≤ ∏ γ ∈ S', ∏ _δ ∈ S'.erase γ, (2 * (d : ℝ) * (D : ℝ) * A) :=
        Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (fun γ hγ => Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun δ hδ => hpair γ hγ δ hδ))
      _ = ∏ γ ∈ S', (2 * (d : ℝ) * (D : ℝ) * A) ^ (S'.erase γ).card := by simp
      _ ≤ ∏ _γ ∈ S', (2 * (d : ℝ) * (D : ℝ) * A) ^ M₀ := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun γ _ => ?_
        exact pow_le_pow_right₀ h2dDA_ge1 (le_trans (Finset.card_erase_le) hm_le)
      _ = ((2 * (d : ℝ) * (D : ℝ) * A) ^ M₀) ^ S'.card := by simp
      _ ≤ ((2 * (d : ℝ) * (D : ℝ) * A) ^ M₀) ^ M₀ :=
        pow_le_pow_right₀ (one_le_pow₀ h2dDA_ge1) hm_le
      _ = (2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ ^ 2) := by rw [← pow_mul, sq]
  -- Choose prime p ∈ (P₀, 2 P₀] via Bertrand's postulate
  set R₀ : ℝ := (2 * (d : ℝ) * (D : ℝ) * A) ^ M₀
  set C₀ : ℝ :=
    (M₀ : ℝ) * (((n : ℝ) * (q : ℝ) * B) ^ D) * ((D : ℝ) * A) * Real.exp ((D : ℝ) * A)
  set P₀ : ℕ := effectiveLWPrimeThreshold n D d q A B
  have hP₀_pos : 0 < P₀ := effectiveLWPrimeThreshold_pos n D d q A B hd
  rcases Nat.exists_prime_lt_and_le_two_mul P₀ (Nat.ne_of_gt hP₀_pos) with ⟨p, hp_prime, hP₀_lt_p, hp_le_2P₀⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hd_lt_p : d < p := lt_of_le_of_lt (le_max_left _ _) hP₀_lt_p
  have hNc_lt_p : |NcZ| < (p : ℤ) := by
    have h1 : Nat.ceil (((n : ℝ) * (q : ℝ) * B) ^ (D * M₀)) < p :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hP₀_lt_p
    have h2 : (|NcZ| : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt (le_trans hNcZ_abs (Nat.le_ceil _)) (Nat.cast_lt.mpr h1)
    exact_mod_cast h2
  have hΔ_lt_p : |ΔZ| < (p : ℤ) := by
    have h1 : Nat.ceil ((2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ ^ 2)) < p :=
      lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP₀_lt_p
    have h2 : (|ΔZ| : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt (le_trans hΔZ_abs (Nat.le_ceil _)) (Nat.cast_lt.mpr h1)
    exact_mod_cast h2
  have hp_tail : 1 + 4 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀) ≤ p := by
    have h1 : 1 + 4 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀) ≤ P₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  -- Define auxiliary polynomials P_γ(X) and f_γ(X) = (1 / (p-1)!) P_γ(X)
  let Ptilde : K → Polynomial ℂ := fun γ =>
    (Polynomial.X - Polynomial.C ((d : ℂ) * (γ : ℂ))) ^ (p - 1) *
      ∏ δ ∈ S'.erase γ, (Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p
  let Ppoly : K → Polynomial ℂ := fun γ => (Ptilde γ).comp (Polynomial.C (d : ℂ) * Polynomial.X)
  let fpoly : K → Polynomial ℂ := fun γ =>
    Polynomial.C (((Nat.factorial (p - 1) : ℂ))⁻¹) * Ppoly γ
  -- Also define the algebraic version over K for Galois invariance of J
  let PpolyK : K → Polynomial K := fun γ =>
    (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * γ)) ^ (p - 1) *
      ∏ δ ∈ S'.erase γ, (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) ^ p
  let fpolyK : K → Polynomial K := fun γ =>
    Polynomial.C (((Nat.factorial (p - 1) : K))⁻¹) * PpolyK γ
  let JtermK : K → K := fun γ =>
    ∑ η ∈ S', ((q : K) ^ D * c η) *
      ∑ k ∈ Finset.range ((fpolyK γ).natDegree + 1),
        (Polynomial.derivative^[k] (fpolyK γ)).eval η
  let JK : K := ∏ γ ∈ S', JtermK γ
  have hPpoly_eq_map : ∀ γ ∈ S', Ppoly γ = (PpolyK γ).map (algebraMap K ℂ) := by
    intro γ _
    simp only [Ppoly, Ptilde, PpolyK, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.prod_comp,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_prod]
    simp
  have hfpoly_eq_map : ∀ γ ∈ S', fpoly γ = (fpolyK γ).map (algebraMap K ℂ) := by
    intro γ hγ
    simp only [fpoly, fpolyK, Polynomial.map_mul, Polynomial.map_C, hPpoly_eq_map γ hγ]
    simp
  have hfpoly_deg : ∀ γ ∈ S', (fpoly γ).natDegree = (fpolyK γ).natDegree := by
    intro γ hγ
    rw [hfpoly_eq_map γ hγ, Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective]
  have hJtermK_coe : ∀ γ ∈ S',
      ((JtermK γ : K) : ℂ) = ∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) * polyDerivSum (fpoly γ) (η : ℂ) := by
    intro γ hγ
    have hcoe : ((JtermK γ : K) : ℂ) =
        ∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) *
          ∑ k ∈ Finset.range ((fpolyK γ).natDegree + 1),
            (((Polynomial.derivative^[k] (fpolyK γ)).eval η : K) : ℂ) := by
      simp [JtermK]
    rw [hcoe]
    simp only [polyDerivSum, hfpoly_deg γ hγ]
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmap_deriv : ∀ (Q : Polynomial K) (m : ℕ),
        Polynomial.derivative^[m] (Q.map (algebraMap K ℂ)) =
          (Polynomial.derivative^[m] Q).map (algebraMap K ℂ) := by
      intro Q m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_map,
          Function.iterate_succ_apply']
    rw [hfpoly_eq_map γ hγ, hmap_deriv]
    exact (Polynomial.eval_map_apply (algebraMap K ℂ) η).symm
  -- Galois invariance of JK
  have hJK_fix : ∀ ρ : K ≃ₐ[ℚ] K, ρ JK = JK := by
    intro ρ
    have hmap_poly : ∀ γ ∈ S', (fpolyK γ).map ρ.toRingHom = fpolyK (ρ γ) := by
      intro γ _
      have hlin_map : ∀ δ : K,
          ((Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) : Polynomial K).map
            ρ.toRingHom =
          Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * ρ δ) := by
        intro δ
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          map_mul, map_natCast, Polynomial.map_natCast]
        rfl
      have hprod_map :
          (∏ δ ∈ S'.erase γ,
            (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) ^ p).map ρ.toRingHom =
          ∏ δ ∈ S'.erase (ρ γ),
            (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) ^ p := by
        rw [Polynomial.map_prod]
        refine Finset.prod_bij (fun δ _ => ρ δ) ?_ ?_ ?_ ?_
        · intro δ hδ
          rw [Finset.mem_erase] at hδ ⊢
          exact ⟨fun h => hδ.1 (ρ.injective h), (hS'_inv ρ δ).mp hδ.2⟩
        · intro δ₁ _ δ₂ _ h; exact ρ.injective h
        · intro δ hδ
          rw [Finset.mem_erase] at hδ
          refine ⟨ρ.symm δ, Finset.mem_erase.mpr ⟨fun h => hδ.1 (by
            have := congrArg ρ h; simpa using this),
            (hS'_inv ρ (ρ.symm δ)).mpr (by simpa using hδ.2)⟩, by simp⟩
        · intro δ _
          rw [Polynomial.map_pow, hlin_map]
      change (Polynomial.C ((Nat.factorial (p - 1) : K)⁻¹) *
        ((Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * γ)) ^ (p - 1) *
          ∏ δ ∈ S'.erase γ,
            (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) ^ p)).map
          ρ.toRingHom =
        Polynomial.C ((Nat.factorial (p - 1) : K)⁻¹) *
          ((Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * ρ γ)) ^ (p - 1) *
            ∏ δ ∈ S'.erase (ρ γ),
              (Polynomial.C (d : K) * Polynomial.X - Polynomial.C ((d : K) * δ)) ^ p)
      rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_natCast, Polynomial.map_mul,
        Polynomial.map_pow, hlin_map, hprod_map]
    have hJterm_equiv : ∀ γ ∈ S', ρ (JtermK γ) = JtermK (ρ γ) := by
      intro γ hγ
      simp only [JtermK, map_sum, map_mul, map_pow, map_natCast]
      refine Finset.sum_bij (fun η _ => ρ η) ?_ ?_ ?_ ?_
      · intro η hη; exact (hS'_inv ρ η).mp hη
      · intro η₁ _ η₂ _ h; exact ρ.injective h
      · intro η hη
        exact ⟨ρ.symm η, (hS'_inv ρ (ρ.symm η)).mpr (by simpa using hη), by simp⟩
      · intro η _
        rw [hc_equiv]
        refine congrArg (fun x => (q : K) ^ D * ρ (c η) * x) ?_
        have hdeg_eq : (fpolyK γ).natDegree = (fpolyK (ρ γ)).natDegree := by
          rw [← hmap_poly γ hγ, Polynomial.natDegree_map_eq_of_injective ρ.injective]
        rw [hdeg_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmd : ∀ (Q : Polynomial K) (m : ℕ),
            (Polynomial.derivative^[m] Q).map ρ.toRingHom =
              Polynomial.derivative^[m] (Q.map ρ.toRingHom) := by
          intro Q m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ← Polynomial.derivative_map, ihm]
        rw [← hmap_poly γ hγ, ← hmd, Polynomial.eval_map]
        have hev := Polynomial.hom_eval₂ (Polynomial.derivative^[k] (fpolyK γ))
          (RingHom.id K) ρ.toRingHom η
        rw [RingHom.comp_id] at hev
        exact hev
    simp only [JK, map_prod]
    refine Finset.prod_bij (fun γ _ => ρ γ) ?_ ?_ ?_ ?_
    · intro γ hγ; exact (hS'_inv ρ γ).mp hγ
    · intro γ₁ _ γ₂ _ h; exact ρ.injective h
    · intro γ hγ
      exact ⟨ρ.symm γ, (hS'_inv ρ (ρ.symm γ)).mpr (by simpa using hγ), by simp⟩
    · intro γ hγ; exact hJterm_equiv γ hγ
  -- Congruence of JtermK γ modulo p * O_K
  let leadTerm : K → ℂ := fun γ =>
    ((q : ℂ) ^ D * (c γ : ℂ)) * ((d : ℂ) ^ (p - 1) *
      ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p)
  have hJterm_cong : ∀ γ ∈ S',
      IsIntegral ℤ ((((JtermK γ : K) : ℂ) - leadTerm γ) / (p : ℂ)) := by
    intro γ hγ
    rw [hJtermK_coe γ hγ]
    have hcmul_deriv : ∀ (c0 : ℂ) (T : Polynomial ℂ) (k : ℕ),
        Polynomial.derivative^[k] (Polynomial.C c0 * T) =
          Polynomial.C c0 * Polynomial.derivative^[k] T := by
      intro c0 T k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_C_mul,
          Function.iterate_succ_apply']
    have hsplit : (∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) * polyDerivSum (fpoly γ) (η : ℂ)) - leadTerm γ =
        ∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) *
          (polyDerivSum (fpoly γ) (η : ℂ) -
            if η = γ then (d : ℂ) ^ (p - 1) *
              ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', hγ,
        ↓reduceIte, leadTerm]
    rw [hsplit, Finset.sum_div]
    refine IsIntegral.sum _ fun η hη => ?_
    rw [mul_div_assoc]
    refine (hc_int η hη).mul ?_
    -- Compute polyDerivSum (fpoly γ) η
    have hdeg_ge : p - 1 ≤ (fpoly γ).natDegree := by
      have hPtilde_monic : (Ptilde γ).Monic := by
        refine (Polynomial.monic_X_sub_C _).pow (p - 1) |>.mul ?_
        exact Polynomial.monic_prod_of_monic _ _ fun δ _ => (Polynomial.monic_X_sub_C _).pow p
      have hPtilde_deg : (Ptilde γ).natDegree = S'.card * p - 1 := by
        have h1 : ((Polynomial.X - Polynomial.C ((d : ℂ) * (γ : ℂ))) ^ (p - 1)).natDegree = p - 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have h2 : (∏ δ ∈ S'.erase γ, (Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p).natDegree =
            (S'.erase γ).card * p := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun δ _ => (Polynomial.monic_X_sub_C _).pow p)]
          have hsum_deg : ∑ δ ∈ S'.erase γ,
              ((Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p).natDegree =
              ∑ _δ ∈ S'.erase γ, p :=
            Finset.sum_congr rfl fun δ _ => by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          rw [hsum_deg]
          simp
        rw [Polynomial.natDegree_mul
          ((Polynomial.monic_X_sub_C _).pow (p - 1)).ne_zero
          (Polynomial.monic_prod_of_monic _ _ fun δ _ => (Polynomial.monic_X_sub_C _).pow p).ne_zero,
          h1, h2, Finset.card_erase_of_mem hγ]
        have : S'.card = (S'.card - 1) + 1 := by omega
        calc
          p - 1 + (S'.card - 1) * p = (S'.card - 1) * p + p - 1 := by omega
          _ = ((S'.card - 1) + 1) * p - 1 := by rw [add_mul, one_mul]
          _ = S'.card * p - 1 := by rw [← this]
      have hPpoly_deg : (Ppoly γ).natDegree = (Ptilde γ).natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)),
          mul_one]
      have hf_deg : (fpoly γ).natDegree = (Ppoly γ).natDegree := by
        rw [Polynomial.natDegree_C_mul]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [hf_deg, hPpoly_deg, hPtilde_deg]
      have h1 : 1 * p ≤ S'.card * p := Nat.mul_le_mul_right p hm_pos
      omega
    by_cases hηγ : η = γ
    · subst hηγ
      simp only [↓reduceIte]
      let R : Polynomial ℂ := ∏ δ ∈ S'.erase η, (Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ)))
      have hR_int : ∀ k, IsIntegral ℤ (R.coeff k) :=
        isIntegral_coeff_prod _ _ fun δ hδ =>
          isIntegral_coeff_X_sub_C (hγ_int δ (Finset.mem_of_mem_erase hδ))
      have hPtilde_eq : Ptilde η = (Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ (p - 1) * R ^ p := by
        simp [Ptilde, R, Finset.prod_pow]
      have hR_eval : (R.eval ((d : ℂ) * (η : ℂ))) ^ p =
          ∏ δ ∈ S'.erase η, ((d : ℂ) * (η : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p := by
        simp [R, Polynomial.eval_prod, Finset.prod_pow]
      have hsub_sum : polyDerivSum (fpoly η) (η : ℂ) -
          (d : ℂ) ^ (p - 1) * ∏ δ ∈ S'.erase η, ((d : ℂ) * (η : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p =
          ∑ k ∈ (Finset.range ((fpoly η).natDegree + 1)).filter (fun k => p ≤ k),
            (Polynomial.derivative^[k] (fpoly η)).eval (η : ℂ) := by
        unfold polyDerivSum
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((fpoly η).natDegree + 1)) (fun k => p ≤ k)]
        have hlow : ∑ k ∈ (Finset.range ((fpoly η).natDegree + 1)).filter (fun k => ¬ p ≤ k),
            (Polynomial.derivative^[k] (fpoly η)).eval (η : ℂ) =
            (d : ℂ) ^ (p - 1) * ∏ δ ∈ S'.erase η, ((d : ℂ) * (η : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p := by
          rw [Finset.sum_eq_single (p - 1)]
          · simp only [fpoly, Ppoly, hcmul_deriv, Polynomial.eval_mul, Polynomial.eval_C,
              eval_iterate_derivative_comp_mul, hPtilde_eq]
            rw [aux_poly_deriv_self_low p hp_pos d ((d : ℂ) * (η : ℂ)) R (p - 1) (by omega)]
            simp only [↓reduceIte, hR_eval]
            have hfacne : (Nat.factorial (p - 1) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
            field_simp [hfacne]
          · intro k hk hkne
            have hkp : k < p := by
              have := (Finset.mem_filter.mp hk).2
              omega
            simp only [fpoly, Ppoly, hcmul_deriv, Polynomial.eval_mul, Polynomial.eval_C,
              eval_iterate_derivative_comp_mul, hPtilde_eq]
            rw [aux_poly_deriv_self_low p hp_pos d ((d : ℂ) * (η : ℂ)) R k hkp]
            simp [hkne]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩) hnot
        rw [hlow]
        ring
      rw [hsub_sum, Finset.sum_div]
      refine IsIntegral.sum _ fun k hk => ?_
      have hkp : p ≤ k := (Finset.mem_filter.mp hk).2
      simp only [fpoly, Ppoly, hcmul_deriv, Polynomial.eval_mul, Polynomial.eval_C,
        eval_iterate_derivative_comp_mul, hPtilde_eq]
      have hdiv_eq :
          ((Nat.factorial (p - 1) : ℂ)⁻¹ *
            ((d : ℂ) ^ k *
              (Polynomial.derivative^[k]
                ((Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ (p - 1) * R ^ p)).eval
                ((d : ℂ) * (η : ℂ)))) / (p : ℂ) =
          ((d : ℂ) ^ k *
            (Polynomial.derivative^[k]
              ((Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ (p - 1) * R ^ p)).eval
              ((d : ℂ) * (η : ℂ))) / ((Nat.factorial (p - 1) : ℂ) * (p : ℂ)) := by
        rw [inv_mul_eq_div, div_div]
      rw [hdiv_eq]
      exact aux_poly_deriv_self_high p hp_pos d ((d : ℂ) * (η : ℂ)) (hγ_int η hη) R hR_int k hkp
    · simp only [hηγ, ↓reduceIte, sub_zero]
      have hη_in : η ∈ S'.erase γ := Finset.mem_erase.mpr ⟨hηγ, hη⟩
      let Q : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C ((d : ℂ) * (γ : ℂ))) ^ (p - 1) *
          ∏ δ ∈ (S'.erase γ).erase η, (Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p
      have hQ_int : ∀ k, IsIntegral ℤ (Q.coeff k) :=
        isIntegral_coeff_mul
          (isIntegral_coeff_pow (isIntegral_coeff_X_sub_C (hγ_int γ hγ)) (p - 1))
          (isIntegral_coeff_prod _ _ fun δ hδ =>
            isIntegral_coeff_pow
              (isIntegral_coeff_X_sub_C (hγ_int δ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hδ)))) p)
      have hPtilde_eq : Ptilde γ = (Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ p * Q := by
        simp only [Ptilde, Q]
        rw [← Finset.mul_prod_erase (S'.erase γ)
          (fun δ => (Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p) hη_in]
        ring
      unfold polyDerivSum
      rw [Finset.sum_div]
      refine IsIntegral.sum _ fun k _ => ?_
      simp only [fpoly, Ppoly, hcmul_deriv, Polynomial.eval_mul, Polynomial.eval_C,
        eval_iterate_derivative_comp_mul, hPtilde_eq]
      have hdiv_eq :
          ((Nat.factorial (p - 1) : ℂ)⁻¹ *
            ((d : ℂ) ^ k *
              (Polynomial.derivative^[k]
                ((Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ p * Q)).eval
                ((d : ℂ) * (η : ℂ)))) / (p : ℂ) =
          ((d : ℂ) ^ k *
            (Polynomial.derivative^[k]
              ((Polynomial.X - Polynomial.C ((d : ℂ) * (η : ℂ))) ^ p * Q)).eval
              ((d : ℂ) * (η : ℂ))) / ((Nat.factorial (p - 1) : ℂ) * (p : ℂ)) := by
        rw [inv_mul_eq_div, div_div]
      rw [hdiv_eq]
      exact aux_poly_deriv_div_p_of_ne p hp_pos d ((d : ℂ) * (η : ℂ)) (hγ_int η hη) Q hQ_int k
  have hlead_int : ∀ γ ∈ S', IsIntegral ℤ (leadTerm γ) := by
    intro γ hγ
    refine (hc_int γ hγ).mul (((isIntegral_natCast (R := ℤ) d).pow (p - 1)).mul ?_)
    exact IsIntegral.prod _ fun δ hδ =>
      ((hγ_int γ hγ).sub (hγ_int δ (Finset.mem_of_mem_erase hδ))).pow p
  have hJterm_int : ∀ γ ∈ S', IsIntegral ℤ ((JtermK γ : K) : ℂ) := by
    intro γ hγ
    have h1 : ((JtermK γ : K) : ℂ) =
        (p : ℂ) * ((((JtermK γ : K) : ℂ) - leadTerm γ) / (p : ℂ)) + leadTerm γ := by
      have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
      field_simp [hpne]
      ring
    rw [h1]
    exact ((isIntegral_natCast (R := ℤ) p).mul (hJterm_cong γ hγ)).add (hlead_int γ hγ)
  have hJK_int : IsIntegral ℤ (JK : ℂ) := by
    simp only [JK, SubmonoidClass.coe_finsetProd]
    exact IsIntegral.prod _ fun γ hγ => hJterm_int γ hγ
  rcases galois_invariant_isIntegral_mem_int K JK hJK_fix hJK_int with ⟨JZ, hJZ⟩
  -- Show (JK - ∏ leadTerm) / p is integral over ℤ, hence p ∣ (JZ - NcZ * d^{m(p-1)} * ΔZ^p)
  have hprod_cong : IsIntegral ℤ
      (((JK : ℂ) - ∏ γ ∈ S', leadTerm γ) / (p : ℂ)) := by
    have hprod_sub : ∀ (s : Finset K) (u v : K → ℂ),
        (∀ x ∈ s, IsIntegral ℤ (u x)) →
        (∀ x ∈ s, IsIntegral ℤ (v x)) →
        (∀ x ∈ s, IsIntegral ℤ ((u x - v x) / (p : ℂ))) →
        IsIntegral ℤ (((∏ x ∈ s, u x) - (∏ x ∈ s, v x)) / (p : ℂ)) := by
      intro s u v hu hv hdiff
      induction s using Finset.induction with
      | empty => simp [isIntegral_zero]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hdecomp : (u a * ∏ x ∈ t, u x - v a * ∏ x ∈ t, v x) / (p : ℂ) =
            ((u a - v a) / (p : ℂ)) * (∏ x ∈ t, u x) +
              v a * (((∏ x ∈ t, u x) - (∏ x ∈ t, v x)) / (p : ℂ)) := by ring
        rw [hdecomp]
        refine ((hdiff a (Finset.mem_insert_self a t)).mul
          (IsIntegral.prod _ fun x hx => hu x (Finset.mem_insert_of_mem hx))).add ?_
        exact (hv a (Finset.mem_insert_self a t)).mul
          (ih (fun x hx => hu x (Finset.mem_insert_of_mem hx))
            (fun x hx => hv x (Finset.mem_insert_of_mem hx))
            (fun x hx => hdiff x (Finset.mem_insert_of_mem hx)))
    simpa only [JK, SubmonoidClass.coe_finsetProd] using
      hprod_sub S' (fun γ => ((JtermK γ : K) : ℂ)) leadTerm hJterm_int hlead_int hJterm_cong
  have hprod_lead_eq : ∏ γ ∈ S', leadTerm γ =
      ((NcZ * (d : ℤ) ^ (S'.card * (p - 1)) * ΔZ ^ p : ℤ) : ℂ) := by
    have h1 : ∏ γ ∈ S', ((q : ℂ) ^ D * (c γ : ℂ)) = (NcZ : ℂ) := by
      rw [hNcZ]
      simp [NcK]
    have h2 : ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) = (ΔZ : ℂ) := by
      rw [hΔZ]
      simp [ΔK]
    simp only [leadTerm]
    rw [Finset.prod_mul_distrib, h1, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    have h3 : ∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ)) ^ p =
        (∏ γ ∈ S', ∏ δ ∈ S'.erase γ, ((d : ℂ) * (γ : ℂ) - (d : ℂ) * (δ : ℂ))) ^ p := by
      simp_rw [← Finset.prod_pow]
    rw [h3, h2]
    push_cast
    ring
  have hdvd : (p : ℤ) ∣ (JZ - NcZ * (d : ℤ) ^ (S'.card * (p - 1)) * ΔZ ^ p) := by
    apply int_dvd_of_div_isIntegral _ p hp_pos
    simpa only [Int.cast_sub, hJZ, ← hprod_lead_eq] using hprod_cong
  have hJZ_ne : JZ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, dvd_neg] at hdvd
    have hdvdN : p ∣ NcZ.natAbs * d ^ (S'.card * (p - 1)) * ΔZ.natAbs ^ p := by
      have h := Int.ofNat_dvd_left.mp hdvd
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
    have hndvd_Nc : ¬ p ∣ NcZ.natAbs := by
      intro hd1
      have hle : p ≤ NcZ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hNcZ_ne) hd1
      have habs : (NcZ.natAbs : ℤ) = |NcZ| := Int.natCast_natAbs NcZ
      omega
    have hndvd_d : ¬ p ∣ d := by
      intro hd1
      have hle : p ≤ d := Nat.le_of_dvd hd hd1
      omega
    have hndvd_Δ : ¬ p ∣ ΔZ.natAbs := by
      intro hd1
      have hle : p ≤ ΔZ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔZ_ne) hd1
      have habs : (ΔZ.natAbs : ℤ) = |ΔZ| := Int.natCast_natAbs ΔZ
      omega
    rcases hp_prime.dvd_mul.mp hdvdN with h1 | h2
    · rcases hp_prime.dvd_mul.mp h1 with h1a | h1b
      · exact hndvd_Nc h1a
      · exact hndvd_d (hp_prime.dvd_of_dvd_pow h1b)
    · exact hndvd_Δ (hp_prime.dvd_of_dvd_pow h2)
  have hJK_norm_ge1 : (1 : ℝ) ≤ ‖(JK : ℂ)‖ := by
    rw [← hJZ, Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |JZ| := Int.one_le_abs hJZ_ne
    exact_mod_cast h1
  -- Therefore some γ₀ ∈ S' has ‖JtermK γ₀‖ ≥ 1
  have hex_ge1 : ∃ γ₀ ∈ S', (1 : ℝ) ≤ ‖((JtermK γ₀ : K) : ℂ)‖ := by
    by_contra hall
    push Not at hall
    have hlt1 : ‖(JK : ℂ)‖ < 1 := by
      simp only [JK, SubmonoidClass.coe_finsetProd, norm_prod]
      have hprod_lt : ∏ γ ∈ S', ‖((JtermK γ : K) : ℂ)‖ < ∏ _γ ∈ S', (1 : ℝ) := by
        rcases hS'_ne with ⟨γ₁, hγ₁⟩
        have h1 : ∏ γ ∈ S', ‖((JtermK γ : K) : ℂ)‖ =
            ‖((JtermK γ₁ : K) : ℂ)‖ * ∏ γ ∈ S'.erase γ₁, ‖((JtermK γ : K) : ℂ)‖ :=
          (Finset.mul_prod_erase S' _ hγ₁).symm
        rw [h1]
        have hrest : ∏ γ ∈ S'.erase γ₁, ‖((JtermK γ : K) : ℂ)‖ ≤ 1 := by
          calc
            ∏ γ ∈ S'.erase γ₁, ‖((JtermK γ : K) : ℂ)‖
                ≤ ∏ _γ ∈ S'.erase γ₁, (1 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                (fun γ hγ => le_of_lt (hall γ (Finset.mem_of_mem_erase hγ)))
            _ = 1 := by simp
        have hlt_γ1 := hall γ₁ hγ₁
        calc
          ‖((JtermK γ₁ : K) : ℂ)‖ * ∏ γ ∈ S'.erase γ₁, ‖((JtermK γ : K) : ℂ)‖
              ≤ ‖((JtermK γ₁ : K) : ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
          _ = ‖((JtermK γ₁ : K) : ℂ)‖ := mul_one _
          _ < 1 := hlt_γ1
          _ = ∏ _γ ∈ S', (1 : ℝ) := by simp
      simpa using hprod_lt
    linarith
  rcases hex_ge1 with ⟨γ₀, hγ₀, hJγ₀_ge1⟩
  -- Bound the error term ε_{γ₀} = JtermK γ₀ - polyDerivSum (fpoly γ₀) 0 * (q^D * Pprod)
  let ε : ℂ := ((JtermK γ₀ : K) : ℂ) - polyDerivSum (fpoly γ₀) 0 * ((q : ℂ) ^ D * Pprod)
  have hε_eq : ε = ∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) *
      (polyDerivSum (fpoly γ₀) (η : ℂ) - Complex.exp (η : ℂ) * polyDerivSum (fpoly γ₀) 0) := by
    simp only [ε, hJtermK_coe γ₀ hγ₀, hPprod_expand, Finset.mul_sum, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun η _ => by ring
  have hε_le_half : ‖ε‖ ≤ 1 / 2 := by
    have hterm_bd : ∀ η ∈ S',
        ‖polyDerivSum (fpoly γ₀) (η : ℂ) - Complex.exp (η : ℂ) * polyDerivSum (fpoly γ₀) 0‖ ≤
          ((D : ℝ) * A) * Real.exp ((D : ℝ) * A) * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)) := by
      intro η hη
      have hmvt := norm_polyDerivSum_sub_exp_mul (fpoly γ₀) (η : ℂ)
        (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)) ?_
      · refine le_trans hmvt ?_
        have hη_norm := hγ_bd η hη
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hη_norm (Real.exp_le_exp.mpr hη_norm) (Real.exp_nonneg _) (by positivity)
      · intro s hs
        simp only [fpoly, Ppoly, Ptilde, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_prod, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_prod]
        have hfac_bd : ∀ δ ∈ S',
            ‖(d : ℂ) * ((s : ℂ) * (η : ℂ)) - (d : ℂ) * (δ : ℂ)‖ ≤ 2 * (d : ℝ) * (D : ℝ) * A := by
          intro δ hδ
          have hs_norm : ‖(s : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact hs.2
          calc
            ‖(d : ℂ) * ((s : ℂ) * (η : ℂ)) - (d : ℂ) * (δ : ℂ)‖
                ≤ ‖(d : ℂ) * ((s : ℂ) * (η : ℂ))‖ + ‖(d : ℂ) * (δ : ℂ)‖ := norm_sub_le _ _
            _ = (d : ℝ) * (‖(s : ℂ)‖ * ‖(η : ℂ)‖) + (d : ℝ) * ‖(δ : ℂ)‖ := by
              simp
            _ ≤ (d : ℝ) * (1 * ((D : ℝ) * A)) + (d : ℝ) * ((D : ℝ) * A) :=
              add_le_add
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hs_norm (hγ_bd η hη) (norm_nonneg _) zero_le_one) (Nat.cast_nonneg d))
                (mul_le_mul_of_nonneg_left (hγ_bd δ hδ) (Nat.cast_nonneg d))
            _ = 2 * (d : ℝ) * (D : ℝ) * A := by ring
        rw [inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hprod1 :
            ‖(d : ℂ) * ((s : ℂ) * (η : ℂ)) - (d : ℂ) * (γ₀ : ℂ)‖ ^ (p - 1) *
              ∏ δ ∈ S'.erase γ₀, ‖(d : ℂ) * ((s : ℂ) * (η : ℂ)) - (d : ℂ) * (δ : ℂ)‖ ^ p ≤
            (2 * (d : ℝ) * (D : ℝ) * A) ^ (p - 1) *
              ((2 * (d : ℝ) * (D : ℝ) * A) ^ p) ^ (S'.erase γ₀).card := by
          refine mul_le_mul
            (pow_le_pow_left₀ (norm_nonneg _) (hfac_bd γ₀ hγ₀) (p - 1)) ?_
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          calc
            ∏ δ ∈ S'.erase γ₀, ‖(d : ℂ) * ((s : ℂ) * (η : ℂ)) - (d : ℂ) * (δ : ℂ)‖ ^ p
                ≤ ∏ _δ ∈ S'.erase γ₀, (2 * (d : ℝ) * (D : ℝ) * A) ^ p :=
              Finset.prod_le_prod (fun _ _ => by positivity) fun δ hδ =>
                pow_le_pow_left₀ (norm_nonneg _) (hfac_bd δ (Finset.mem_of_mem_erase hδ)) p
            _ = ((2 * (d : ℝ) * (D : ℝ) * A) ^ p) ^ (S'.erase γ₀).card := by simp
        refine le_trans hprod1 ?_
        rw [← pow_mul, ← pow_add, show R₀ ^ p = (2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ * p) by
          simp only [R₀, ← pow_mul]]
        refine pow_le_pow_right₀ h2dDA_ge1 ?_
        have hcard_er : (S'.erase γ₀).card = S'.card - 1 := Finset.card_erase_of_mem hγ₀
        rw [hcard_er]
        have h1 : p - 1 + p * (S'.card - 1) ≤ S'.card * p := by
          have : S'.card = (S'.card - 1) + 1 := by omega
          calc
            p - 1 + p * (S'.card - 1) ≤ p + p * (S'.card - 1) := by omega
            _ = ((S'.card - 1) + 1) * p := by ring
            _ = S'.card * p := by rw [← this]
        exact le_trans h1 (Nat.mul_le_mul_right p hm_le)
    have hε_le : ‖ε‖ ≤ C₀ * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)) := by
      rw [hε_eq]
      calc
        ‖∑ η ∈ S', ((q : ℂ) ^ D * (c η : ℂ)) *
            (polyDerivSum (fpoly γ₀) (η : ℂ) - Complex.exp (η : ℂ) * polyDerivSum (fpoly γ₀) 0)‖
            ≤ ∑ η ∈ S', ‖((q : ℂ) ^ D * (c η : ℂ))‖ *
                ‖polyDerivSum (fpoly γ₀) (η : ℂ) - Complex.exp (η : ℂ) * polyDerivSum (fpoly γ₀) 0‖ := by
              exact le_trans (norm_sum_le _ _)
                (le_of_eq (Finset.sum_congr rfl fun η _ => norm_mul _ _))
        _ ≤ ∑ _η ∈ S', (((n : ℝ) * (q : ℝ) * B) ^ D) *
              (((D : ℝ) * A) * Real.exp ((D : ℝ) * A) * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ))) :=
              Finset.sum_le_sum fun η hη =>
                mul_le_mul (hc_bd η hη) (hterm_bd η hη) (norm_nonneg _) (by positivity)
        _ = (S'.card : ℝ) * ((((n : ℝ) * (q : ℝ) * B) ^ D) *
              (((D : ℝ) * A) * Real.exp ((D : ℝ) * A) * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)))) := by
              simp
        _ ≤ (M₀ : ℝ) * ((((n : ℝ) * (q : ℝ) * B) ^ D) *
              (((D : ℝ) * A) * Real.exp ((D : ℝ) * A) * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by positivity)
        _ = C₀ * (R₀ ^ p / (Nat.factorial (p - 1) : ℝ)) := by simp only [C₀]; ring
    exact le_trans hε_le (tail_bound_le_half C₀ R₀ (by positivity) (one_le_pow₀ h2dDA_ge1) p hp_tail)
  -- Bound ‖polyDerivSum (fpoly γ₀) 0‖ ≤ (2 * M₀ * P₀)! * R₀ ^ (2 * P₀)
  have hF0_bd : ‖polyDerivSum (fpoly γ₀) 0‖ ≤
      (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀) := by
    have hPpoly_eq : Ppoly γ₀ =
        (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (γ₀ : ℂ))) ^ (p - 1) *
          ∏ δ ∈ S'.erase γ₀,
            (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p := by
      simp [Ppoly, Ptilde, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.prod_comp]
    have hdeg_le : (fpoly γ₀).natDegree ≤ 2 * M₀ * P₀ := by
      have hf_le : (fpoly γ₀).natDegree ≤ (Ppoly γ₀).natDegree := Polynomial.natDegree_C_mul_le _ _
      have hP_le : (Ppoly γ₀).natDegree ≤ M₀ * p := by
        rw [hPpoly_eq]
        have hlin : ∀ δ : K,
            (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))).natDegree ≤ 1 := by
          intro δ
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          refine max_le ?_ ?_
          · exact le_trans Polynomial.natDegree_mul_le (by simp)
          · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
        have h1 : ((Polynomial.C (d : ℂ) * Polynomial.X -
            Polynomial.C ((d : ℂ) * (γ₀ : ℂ))) ^ (p - 1)).natDegree ≤ p - 1 := by
          calc
            _ ≤ (p - 1) * (Polynomial.C (d : ℂ) * Polynomial.X -
                Polynomial.C ((d : ℂ) * (γ₀ : ℂ))).natDegree := Polynomial.natDegree_pow_le
            _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (hlin γ₀)
            _ = p - 1 := mul_one _
        have h2 : (∏ δ ∈ S'.erase γ₀,
            (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p).natDegree ≤
            (S'.erase γ₀).card * p := by
          calc
            _ ≤ ∑ δ ∈ S'.erase γ₀,
                ((Polynomial.C (d : ℂ) * Polynomial.X -
                  Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p).natDegree := Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _δ ∈ S'.erase γ₀, p := by
              refine Finset.sum_le_sum fun δ _ => ?_
              calc
                _ ≤ p * (Polynomial.C (d : ℂ) * Polynomial.X -
                    Polynomial.C ((d : ℂ) * (δ : ℂ))).natDegree := Polynomial.natDegree_pow_le
                _ ≤ p * 1 := Nat.mul_le_mul_left _ (hlin δ)
                _ = p := mul_one _
            _ = (S'.erase γ₀).card * p := by simp
        calc
          _ ≤ (p - 1) + (S'.erase γ₀).card * p :=
            le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)
          _ ≤ S'.card * p := by
            rw [Finset.card_erase_of_mem hγ₀]
            have : S'.card = (S'.card - 1) + 1 := by omega
            calc
              p - 1 + (S'.card - 1) * p ≤ p + (S'.card - 1) * p := by omega
              _ = ((S'.card - 1) + 1) * p := by ring
              _ = S'.card * p := by rw [← this]
          _ ≤ M₀ * p := Nat.mul_le_mul_right p hm_le
      calc
        (fpoly γ₀).natDegree ≤ M₀ * p := le_trans hf_le hP_le
        _ ≤ M₀ * (2 * P₀) := Nat.mul_le_mul_left M₀ hp_le_2P₀
        _ = 2 * M₀ * P₀ := by ring
    have hL1_P : polyL1Norm (Ppoly γ₀) ≤ R₀ ^ (2 * P₀) := by
      rw [hPpoly_eq]
      have hlin_L1 : ∀ δ ∈ S',
          polyL1Norm (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ≤
            2 * (d : ℝ) * (D : ℝ) * A := by
        intro δ hδ
        calc
          polyL1Norm (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ)))
              ≤ ‖(d : ℂ)‖ + ‖(d : ℂ) * (δ : ℂ)‖ := polyL1Norm_linear_le _ _
          _ = (d : ℝ) + (d : ℝ) * ‖(δ : ℂ)‖ := by simp
          _ ≤ (d : ℝ) * ((D : ℝ) * A) + (d : ℝ) * ((D : ℝ) * A) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hγ_bd δ hδ) (Nat.cast_nonneg d))
            have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            have hDA1 : (1 : ℝ) ≤ (D : ℝ) * A := by nlinarith
            nlinarith
          _ = 2 * (d : ℝ) * (D : ℝ) * A := by ring
      have h1 : polyL1Norm ((Polynomial.C (d : ℂ) * Polynomial.X -
          Polynomial.C ((d : ℂ) * (γ₀ : ℂ))) ^ (p - 1)) ≤
          (2 * (d : ℝ) * (D : ℝ) * A) ^ (p - 1) :=
        le_trans (polyL1Norm_pow_le _ _) (pow_le_pow_left₀ (polyL1Norm_nonneg _) (hlin_L1 γ₀ hγ₀) _)
      have h2 : polyL1Norm (∏ δ ∈ S'.erase γ₀,
          (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p) ≤
          ((2 * (d : ℝ) * (D : ℝ) * A) ^ p) ^ (S'.erase γ₀).card := by
        calc
          _ ≤ ∏ δ ∈ S'.erase γ₀, polyL1Norm
              ((Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p) :=
            polyL1Norm_prod_le _ _
          _ ≤ ∏ _δ ∈ S'.erase γ₀, (2 * (d : ℝ) * (D : ℝ) * A) ^ p :=
            Finset.prod_le_prod (fun _ _ => polyL1Norm_nonneg _) fun δ hδ =>
              le_trans (polyL1Norm_pow_le _ _)
                (pow_le_pow_left₀ (polyL1Norm_nonneg _) (hlin_L1 δ (Finset.mem_of_mem_erase hδ)) _)
          _ = ((2 * (d : ℝ) * (D : ℝ) * A) ^ p) ^ (S'.erase γ₀).card := by simp
      calc
        polyL1Norm ((Polynomial.C (d : ℂ) * Polynomial.X -
            Polynomial.C ((d : ℂ) * (γ₀ : ℂ))) ^ (p - 1) *
            ∏ δ ∈ S'.erase γ₀,
              (Polynomial.C (d : ℂ) * Polynomial.X - Polynomial.C ((d : ℂ) * (δ : ℂ))) ^ p)
            ≤ (2 * (d : ℝ) * (D : ℝ) * A) ^ (p - 1) *
                ((2 * (d : ℝ) * (D : ℝ) * A) ^ p) ^ (S'.erase γ₀).card :=
          le_trans (polyL1Norm_mul_le _ _)
            (mul_le_mul h1 h2 (polyL1Norm_nonneg _) (by positivity))
        _ = (2 * (d : ℝ) * (D : ℝ) * A) ^ (p - 1 + p * (S'.erase γ₀).card) := by
          rw [← pow_mul, ← pow_add]
        _ ≤ (2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ * (2 * P₀)) := by
          refine pow_le_pow_right₀ h2dDA_ge1 ?_
          rw [Finset.card_erase_of_mem hγ₀]
          have h1' : p - 1 + p * (S'.card - 1) ≤ S'.card * p := by
            have : S'.card = (S'.card - 1) + 1 := by omega
            calc
              p - 1 + p * (S'.card - 1) ≤ p + p * (S'.card - 1) := by omega
              _ = ((S'.card - 1) + 1) * p := by ring
              _ = S'.card * p := by rw [← this]
          exact le_trans h1' (le_trans (Nat.mul_le_mul_right p hm_le) (Nat.mul_le_mul_left M₀ hp_le_2P₀))
        _ = R₀ ^ (2 * P₀) := by simp only [R₀, ← pow_mul]
    have hL1_f : polyL1Norm (fpoly γ₀) ≤ polyL1Norm (Ppoly γ₀) := by
      have hf_eq : (fpoly γ₀).natDegree = (Ppoly γ₀).natDegree := by
        rw [Polynomial.natDegree_C_mul]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      unfold polyL1Norm
      rw [hf_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [fpoly, Polynomial.coeff_C_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (p - 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (p - 1)
      have hinv1 : ((Nat.factorial (p - 1) : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hfac1
      calc
        ((Nat.factorial (p - 1) : ℝ))⁻¹ * ‖(Ppoly γ₀).coeff k‖
            ≤ 1 * ‖(Ppoly γ₀).coeff k‖ := mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)
        _ = ‖(Ppoly γ₀).coeff k‖ := one_mul _
    exact le_trans (norm_polyDerivSum_zero_le (fpoly γ₀) (2 * M₀ * P₀) hdeg_le)
      (mul_le_mul_of_nonneg_left (le_trans hL1_f hL1_P) (Nat.cast_nonneg _))
  -- Combine: 1/2 ≤ ‖JtermK γ₀‖ - ‖ε‖ ≤ ‖F₀‖ * q^D * ‖Pprod‖ ≤ denom / 2 * ‖Lσ 1‖
  have htri : (1 / 2 : ℝ) ≤ ‖polyDerivSum (fpoly γ₀) 0 * ((q : ℂ) ^ D * Pprod)‖ := by
    have hsub : ((JtermK γ₀ : K) : ℂ) - ε = polyDerivSum (fpoly γ₀) 0 * ((q : ℂ) ^ D * Pprod) := by
      simp only [ε]; ring
    have h1 := norm_sub_norm_le ((JtermK γ₀ : K) : ℂ) ε
    rw [hsub] at h1
    linarith only [h1, hJγ₀_ge1, hε_le_half]
  have hupper : ‖polyDerivSum (fpoly γ₀) 0 * ((q : ℂ) ^ D * Pprod)‖ ≤
      ((q : ℝ) ^ D * (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ‖Pprod‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc
      ‖polyDerivSum (fpoly γ₀) 0‖ * ((q : ℝ) ^ D * ‖Pprod‖)
          ≤ ((Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ((q : ℝ) ^ D * ‖Pprod‖) :=
        mul_le_mul_of_nonneg_right hF0_bd (by positivity)
      _ = ((q : ℝ) ^ D * (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ‖Pprod‖ := by ring
  exact le_trans htri hupper

private lemma effective_lindemann_weierstrass_galois
    (n : ℕ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [Normal ℚ K]
    (α β : Fin n → ℂ) (d q : ℕ) (A B : ℝ)
    (hn : 0 < n)
    (hα_inj : Function.Injective α)
    (hβ_ne : ∃ j : Fin n, β j ≠ 0)
    (hαK : ∀ j : Fin n, α j ∈ K)
    (hβK : ∀ j : Fin n, β j ∈ K)
    (hd : 0 < d) (hq : 0 < q)
    (hα_int : ∀ j : Fin n, IsIntegral ℤ ((d : ℂ) * α j))
    (hβ_int : ∀ j : Fin n, IsIntegral ℤ ((q : ℂ) * β j))
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hα_bd : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖ ≤ A)
    (hβ_bd : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖ ≤ B) :
    effectiveLWBound n (Module.finrank ℚ K) d q A B ≤
      ‖∑ j : Fin n, β j * Complex.exp (α j)‖ := by
  classical
  have : IsGalois ℚ K := IsGalois.mk
  set D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  have hcardG : Fintype.card (K ≃ₐ[ℚ] K) = D := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ K
  let αK : Fin n → K := fun j => ⟨α j, hαK j⟩
  let βK : Fin n → K := fun j => ⟨β j, hβK j⟩
  let Jset : Finset (Fin n) := Finset.univ.filter (fun j => β j ≠ 0)
  have hJne : Jset.Nonempty := by
    rcases hβ_ne with ⟨j₀, hj₀⟩
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hJcard : Jset.card ≤ n := by
    calc
      Jset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Fintype.card_fin n
  -- Define Galois-conjugated sums L_σ and their product Pprod
  let Lσ : (K ≃ₐ[ℚ] K) → ℂ := fun σ =>
    ∑ j ∈ Jset, ((σ (βK j) : K) : ℂ) * Complex.exp ((σ (αK j) : K) : ℂ)
  have hL1 : Lσ 1 = ∑ j : Fin n, β j * Complex.exp (α j) := by
    simp only [Lσ, AlgEquiv.one_apply, αK, βK]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j _ hj
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hLσ_bd : ∀ σ : K ≃ₐ[ℚ] K, ‖Lσ σ‖ ≤ (n : ℝ) * B * Real.exp A := by
    intro σ
    calc
      ‖Lσ σ‖ ≤ ∑ j ∈ Jset, ‖((σ (βK j) : K) : ℂ) * Complex.exp ((σ (αK j) : K) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Jset, B * Real.exp A := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul (hβ_bd σ j) ?_ (Real.exp_nonneg _) (le_trans zero_le_one hB)
        exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (hα_bd σ j))
      _ = (Jset.card : ℝ) * (B * Real.exp A) := by simp
      _ ≤ (n : ℝ) * (B * Real.exp A) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcard) (by positivity)
      _ = (n : ℝ) * B * Real.exp A := by ring
  let Pprod : ℂ := ∏ σ : K ≃ₐ[ℚ] K, Lσ σ
  have hPprod_le : ‖Pprod‖ ≤ ‖Lσ 1‖ * ((n : ℝ) * B * Real.exp A) ^ (D - 1) := by
    rw [show Pprod = Lσ 1 * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), Lσ σ by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _)]]
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), ‖Lσ σ‖
          ≤ ∏ _σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), ((n : ℝ) * B * Real.exp A) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hLσ_bd σ)
      _ = ((n : ℝ) * B * Real.exp A) ^ (Finset.univ.erase (1 : K ≃ₐ[ℚ] K)).card := by
        simp
      _ = ((n : ℝ) * B * Real.exp A) ^ (D - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardG]
  -- Expand Pprod over tuples τ : Gal(K/ℚ) → Jset
  let T : Finset ((K ≃ₐ[ℚ] K) → Fin n) := Fintype.piFinset (fun _ : K ≃ₐ[ℚ] K => Jset)
  have hT_card : T.card ≤ n ^ D := by
    rw [Fintype.card_piFinset]
    calc
      ∏ _σ : K ≃ₐ[ℚ] K, Jset.card ≤ ∏ _σ : K ≃ₐ[ℚ] K, n :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => hJcard)
      _ = n ^ D := by simp [hcardG]
  let expSum : ((K ≃ₐ[ℚ] K) → Fin n) → K := fun τ => ∑ σ : K ≃ₐ[ℚ] K, σ (αK (τ σ))
  let coeffProd : ((K ≃ₐ[ℚ] K) → Fin n) → K := fun τ => ∏ σ : K ≃ₐ[ℚ] K, σ (βK (τ σ))
  let c : K → K := fun γ => ∑ τ ∈ T.filter (fun τ => expSum τ = γ), coeffProd τ
  let S' : Finset K := (T.image expSum).filter (fun γ => c γ ≠ 0)
  -- Show Pprod = ∑ γ ∈ S', (c γ : ℂ) * exp (γ : ℂ)
  have hPprod_expand : Pprod = ∑ γ ∈ S', ((c γ : K) : ℂ) * Complex.exp ((γ : K) : ℂ) := by
    have h1 : Pprod = ∑ τ ∈ T, ((coeffProd τ : K) : ℂ) * Complex.exp ((expSum τ : K) : ℂ) := by
      simp only [Pprod, Lσ]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      simp only [coeffProd, expSum, SubmonoidClass.coe_finsetProd, AddSubmonoidClass.coe_finsetSum]
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := expSum) (t := T.image expSum)
      (fun τ hτ => Finset.mem_image_of_mem expSum hτ)]
    have h2 : ∑ γ ∈ T.image expSum,
        ∑ τ ∈ T.filter (fun τ => expSum τ = γ),
          ((coeffProd τ : K) : ℂ) * Complex.exp ((expSum τ : K) : ℂ) =
        ∑ γ ∈ T.image expSum, ((c γ : K) : ℂ) * Complex.exp ((γ : K) : ℂ) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      have h3 : ∑ τ ∈ T.filter (fun τ => expSum τ = γ),
          ((coeffProd τ : K) : ℂ) * Complex.exp ((expSum τ : K) : ℂ) =
          (∑ τ ∈ T.filter (fun τ => expSum τ = γ), ((coeffProd τ : K) : ℂ)) *
            Complex.exp ((γ : K) : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [(Finset.mem_filter.mp hτ).2]
      rw [h3]
      simp [c]
    rw [h2]
    exact (Finset.sum_filter_of_ne (fun γ _ hne => by
      intro h0
      apply hne
      simp [h0])).symm
  -- Show S' is nonempty via lexicographic maximum
  have hS'_ne : S'.Nonempty := by
    have hmax_each : ∀ σ : K ≃ₐ[ℚ] K,
        ∃ j₀ ∈ Jset, ∀ j ∈ Jset, j ≠ j₀ →
          (((σ (αK j) : K) : ℂ)).re < (((σ (αK j₀) : K) : ℂ)).re ∨
          ((((σ (αK j) : K) : ℂ)).re = (((σ (αK j₀) : K) : ℂ)).re ∧
            (((σ (αK j) : K) : ℂ)).im < (((σ (αK j₀) : K) : ℂ)).im) := by
      intro σ
      refine exists_unique_lex_max Jset hJne (fun j => ((σ (αK j) : K) : ℂ)) ?_
      intro j₁ _ j₂ _ heq
      have h1 : σ (αK j₁) = σ (αK j₂) := Subtype.ext heq
      have h2 : αK j₁ = αK j₂ := σ.injective h1
      exact hα_inj (congrArg Subtype.val h2)
    choose τstar hτstar_mem hτstar_max using hmax_each
    have hτstar_T : τstar ∈ T := Fintype.mem_piFinset.mpr hτstar_mem
    set γstar := expSum τstar
    have huniq : T.filter (fun τ => expSum τ = γstar) = {τstar} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hτT, heq⟩
        by_contra hne
        have hex_diff : ∃ σ₀ : K ≃ₐ[ℚ] K, τ σ₀ ≠ τstar σ₀ := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex_diff with ⟨σ₀, hσ₀⟩
        have hre_le : ∀ σ : K ≃ₐ[ℚ] K,
            (((σ (αK (τ σ)) : K) : ℂ)).re ≤ (((σ (αK (τstar σ)) : K) : ℂ)).re := by
          intro σ
          by_cases h : τ σ = τstar σ
          · rw [h]
          · rcases hτstar_max σ (τ σ) (Fintype.mem_piFinset.mp hτT σ) h with hlt | ⟨hre, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq hre
        have hsum_re : ((expSum τ : K) : ℂ).re = ((γstar : K) : ℂ).re := by rw [heq]
        have hsum_im : ((expSum τ : K) : ℂ).im = ((γstar : K) : ℂ).im := by rw [heq]
        have hre_eq_all : ∀ σ : K ≃ₐ[ℚ] K,
            (((σ (αK (τ σ)) : K) : ℂ)).re = (((σ (αK (τstar σ)) : K) : ℂ)).re := by
          have hsum_eq : ∑ σ : K ≃ₐ[ℚ] K, (((σ (αK (τ σ)) : K) : ℂ)).re =
              ∑ σ : K ≃ₐ[ℚ] K, (((σ (αK (τstar σ)) : K) : ℂ)).re := by
            simpa [expSum, γstar] using hsum_re
          intro σ
          by_contra hneq
          have hlt_σ : (((σ (αK (τ σ)) : K) : ℂ)).re < (((σ (αK (τstar σ)) : K) : ℂ)).re :=
            lt_of_le_of_ne (hre_le σ) hneq
          have hstrict := Finset.sum_lt_sum (fun s _ => hre_le s) ⟨σ, Finset.mem_univ σ, hlt_σ⟩
          linarith
        have him_le : ∀ σ : K ≃ₐ[ℚ] K,
            (((σ (αK (τ σ)) : K) : ℂ)).im ≤ (((σ (αK (τstar σ)) : K) : ℂ)).im := by
          intro σ
          by_cases h : τ σ = τstar σ
          · rw [h]
          · rcases hτstar_max σ (τ σ) (Fintype.mem_piFinset.mp hτT σ) h with hlt | ⟨_, him⟩
            · exact absurd (hre_eq_all σ) (ne_of_lt hlt)
            · exact le_of_lt him
        have him_lt_σ₀ : (((σ₀ (αK (τ σ₀)) : K) : ℂ)).im <
            (((σ₀ (αK (τstar σ₀)) : K) : ℂ)).im := by
          rcases hτstar_max σ₀ (τ σ₀) (Fintype.mem_piFinset.mp hτT σ₀) hσ₀ with hlt | ⟨_, him⟩
          · exact absurd (hre_eq_all σ₀) (ne_of_lt hlt)
          · exact him
        have hstrict_im := Finset.sum_lt_sum (fun s _ => him_le s)
          ⟨σ₀, Finset.mem_univ σ₀, him_lt_σ₀⟩
        have hsum_im_eq : ∑ σ : K ≃ₐ[ℚ] K, (((σ (αK (τ σ)) : K) : ℂ)).im =
            ∑ σ : K ≃ₐ[ℚ] K, (((σ (αK (τstar σ)) : K) : ℂ)).im := by
          simpa [expSum, γstar] using hsum_im
        linarith
      · rintro rfl
        exact ⟨hτstar_T, rfl⟩
    have hc_ne : c γstar ≠ 0 := by
      simp only [c, huniq, Finset.sum_singleton, coeffProd]
      refine Finset.prod_ne_zero_iff.mpr fun σ _ => ?_
      have hj : β (τstar σ) ≠ 0 := (Finset.mem_filter.mp (hτstar_mem σ)).2
      have hβK_ne : βK (τstar σ) ≠ 0 := fun h0 => hj (congrArg Subtype.val h0)
      exact (map_ne_zero σ).mpr hβK_ne
    exact ⟨γstar, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem expSum hτstar_T, hc_ne⟩⟩
  -- Galois equivariance of c and Galois invariance of S'
  have hc_equiv : ∀ (ρ : K ≃ₐ[ℚ] K) (γ : K), c (ρ γ) = ρ (c γ) := by
    intro ρ γ
    simp only [c, map_sum]
    refine Finset.sum_bij (fun τ _ => fun σ => τ (ρ * σ)) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter] at hτ ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun σ => Fintype.mem_piFinset.mp hτ.1 (ρ * σ), ?_⟩
      have hre : ρ (expSum (fun σ => τ (ρ * σ))) = expSum τ := by
        simp only [expSum, map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_
        rfl
      have h2 := congrArg ρ.symm (hre.trans hτ.2)
      simpa using h2
    · intro τ₁ _ τ₂ _ h
      funext σ
      have := congrFun h (ρ⁻¹ * σ)
      simpa using this
    · intro τ hτ
      refine ⟨fun σ => τ (ρ⁻¹ * σ), ?_, ?_⟩
      · simp only [Finset.mem_filter] at hτ ⊢
        refine ⟨Fintype.mem_piFinset.mpr fun σ => Fintype.mem_piFinset.mp hτ.1 (ρ⁻¹ * σ), ?_⟩
        simp only [expSum, ← hτ.2, map_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_).symm
        simp
      · funext σ
        simp
    · intro τ _
      simp only [coeffProd, map_prod]
      refine (Fintype.sum_equiv (Equiv.mulLeft ρ) (fun _ => (0 : K)) (fun _ => (0 : K))
        (fun _ => rfl) |> fun _ => ?_)
      refine (Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_).symm
      rfl
  have hS'_inv : ∀ (ρ : K ≃ₐ[ℚ] K) (γ : K), γ ∈ S' ↔ ρ γ ∈ S' := by
    intro ρ γ
    simp only [S', Finset.mem_filter, Finset.mem_image, hc_equiv]
    constructor
    · rintro ⟨⟨τ, hτ, rfl⟩, hne⟩
      refine ⟨⟨fun σ => τ (ρ⁻¹ * σ),
        Fintype.mem_piFinset.mpr fun σ => Fintype.mem_piFinset.mp hτ (ρ⁻¹ * σ), ?_⟩,
        (map_ne_zero ρ).mpr hne⟩
      simp only [expSum, map_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_).symm
      simp
    · rintro ⟨⟨τ, hτ, heq⟩, hne⟩
      refine ⟨⟨fun σ => τ (ρ * σ),
        Fintype.mem_piFinset.mpr fun σ => Fintype.mem_piFinset.mp hτ (ρ * σ), ?_⟩,
        fun h0 => hne (by rw [h0, map_zero])⟩
      apply ρ.injective
      rw [← heq]
      simp only [expSum, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_
      rfl
  -- Size, integrality, and norm bounds on S' and c
  set M₀ : ℕ := n ^ D
  have hm_le : S'.card ≤ M₀ := by
    calc
      S'.card ≤ (T.image expSum).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ T.card := Finset.card_image_le
      _ ≤ M₀ := hT_card
  -- Integrality of conjugates of d * α j and q * β j
  have hα_conj_int : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n),
      IsIntegral ℤ ((d : ℂ) * ((σ (αK j) : K) : ℂ)) := by
    intro σ j
    have h1 : IsIntegral ℤ ((d : K) * αK j) := by
      have hc : ((((d : K) * αK j) : K) : ℂ) = (d : ℂ) * α j := by simp [αK]
      exact (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp (by simpa [hc] using hα_int j)
    have h2 : IsIntegral ℤ (σ ((d : K) * αK j)) := h1.map (σ.toAlgHom.restrictScalars ℤ)
    have h3 : IsIntegral ℤ (((σ ((d : K) * αK j) : K) : ℂ)) := h2.map (IsScalarTower.toAlgHom ℤ K ℂ)
    simpa using h3
  have hβ_conj_int : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n),
      IsIntegral ℤ ((q : ℂ) * ((σ (βK j) : K) : ℂ)) := by
    intro σ j
    have h1 : IsIntegral ℤ ((q : K) * βK j) := by
      have hc : ((((q : K) * βK j) : K) : ℂ) = (q : ℂ) * β j := by simp [βK]
      exact (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp (by simpa [hc] using hβ_int j)
    have h2 : IsIntegral ℤ (σ ((q : K) * βK j)) := h1.map (σ.toAlgHom.restrictScalars ℤ)
    have h3 : IsIntegral ℤ (((σ ((q : K) * βK j) : K) : ℂ)) := h2.map (IsScalarTower.toAlgHom ℤ K ℂ)
    simpa using h3
  have hγ_int : ∀ γ ∈ S', IsIntegral ℤ ((d : ℂ) * (γ : ℂ)) := by
    intro γ hγ
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ).1 with ⟨τ, _, rfl⟩
    simp only [expSum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    exact IsIntegral.sum _ fun σ _ => hα_conj_int σ (τ σ)
  have hc_int : ∀ γ ∈ S', IsIntegral ℤ (((q : ℂ) ^ D) * ((c γ : K) : ℂ)) := by
    intro γ _
    simp only [c, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine IsIntegral.sum _ fun τ _ => ?_
    have hprod : ((q : ℂ) ^ D) * ((coeffProd τ : K) : ℂ) =
        ∏ σ : K ≃ₐ[ℚ] K, ((q : ℂ) * ((σ (βK (τ σ)) : K) : ℂ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardG]
      simp [coeffProd]
    rw [hprod]
    exact IsIntegral.prod _ fun σ _ => hβ_conj_int σ (τ σ)
  have hγ_bd : ∀ γ ∈ S', ‖(γ : ℂ)‖ ≤ (D : ℝ) * A := by
    intro γ hγ
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ).1 with ⟨τ, _, rfl⟩
    simp only [expSum, AddSubmonoidClass.coe_finsetSum]
    calc
      ‖∑ σ : K ≃ₐ[ℚ] K, ((σ (αK (τ σ)) : K) : ℂ)‖
          ≤ ∑ σ : K ≃ₐ[ℚ] K, ‖((σ (αK (τ σ)) : K) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : K ≃ₐ[ℚ] K, A := Finset.sum_le_sum fun σ _ => hα_bd σ (τ σ)
      _ = (D : ℝ) * A := by simp [hcardG]
  have hc_bd : ∀ γ ∈ S', ‖((q : ℂ) ^ D) * ((c γ : K) : ℂ)‖ ≤ ((n : ℝ) * (q : ℝ) * B) ^ D := by
    intro γ _
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hc0 : ‖((c γ : K) : ℂ)‖ ≤ (n : ℝ) ^ D * B ^ D := by
      simp only [c, AddSubmonoidClass.coe_finsetSum]
      calc
        ‖∑ τ ∈ T.filter (fun τ => expSum τ = γ), ((coeffProd τ : K) : ℂ)‖
            ≤ ∑ τ ∈ T.filter (fun τ => expSum τ = γ), ‖((coeffProd τ : K) : ℂ)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _τ ∈ T.filter (fun τ => expSum τ = γ), B ^ D := by
          refine Finset.sum_le_sum fun τ _ => ?_
          simp only [coeffProd, SubmonoidClass.coe_finsetProd, norm_prod]
          calc
            ∏ σ : K ≃ₐ[ℚ] K, ‖((σ (βK (τ σ)) : K) : ℂ)‖
                ≤ ∏ _σ : K ≃ₐ[ℚ] K, B :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hβ_bd σ (τ σ))
            _ = B ^ D := by simp [hcardG]
        _ = ((T.filter (fun τ => expSum τ = γ)).card : ℝ) * B ^ D := by simp
        _ ≤ (n : ℝ) ^ D * B ^ D := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (T.filter (fun τ => expSum τ = γ)).card ≤ n ^ D :=
            le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hT_card
          exact_mod_cast hle
    calc
      (q : ℝ) ^ D * ‖((c γ : K) : ℂ)‖
          ≤ (q : ℝ) ^ D * ((n : ℝ) ^ D * B ^ D) :=
        mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ = ((n : ℝ) * (q : ℝ) * B) ^ D := by ring
  have hmain := hermite_hilbert_symm_lower_bound n K d q A B hn hd hq hA hB S' c
    hS'_ne (fun γ hγ => (Finset.mem_filter.mp hγ).2) hc_equiv hS'_inv hm_le
    hγ_int hc_int hγ_bd hc_bd
  rw [← hPprod_expand] at hmain
  set R₀ : ℝ := (2 * (d : ℝ) * (D : ℝ) * A) ^ M₀
  set P₀ : ℕ := effectiveLWPrimeThreshold n D d q A B
  have hbound_L : (1 / 2 : ℝ) ≤
      ((q : ℝ) ^ D * (((n : ℝ) * B * Real.exp A) ^ (D - 1)) *
        (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ‖Lσ 1‖ := by
    calc
      (1 / 2 : ℝ) ≤
          ((q : ℝ) ^ D * (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ‖Pprod‖ := hmain
      _ ≤ ((q : ℝ) ^ D * (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) *
            (‖Lσ 1‖ * ((n : ℝ) * B * Real.exp A) ^ (D - 1)) :=
        mul_le_mul_of_nonneg_left hPprod_le (by positivity)
      _ = ((q : ℝ) ^ D * (((n : ℝ) * B * Real.exp A) ^ (D - 1)) *
            (Nat.factorial (2 * M₀ * P₀) : ℝ) * R₀ ^ (2 * P₀)) * ‖Lσ 1‖ := by ring
  rw [← hL1]
  unfold effectiveLWBound
  have hden_pos : (0 : ℝ) <
      2 * ((q : ℝ) ^ D) * (((n : ℝ) * B * Real.exp A) ^ (D - 1)) *
        ((Nat.factorial (2 * M₀ * P₀) : ℝ)) * (R₀ ^ (2 * P₀)) := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hA' : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA
    have hB' : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB
    have hfac : (0 : ℝ) < (Nat.factorial (2 * M₀ * P₀) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [inv_le_iff_one_le_mul₀ hden_pos]
  linarith

/-! ### Section 5: Universal Effective Lindemann-Weierstrass Corollary (Part 3 of `main`) -/

private lemma exists_pos_nat_mul_isIntegral (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have hint_q : IsIntegral ℚ z := isAlgebraic_iff_isIntegral.mp hz
  set P := minpoly ℚ z
  have hP_monic : P.Monic := minpoly.monic hint_q
  have hP_aeval : Polynomial.aeval z P = 0 := minpoly.aeval ℚ z
  let d : ℕ := ∏ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos fun k _ => (P.coeff k).pos
  refine ⟨d, hd_pos, ?_⟩
  let Q : Polynomial ℤ :=
    Polynomial.X ^ P.natDegree +
      ∑ k ∈ Finset.range P.natDegree,
        Polynomial.C ((P.coeff k).num * ((d / (P.coeff k).den : ℕ) : ℤ) *
          (d : ℤ) ^ (P.natDegree - 1 - k)) * Polynomial.X ^ k
  have hQ_monic : Q.Monic := by
    have hdeg_sum :
        (∑ k ∈ Finset.range P.natDegree,
          Polynomial.C ((P.coeff k).num * ((d / (P.coeff k).den : ℕ) : ℤ) *
            (d : ℤ) ^ (P.natDegree - 1 - k)) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ P.natDegree : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr ?_
      intro k hk
      rw [Finset.mem_range] at hk
      refine (Polynomial.degree_C_mul_X_pow_le k _).trans_lt ?_
      exact WithBot.coe_lt_coe.mpr hk
    exact (Polynomial.monic_X_pow P.natDegree).add_of_left hdeg_sum
  refine ⟨Q, hQ_monic, ?_⟩
  have hmul : (d : ℂ) ^ P.natDegree * Polynomial.aeval z P = 0 := by
    rw [hP_aeval, mul_zero]
  have haeval_Q : Polynomial.eval₂ (algebraMap ℤ ℂ) ((d : ℂ) * z) Q =
      (d : ℂ) ^ P.natDegree * Polynomial.aeval z P := by
    simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlead : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
    simp only [Algebra.smul_def, hlead, map_one, one_mul]
    have h1 : (d : ℂ) ^ P.natDegree * z ^ P.natDegree = ((d : ℂ) * z) ^ P.natDegree := by
      rw [mul_pow]
    rw [h1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hdvd : (P.coeff k).den ∣ d :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
    have hden_ne : ((P.coeff k).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.coeff k).pos)
    have hq_eq : (algebraMap ℚ ℂ) (P.coeff k) =
        ((P.coeff k).num : ℂ) / ((P.coeff k).den : ℂ) := by
      let c := P.coeff k
      have hrat : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
      change (algebraMap ℚ ℂ) c = (c.num : ℂ) / (c.den : ℂ)
      conv_lhs => rw [hrat]
      simp
    have hdiv_cast : ((d / (P.coeff k).den : ℕ) : ℂ) * ((P.coeff k).den : ℂ) = (d : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hexp : P.natDegree - 1 - k + 1 + k = P.natDegree := by omega
    rw [hq_eq, mul_pow]
    calc
      ((P.coeff k).num : ℂ) * ((d / (P.coeff k).den : ℕ) : ℂ) *
          (d : ℂ) ^ (P.natDegree - 1 - k) * ((d : ℂ) ^ k * z ^ k)
          = ((P.coeff k).num : ℂ) / ((P.coeff k).den : ℂ) *
              (((d / (P.coeff k).den : ℕ) : ℂ) * ((P.coeff k).den : ℂ)) *
              (d : ℂ) ^ (P.natDegree - 1 - k) * (d : ℂ) ^ k * z ^ k := by
            field_simp [hden_ne]
      _ = ((P.coeff k).num : ℂ) / ((P.coeff k).den : ℂ) *
            ((d : ℂ) ^ (P.natDegree - 1 - k + 1 + k)) * z ^ k := by
            rw [hdiv_cast]
            rw [pow_add, pow_add, pow_one]
            ring
      _ = (d : ℂ) ^ P.natDegree * (((P.coeff k).num : ℂ) / ((P.coeff k).den : ℂ) * z ^ k) := by
            rw [hexp]; ring
  rw [haeval_Q, hmul]

private lemma universal_effective_lindemann_weierstrass
    (n : ℕ) (α β : Fin n → ℂ)
    (hn : 0 < n)
    (hα_inj : Function.Injective α)
    (hα_alg : ∀ j : Fin n, IsAlgebraic ℚ (α j))
    (hβ_alg : ∀ j : Fin n, IsAlgebraic ℚ (β j))
    (hβ_ne : ∃ j : Fin n, β j ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ) (d q : ℕ) (A B : ℝ),
      FiniteDimensional ℚ K ∧
      Normal ℚ K ∧
      0 < d ∧ 0 < q ∧ 1 ≤ A ∧ 1 ≤ B ∧
      0 < effectiveLWBound n (Module.finrank ℚ K) d q A B ∧
      effectiveLWBound n (Module.finrank ℚ K) d q A B ≤
        ‖∑ j : Fin n, β j * Complex.exp (α j)‖ ∧
      ∑ j : Fin n, β j * Complex.exp (α j) ≠ 0 := by
  classical
  -- Build a finite normal IntermediateField ℚ ℂ containing all α j and β j
  let P : Polynomial ℚ := (∏ j : Fin n, minpoly ℚ (α j)) * (∏ j : Fin n, minpoly ℚ (β j))
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp (hα_alg j))
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp (hβ_alg j))
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hsplits : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hsplitK : Polynomial.IsSplittingField ℚ K P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplits
  have hnormK : Normal ℚ K := Normal.of_isSplittingField P
  have hfinK : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    intro x hx
    rw [Polynomial.mem_rootSet] at hx
    exact isAlgebraic_iff_isIntegral.mp ⟨P, hx.1, hx.2⟩
  have hαK : ∀ j : Fin n, α j ∈ K := by
    intro j
    refine IntermediateField.subset_adjoin ℚ (P.rootSet ℂ) ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hP_ne, ?_⟩
    simp only [P, map_mul, map_prod]
    have h0 : Polynomial.aeval (α j) (minpoly ℚ (α j)) = 0 := minpoly.aeval ℚ (α j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  have hβK : ∀ j : Fin n, β j ∈ K := by
    intro j
    refine IntermediateField.subset_adjoin ℚ (P.rootSet ℂ) ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hP_ne, ?_⟩
    simp only [P, map_mul, map_prod]
    have h0 : Polynomial.aeval (β j) (minpoly ℚ (β j)) = 0 := minpoly.aeval ℚ (β j)
    have h2 : ∏ j' : Fin n, Polynomial.aeval (β j) (minpoly ℚ (β j')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [h2, mul_zero]
  -- Common positive denominators d, q
  choose dα hdα_pos hdα_int using fun j => exists_pos_nat_mul_isIntegral (α j) (hα_alg j)
  choose dβ hdβ_pos hdβ_int using fun j => exists_pos_nat_mul_isIntegral (β j) (hβ_alg j)
  let d : ℕ := ∏ j : Fin n, dα j
  let q : ℕ := ∏ j : Fin n, dβ j
  have hd_pos : 0 < d := Finset.prod_pos fun j _ => hdα_pos j
  have hq_pos : 0 < q := Finset.prod_pos fun j _ => hdβ_pos j
  have hα_int : ∀ j : Fin n, IsIntegral ℤ ((d : ℂ) * α j) := by
    intro j
    have hdvd : dα j ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rcases hdvd with ⟨m, hm⟩
    have h1 : (d : ℂ) * α j = (m : ℂ) * ((dα j : ℂ) * α j) := by
      rw [hm]; push_cast; ring
    rw [h1]
    exact (isIntegral_natCast (R := ℤ) m).mul (hdα_int j)
  have hβ_int : ∀ j : Fin n, IsIntegral ℤ ((q : ℂ) * β j) := by
    intro j
    have hdvd : dβ j ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rcases hdvd with ⟨m, hm⟩
    have h1 : (q : ℂ) * β j = (m : ℂ) * ((dβ j : ℂ) * β j) := by
      rw [hm]; push_cast; ring
    rw [h1]
    exact (isIntegral_natCast (R := ℤ) m).mul (hdβ_int j)
  -- Conjugate bounds A, B ≥ 1
  let A : ℝ := 1 + ∑ σ : K ≃ₐ[ℚ] K, ∑ j : Fin n, ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖
  let B : ℝ := 1 + ∑ σ : K ≃ₐ[ℚ] K, ∑ j : Fin n, ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ σ : K ≃ₐ[ℚ] K, ∑ j : Fin n, ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ σ : K ≃ₐ[ℚ] K, ∑ j : Fin n, ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hα_bd : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖ ≤ A := by
    intro σ j
    have h1 : ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖ ≤ ∑ j' : Fin n, ‖((σ ⟨α j', hαK j'⟩ : K) : ℂ)‖ :=
      Finset.single_le_sum (f := fun j' : Fin n => ‖((σ ⟨α j', hαK j'⟩ : K) : ℂ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, ‖((σ ⟨α j', hαK j'⟩ : K) : ℂ)‖ ≤
        ∑ σ' : K ≃ₐ[ℚ] K, ∑ j' : Fin n, ‖((σ' ⟨α j', hαK j'⟩ : K) : ℂ)‖ :=
      Finset.single_le_sum (f := fun σ' : K ≃ₐ[ℚ] K => ∑ j' : Fin n, ‖((σ' ⟨α j', hαK j'⟩ : K) : ℂ)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    linarith
  have hβ_bd : ∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖ ≤ B := by
    intro σ j
    have h1 : ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖ ≤ ∑ j' : Fin n, ‖((σ ⟨β j', hβK j'⟩ : K) : ℂ)‖ :=
      Finset.single_le_sum (f := fun j' : Fin n => ‖((σ ⟨β j', hβK j'⟩ : K) : ℂ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, ‖((σ ⟨β j', hβK j'⟩ : K) : ℂ)‖ ≤
        ∑ σ' : K ≃ₐ[ℚ] K, ∑ j' : Fin n, ‖((σ' ⟨β j', hβK j'⟩ : K) : ℂ)‖ :=
      Finset.single_le_sum (f := fun σ' : K ≃ₐ[ℚ] K => ∑ j' : Fin n, ‖((σ' ⟨β j', hβK j'⟩ : K) : ℂ)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    linarith
  have hpos := effectiveLWBound_pos n (Module.finrank ℚ K) d q A B
    hn Module.finrank_pos hd_pos hq_pos hA1 hB1
  have hbound := effective_lindemann_weierstrass_galois n K α β d q A B
    hn hα_inj hβ_ne hαK hβK hd_pos hq_pos hα_int hβ_int hA1 hB1 hα_bd hβ_bd
  have hne : ∑ j : Fin n, β j * Complex.exp (α j) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hbound
    linarith
  exact ⟨K, d, q, A, B, hfinK, hnormK, hd_pos, hq_pos, hA1, hB1, hpos, hbound, hne⟩

end OMA.S_mo_245651

theorem OMA.solution : type_of% @OMA.S_mo_245651.main :=
  ⟨OMA.S_mo_245651.effectiveLWBound_pos,
   fun n K _ _ α β d q A B hn hα_inj hβ_ne hαK hβK hd hq hα_int hβ_int hA hB hα_bd hβ_bd =>
     OMA.S_mo_245651.effective_lindemann_weierstrass_galois n K α β d q A B
       hn hα_inj hβ_ne hαK hβK hd hq hα_int hβ_int hA hB hα_bd hβ_bd,
   OMA.S_mo_245651.universal_effective_lindemann_weierstrass⟩
