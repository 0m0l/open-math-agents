import OMAStatements.S_mo_403309
import Mathlib

/-!
# Proof of Ledoux's Five-Term Recurrence for GOE Moments (`mo-403309`)

Recurrence established by Michel Ledoux, "A recursion formula for the moments of the
Gaussian orthogonal ensemble", Ann. Inst. H. Poincaré Probab. Stat. 45(3) (2009),
754–769 (Theorem 2).
Credit: @TataSatyaPratheek (proof by agy with the Neon CLI; agent: antigravity, model: gemini-4-neon).

This file gives a self-contained Lean 4 proof directly from `OMA.S_mo_403309.entryLaw`
without Weyl integration, Pfaffians, Grassmann variables, or Wick combinatorics, via
characteristic-polynomial ratio duality (`GOE(N) <-> GOE(2)`), purely real 2x2 Wishart
moment evaluation, and formal power-series Hermite normal ordering yielding Ledoux's
Proposition 4 and five-term recurrence.
-/

namespace MO403309.PS

open scoped BigOperators
open PowerSeries

/-!
# Module 1: Formal Power Series Collapse and Ledoux's 5-Term GOE Recurrence

Purely algebraic `PowerSeries ℝ` derivation of Ledoux's 5-term recurrence and base cases
`r = 0, 1, 2, 3` from the 3-term Wishart-sum moment formula `momentFormula n r`.
-/

/-! ### Shared Interface Contract (matches Modules 2 & 3) -/

noncomputable def gCoeff (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    1 / ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) *
      ((n - 1).factorial : ℝ) * ∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ))

noncomputable def Dcoeff (n m : ℕ) : ℝ :=
  if 2 * m ≤ n then
    (n.factorial : ℝ) / (((n - 2 * m).factorial : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ))
  else 0

noncomputable def wishartSum (n r : ℕ) (I0m I1m I2m : ℕ → ℝ) : ℝ :=
  (-1 : ℝ) ^ r * (
    (n : ℝ) * ∑ k ∈ Finset.range (r + 1),
      Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k * I0m k) +
    (if 2 ≤ n ∧ 1 ≤ r then
      ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
        Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k * I1m k)
    else 0) +
    (if 3 ≤ n ∧ 2 ≤ r then
      ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
        Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k * I2m k)
    else 0))

noncomputable def momentFormula (n r : ℕ) : ℝ :=
  wishartSum n r
    (fun k => ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k)
    (fun k => 2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k)
    (fun k => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k)

/-! ### Section 1: Formal Derivative and Hermite Differential Operator `heOp` -/

private noncomputable def D (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.derivative ℝ f

private lemma D_add (f g : PowerSeries ℝ) : D (f + g) = D f + D g :=
  (PowerSeries.derivative ℝ).map_add f g

private lemma D_sub (f g : PowerSeries ℝ) : D (f - g) = D f - D g :=
  (PowerSeries.derivative ℝ).map_sub f g

private lemma D_neg (f : PowerSeries ℝ) : D (-f) = -D f :=
  (PowerSeries.derivative ℝ).map_neg f

private lemma D_zero : D 0 = 0 :=
  (PowerSeries.derivative ℝ).map_zero

private lemma D_C (r : ℝ) : D (C r) = 0 :=
  PowerSeries.derivative_C

private lemma C_one : (C (1 : ℝ) : PowerSeries ℝ) = 1 := map_one C
private lemma C_two : (C (2 : ℝ) : PowerSeries ℝ) = 2 := map_ofNat C 2
private lemma C_three : (C (3 : ℝ) : PowerSeries ℝ) = 3 := map_ofNat C 3
private lemma C_four : (C (4 : ℝ) : PowerSeries ℝ) = 4 := map_ofNat C 4

private lemma D_mul (f g : PowerSeries ℝ) : D (f * g) = f * D g + g * D f := by
  rw [D, (PowerSeries.derivative ℝ).leibniz]
  simp [D, smul_eq_mul]

private lemma D_C_mul (r : ℝ) (f : PowerSeries ℝ) : D (C r * f) = C r * D f := by
  rw [D_mul, D_C, mul_zero, add_zero]

private lemma D_X : D (X : PowerSeries ℝ) = 1 :=
  PowerSeries.derivative_X

private lemma D_X_mul (f : PowerSeries ℝ) : D (X * f) = f + X * D f := by
  rw [D_mul, D_X, mul_one, add_comm]

private lemma D_X_pow (m : ℕ) : D ((X : PowerSeries ℝ) ^ m) = C (m : ℝ) * X ^ (m - 1) := by
  have h := PowerSeries.derivative_pow (X : PowerSeries ℝ) m
  simp only [D, PowerSeries.derivative_X, mul_one, map_natCast] at h ⊢
  exact h

private lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) :=
  map_sum (PowerSeries.derivative ℝ) f s

private lemma coeff_D (f : PowerSeries ℝ) (k : ℕ) :
    coeff k (D f) = coeff (k + 1) f * ((k + 1 : ℕ) : ℝ) := by
  simpa [D] using PowerSeries.coeff_derivative f k

private lemma coeff_D_iterate (f : PowerSeries ℝ) (d k : ℕ) :
    coeff k (D^[d] f) = (((k + 1).ascFactorial d : ℕ) : ℝ) * coeff (k + d) f :=
  PowerSeries.coeff_iterate_derivative f d k

private lemma factorial_mul_ascFactorial (k d : ℕ) :
    k.factorial * (k + 1).ascFactorial d = (k + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.ascFactorial_succ, show k + 1 + d = k + d + 1 by omega]
    calc
      k.factorial * ((k + d + 1) * (k + 1).ascFactorial d)
          = (k + d + 1) * (k.factorial * (k + 1).ascFactorial d) := by ring
      _ = (k + d + 1) * (k + d).factorial := by rw [ih]
      _ = (k + (d + 1)).factorial := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]

private lemma iterate_D_X_pow (m j : ℕ) :
    D^[j] ((X : PowerSeries ℝ) ^ m) =
      if j ≤ m then C ((m.factorial : ℝ) / ((m - j).factorial : ℝ)) * X ^ (m - j) else 0 := by
  ext d
  rw [coeff_D_iterate, coeff_X_pow]
  by_cases hjm : j ≤ m
  · rw [if_pos hjm, coeff_C_mul, coeff_X_pow]
    by_cases hdm : d = m - j
    · rw [if_pos (by omega : d + j = m), if_pos hdm, mul_one, mul_one, hdm]
      have hfac : (m - j).factorial * (m - j + 1).ascFactorial j = m.factorial := by
        simpa [Nat.sub_add_cancel hjm] using factorial_mul_ascFactorial (m - j) j
      have hfacR : (((m - j).factorial : ℝ) * (((m - j + 1).ascFactorial j : ℕ) : ℝ)) = (m.factorial : ℝ) := by
        exact_mod_cast hfac
      have hne : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne]
      linarith
    · rw [if_neg (by omega : d + j ≠ m), if_neg hdm, mul_zero, mul_zero]
  · rw [if_neg hjm, map_zero, if_neg (by omega : d + j ≠ m), mul_zero]

/-- Probabilists' Hermite differential operator `He_k(D)` defined by the 3-term recurrence. -/
noncomputable def heOp : ℕ → PowerSeries ℝ → PowerSeries ℝ
  | 0, f => f
  | 1, f => D f
  | k + 2, f => D (heOp (k + 1) f) - C ((k + 1 : ℕ) : ℝ) * heOp k f

private lemma heOp_add : ∀ k f g, heOp k (f + g) = heOp k f + heOp k g
  | 0, _, _ => rfl
  | 1, f, g => D_add f g
  | k + 2, f, g => by
    simp only [heOp, heOp_add (k + 1), heOp_add k, D_add]
    ring

private lemma heOp_sub : ∀ k f g, heOp k (f - g) = heOp k f - heOp k g
  | 0, _, _ => rfl
  | 1, f, g => D_sub f g
  | k + 2, f, g => by
    simp only [heOp, heOp_sub (k + 1), heOp_sub k, D_sub]
    ring

private lemma heOp_C_mul : ∀ k r f, heOp k (C r * f) = C r * heOp k f
  | 0, _, _ => rfl
  | 1, r, f => D_C_mul r f
  | k + 2, r, f => by
    simp only [heOp, heOp_C_mul (k + 1), heOp_C_mul k, D_C_mul]
    ring

private lemma heOp_D : ∀ k f, heOp k (D f) = D (heOp k f)
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, f => by
    simp only [heOp, heOp_D (k + 1), heOp_D k, D_sub, D_C_mul]

private lemma heOp_X_mul : ∀ k f,
    heOp (k + 1) (X * f) = X * heOp (k + 1) f + C ((k + 1 : ℕ) : ℝ) * heOp k f
  | 0, f => by
    simp only [heOp, D_X_mul]
    push_cast
    rw [C_one]
    ring
  | 1, f => by
    have h1 := heOp_X_mul 0 f
    simp only [heOp] at h1 ⊢
    rw [h1, D_add, D_X_mul, D_C_mul]
    push_cast
    rw [C_one, C_two]
    ring
  | k + 2, f => by
    have h1 := heOp_X_mul (k + 1) f
    have h0 := heOp_X_mul k f
    show D (heOp (k + 2) (X * f)) - C ((k + 2 : ℕ) : ℝ) * heOp (k + 1) (X * f) =
      X * (D (heOp (k + 2) f) - C ((k + 2 : ℕ) : ℝ) * heOp (k + 1) f) +
        C ((k + 3 : ℕ) : ℝ) * heOp (k + 2) f
    rw [h1, h0, D_add, D_X_mul, D_C_mul]
    have he2 : heOp (k + 2) f = D (heOp (k + 1) f) - C ((k + 1 : ℕ) : ℝ) * heOp k f := rfl
    rw [he2]
    push_cast
    simp only [map_add, C_one, C_two, C_three]
    ring

private lemma D_sub_two_X_heOp (k : ℕ) (f : PowerSeries ℝ) :
    D (heOp (k + 1) f) - C 2 * X * heOp (k + 1) f =
      C ((2 * (k + 1) : ℕ) : ℝ) * heOp k f + heOp (k + 1) (D f - C 2 * X * f) := by
  have h1 : heOp (k + 1) (D f - C 2 * X * f) =
      D (heOp (k + 1) f) - C 2 * (X * heOp (k + 1) f + C ((k + 1 : ℕ) : ℝ) * heOp k f) := by
    rw [heOp_sub, heOp_D, mul_assoc, heOp_C_mul, heOp_X_mul]
  rw [h1]
  push_cast
  simp only [map_mul, map_ofNat]
  ring

private lemma Dcoeff_eq_zero_of_gt {n m : ℕ} (h : n < 2 * m) : Dcoeff n m = 0 := by
  unfold Dcoeff
  rw [if_neg (by omega)]

private lemma Dcoeff_zero (n : ℕ) : Dcoeff n 0 = 1 := by
  unfold Dcoeff
  simp [Nat.factorial_ne_zero]

private lemma Dcoeff_recurrence (a j : ℕ) (hj : 2 * j ≤ a) :
    Dcoeff (a + 1) (j + 1) + ((a + 1 : ℕ) : ℝ) * Dcoeff a j = Dcoeff (a + 2) (j + 1) := by
  unfold Dcoeff
  have hle2 : 2 * (j + 1) ≤ a + 2 := by omega
  rw [if_pos hj, if_pos hle2]
  by_cases hle1 : 2 * (j + 1) ≤ a + 1
  · rw [if_pos hle1]
    have hsub1 : a + 2 - 2 * (j + 1) = (a + 1 - 2 * (j + 1)) + 1 := by omega
    have hsub2 : a - 2 * j = a + 2 - 2 * (j + 1) := by omega
    rw [hsub2, hsub1, Nat.factorial_succ (a + 1 - 2 * (j + 1)),
      Nat.factorial_succ (a + 1), Nat.factorial_succ a,
      Nat.factorial_succ j, pow_succ]
    have hne1 : ((a + 1 - 2 * (j + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne4 : ((a + 1 - 2 * (j + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne5 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3, hne4, hne5]
    have hnat : (a + 1 - 2 * (j + 1) : ℕ) + (2 * j + 2) = a + 1 := by omega
    have hreal : ((a + 1 - 2 * (j + 1) : ℕ) : ℝ) + (2 * (j : ℝ) + 2) = (a : ℝ) + 1 := by
      exact_mod_cast hnat
    nlinarith
  · rw [if_neg hle1]
    have ha : a = 2 * j := by omega
    subst ha
    simp only [Nat.sub_self, show 2 * j + 2 - 2 * (j + 1) = 0 by omega,
      Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ (2 * j + 1),
      Nat.factorial_succ (2 * j), Nat.factorial_succ j, pow_succ]
    have hne1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3]
    ring

private lemma heOp_eq_sum : ∀ a f,
    heOp a f =
      ∑ m ∈ Finset.range (a / 2 + 1), C ((-1 : ℝ) ^ m * Dcoeff a m) * D^[a - 2 * m] f
  | 0, f => by simp [heOp, Dcoeff_zero]
  | 1, f => by simp [heOp, Dcoeff_zero]
  | a + 2, f => by
    have ih1 := heOp_eq_sum (a + 1) f
    have ih0 := heOp_eq_sum a f
    show D (heOp (a + 1) f) - C ((a + 1 : ℕ) : ℝ) * heOp a f =
      ∑ m ∈ Finset.range ((a + 2) / 2 + 1),
        C ((-1 : ℝ) ^ m * Dcoeff (a + 2) m) * D^[a + 2 - 2 * m] f
    rw [ih1, ih0, D_sum, Finset.mul_sum]
    have hdiv : (a + 2) / 2 + 1 = a / 2 + 2 := by omega
    rw [hdiv]
    have hsum1 :
        ∑ m ∈ Finset.range ((a + 1) / 2 + 1), D (C ((-1 : ℝ) ^ m * Dcoeff (a + 1) m) * D^[a + 1 - 2 * m] f) =
        ∑ m ∈ Finset.range (a / 2 + 2), C ((-1 : ℝ) ^ m * Dcoeff (a + 1) m) * D^[a + 2 - 2 * m] f := by
      have hcongr :
          ∑ m ∈ Finset.range ((a + 1) / 2 + 1), D (C ((-1 : ℝ) ^ m * Dcoeff (a + 1) m) * D^[a + 1 - 2 * m] f) =
          ∑ m ∈ Finset.range ((a + 1) / 2 + 1), C ((-1 : ℝ) ^ m * Dcoeff (a + 1) m) * D^[a + 2 - 2 * m] f := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have h2m : 2 * m ≤ a + 1 := by
          have := Finset.mem_range.mp hm
          omega
        rw [D_C_mul, ← Function.iterate_succ_apply' D (a + 1 - 2 * m) f,
          show (a + 1 - 2 * m).succ = a + 2 - 2 * m by omega]
      rw [hcongr]
      have hle : (a + 1) / 2 + 1 ≤ a / 2 + 2 := by omega
      refine Finset.sum_subset (Finset.range_mono hle) fun m _ hnot => ?_
      have hgt : a + 1 < 2 * m := by
        have := mt Finset.mem_range.mpr hnot
        omega
      simp [Dcoeff_eq_zero_of_gt hgt]
    rw [hsum1, Finset.sum_range_succ' (fun m => C ((-1 : ℝ) ^ m * Dcoeff (a + 1) m) * D^[a + 2 - 2 * m] f),
      Finset.sum_range_succ' (fun m => C ((-1 : ℝ) ^ m * Dcoeff (a + 2) m) * D^[a + 2 - 2 * m] f)]
    simp only [pow_zero, one_mul, Dcoeff_zero]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : 2 * j ≤ a := by
      have := Finset.mem_range.mp hj
      omega
    have hsub : a + 2 - 2 * (j + 1) = a - 2 * j := by omega
    rw [hsub, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    congr 2
    rw [← Dcoeff_recurrence a j hjle, pow_succ]
    ring

/-! ### Section 2: `expSq`, `expHalf`, `fSeries`, and Hermite Normal Ordering -/

noncomputable def expSq (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => if Even m then a ^ (m / 2) / ((m / 2).factorial : ℝ) else 0

noncomputable def expHalf : PowerSeries ℝ := expSq (1 / 2)

private lemma coeff_expHalf_two_mul (k : ℕ) :
    coeff (2 * k) expHalf = (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
  simp [expHalf, expSq]

private lemma coeff_expHalf_two_mul_add_one (k : ℕ) :
    coeff (2 * k + 1) expHalf = 0 := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [expHalf, expSq, hodd]

private lemma constantCoeff_expHalf : constantCoeff expHalf = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simpa using coeff_expHalf_two_mul 0

private lemma coeff_zero_expHalf : coeff 0 expHalf = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expHalf]

private lemma D_expSq (a : ℝ) : D (expSq a) = C (2 * a) * X * expSq a := by
  ext n
  rw [coeff_D, mul_assoc, coeff_C_mul]
  cases n with
  | zero =>
    simp [expSq, coeff_zero_X_mul]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [expSq, coeff_mk]
    by_cases hm : Even m
    · obtain ⟨k, rfl⟩ := hm
      have hev : Even (k + k + 1 + 1) := ⟨k + 1, by omega⟩
      have hev0 : Even (k + k) := ⟨k, rfl⟩
      rw [if_pos hev, if_pos hev0]
      have hd1 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have hd0 : (k + k) / 2 = k := by omega
      rw [hd1, hd0, Nat.factorial_succ, pow_succ]
      have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2]
      ring
    · have hnot : ¬ Even (m + 1 + 1) := fun ⟨k, hk⟩ => hm ⟨k - 1, by omega⟩
      rw [if_neg hnot, if_neg hm, zero_mul, mul_zero]

private lemma D_expHalf : D expHalf = X * expHalf := by
  have h := D_expSq (1 / 2)
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simpa [expHalf, h2] using h

private lemma add_one_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := add_one_mul_choose_eq n k
    have ih2 := add_one_mul_choose_eq n (k + 1)
    have h1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
    have h2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
      Nat.choose_succ_succ (n + 1) (k + 1)
    change (n + 2) * (n + 1).choose (k + 1) = (k + 2) * (n + 2).choose (k + 2)
    rw [h2]
    nlinarith [ih1, ih2, h1]

private lemma choose_mul_sub (k j : ℕ) (hj : j ≤ k) :
    (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
  have h1 := add_one_mul_choose_eq k (k - j)
  have h2 : k + 1 - j = k - j + 1 := by omega
  rw [h2, ← Nat.choose_symm (by omega : j ≤ k + 1), ← Nat.choose_symm hj]
  rw [h2]
  linarith [h1]

private lemma heOp_mul_expHalf : ∀ k f,
    heOp k (f * expHalf) =
      (∑ j ∈ Finset.range (k + 1), C ((k.choose j : ℕ) : ℝ) * X ^ (k - j) * D^[j] f) * expHalf
  | 0, f => by simp [heOp]
  | 1, f => by
    simp only [heOp, D_mul, D_expHalf, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      Function.iterate_zero, Function.iterate_one, id_eq, Nat.cast_one, map_one, one_mul]
    ring
  | k + 2, f => by
    have ih1 := heOp_mul_expHalf (k + 1) f
    have ih0 := heOp_mul_expHalf k f
    show D (heOp (k + 1) (f * expHalf)) - C ((k + 1 : ℕ) : ℝ) * heOp k (f * expHalf) =
      (∑ j ∈ Finset.range (k + 3), C (((k + 2).choose j : ℕ) : ℝ) * X ^ (k + 2 - j) * D^[j] f) * expHalf
    rw [ih1, ih0, D_mul, D_expHalf]
    set S1 := ∑ j ∈ Finset.range (k + 2), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j] f
    set S0 := ∑ j ∈ Finset.range (k + 1), C ((k.choose j : ℕ) : ℝ) * X ^ (k - j) * D^[j] f
    have hfactor : S1 * (X * expHalf) + expHalf * D S1 - C ((k + 1 : ℕ) : ℝ) * (S0 * expHalf) =
        (D S1 + X * S1 - C ((k + 1 : ℕ) : ℝ) * S0) * expHalf := by ring
    rw [hfactor]
    congr 1
    have hDS1 : D S1 =
        C ((k + 1 : ℕ) : ℝ) * S0 +
        ∑ j ∈ Finset.range (k + 2),
          C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f := by
      simp only [S1, S0, D_sum, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (k + 2),
          D (C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j] f) =
            C ((((k + 1).choose j * (k + 1 - j) : ℕ)) : ℝ) * X ^ (k - j) * D^[j] f +
            C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f := by
        intro j _
        rw [mul_assoc, D_C_mul, D_mul, D_X_pow, ← Function.iterate_succ_apply' D j f]
        have hsub : k + 1 - j - 1 = k - j := by omega
        rw [hsub]
        push_cast
        simp only [map_mul]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, mul_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [choose_mul_sub k j hjle]
      push_cast
      simp only [map_mul]
      ring
    rw [hDS1]
    rw [show C ((k + 1 : ℕ) : ℝ) * S0 +
        (∑ j ∈ Finset.range (k + 2), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) +
        X * S1 - C ((k + 1 : ℕ) : ℝ) * S0 =
      (∑ j ∈ Finset.range (k + 2), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) +
        X * S1 by ring]
    simp only [S1, Finset.mul_sum]
    rw [Finset.sum_range_succ (fun j => C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) (k + 1),
      Finset.sum_range_succ' (fun j => X * (C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j] f)) (k + 1),
      Finset.sum_range_succ (fun j => C (((k + 2).choose j : ℕ) : ℝ) * X ^ (k + 2 - j) * D^[j] f) (k + 2),
      Finset.sum_range_succ' (fun j => C (((k + 2).choose j : ℕ) : ℝ) * X ^ (k + 2 - j) * D^[j] f) (k + 1)]
    have hmid :
        (∑ j ∈ Finset.range (k + 1), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) +
        (∑ j ∈ Finset.range (k + 1), X * (C (((k + 1).choose (j + 1) : ℕ) : ℝ) * X ^ (k + 1 - (j + 1)) * D^[j + 1] f)) =
        ∑ j ∈ Finset.range (k + 1), C (((k + 2).choose (j + 1) : ℕ) : ℝ) * X ^ (k + 2 - (j + 1)) * D^[j + 1] f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : X * (X ^ (k - j) : PowerSeries ℝ) = X ^ (k + 1 - j) := by
        rw [← pow_succ', show k - j + 1 = k + 1 - j by omega]
      rw [show k + 2 - (j + 1) = k + 1 - j by omega,
        show k + 1 - (j + 1) = k - j by omega,
        show (k + 2).choose (j + 1) = (k + 1).choose j + (k + 1).choose (j + 1) from
          Nat.choose_succ_succ (k + 1) j]
      push_cast
      simp only [map_add]
      calc
        C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f +
            X * (C (((k + 1).choose (j + 1) : ℕ) : ℝ) * X ^ (k - j) * D^[j + 1] f)
            = C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f +
              C (((k + 1).choose (j + 1) : ℕ) : ℝ) * (X * X ^ (k - j)) * D^[j + 1] f := by ring
        _ = (C (((k + 1).choose j : ℕ) : ℝ) + C (((k + 1).choose (j + 1) : ℕ) : ℝ)) *
              X ^ (k + 1 - j) * D^[j + 1] f := by rw [hpow]; ring
    have htop : C (((k + 1).choose (k + 1) : ℕ) : ℝ) * X ^ (k + 1 - (k + 1)) * D^[k + 1 + 1] f =
        C (((k + 2).choose (k + 2) : ℕ) : ℝ) * X ^ (k + 2 - (k + 2)) * D^[k + 2] f := by
      simp
    have hbot : X * (C (((k + 1).choose 0 : ℕ) : ℝ) * X ^ (k + 1 - 0) * D^[0] f) =
        C (((k + 2).choose 0 : ℕ) : ℝ) * X ^ (k + 2 - 0) * D^[0] f := by
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, map_one, one_mul,
        Function.iterate_zero, id_eq]
      rw [← mul_assoc, ← pow_succ']
    calc
      (∑ j ∈ Finset.range (k + 1), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) +
          C (((k + 1).choose (k + 1) : ℕ) : ℝ) * X ^ (k + 1 - (k + 1)) * D^[k + 1 + 1] f +
          ((∑ j ∈ Finset.range (k + 1),
              X * (C (((k + 1).choose (j + 1) : ℕ) : ℝ) * X ^ (k + 1 - (j + 1)) * D^[j + 1] f)) +
            X * (C (((k + 1).choose 0 : ℕ) : ℝ) * X ^ (k + 1 - 0) * D^[0] f))
          = ((∑ j ∈ Finset.range (k + 1), C (((k + 1).choose j : ℕ) : ℝ) * X ^ (k + 1 - j) * D^[j + 1] f) +
              (∑ j ∈ Finset.range (k + 1),
                X * (C (((k + 1).choose (j + 1) : ℕ) : ℝ) * X ^ (k + 1 - (j + 1)) * D^[j + 1] f))) +
            X * (C (((k + 1).choose 0 : ℕ) : ℝ) * X ^ (k + 1 - 0) * D^[0] f) +
            C (((k + 1).choose (k + 1) : ℕ) : ℝ) * X ^ (k + 1 - (k + 1)) * D^[k + 1 + 1] f := by ring
      _ = (∑ j ∈ Finset.range (k + 1), C (((k + 2).choose (j + 1) : ℕ) : ℝ) * X ^ (k + 2 - (j + 1)) * D^[j + 1] f) +
            C (((k + 2).choose 0 : ℕ) : ℝ) * X ^ (k + 2 - 0) * D^[0] f +
            C (((k + 2).choose (k + 2) : ℕ) : ℝ) * X ^ (k + 2 - (k + 2)) * D^[k + 2] f := by
          rw [hmid, htop, hbot]

noncomputable def fSeries (m : ℕ) : PowerSeries ℝ :=
  C ((m.factorial : ℝ)⁻¹) * (X ^ m * expHalf)

private lemma heOp_fSeries (k m : ℕ) :
    heOp k (fSeries m) =
      (∑ j ∈ Finset.range (min k m + 1),
        C (((k.choose j : ℕ) : ℝ) / ((m - j).factorial : ℝ)) * X ^ (k + m - 2 * j)) * expHalf := by
  unfold fSeries
  rw [heOp_C_mul, heOp_mul_expHalf, ← mul_assoc, Finset.mul_sum]
  congr 1
  have hsub : min k m + 1 ≤ k + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    have hjk : j ≤ k := by
      have := Finset.mem_range.mp hj
      omega
    rw [iterate_D_X_pow, if_pos hjle]
    have hmne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp : k - j + (m - j) = k + m - 2 * j := by omega
    calc
      C ((m.factorial : ℝ)⁻¹) * (C ((k.choose j : ℕ) : ℝ) * X ^ (k - j) *
          (C ((m.factorial : ℝ) / ((m - j).factorial : ℝ)) * X ^ (m - j)))
          = C ((m.factorial : ℝ)⁻¹ * ((k.choose j : ℕ) : ℝ) *
              ((m.factorial : ℝ) / ((m - j).factorial : ℝ))) * (X ^ (k - j) * X ^ (m - j)) := by
            simp only [map_mul]; ring
      _ = C (((k.choose j : ℕ) : ℝ) / ((m - j).factorial : ℝ)) * X ^ (k + m - 2 * j) := by
            rw [← pow_add, hexp]
            congr 2
            field_simp [hmne]
  · intro j hj hnot
    have hgt : ¬ j ≤ m := by
      have h1 := Finset.mem_range.mp hj
      have h2 := mt Finset.mem_range.mpr hnot
      omega
    rw [iterate_D_X_pow, if_neg hgt, mul_zero, mul_zero]

/-! ### Section 3: GUE Laplace Series `uSeries` and Normal-Ordering Identifications -/

noncomputable def uPoly (M : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range M, C (((M.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ)) * X ^ (2 * k)

noncomputable def uSeries (M : ℕ) : PowerSeries ℝ :=
  uPoly M * expHalf

private lemma uPoly_zero : uPoly 0 = 0 := by simp [uPoly]

private lemma uSeries_zero : uSeries 0 = 0 := by simp [uSeries, uPoly_zero]

private lemma uSeries_one : uSeries 1 = expHalf := by
  simp [uSeries, uPoly]

private lemma heOp_fSeries_self (M : ℕ) :
    heOp M (fSeries M) = uSeries (M + 1) - uSeries M := by
  rw [heOp_fSeries, uSeries, uSeries, ← sub_mul]
  congr 1
  simp only [min_self, uPoly]
  have h1 :
      ∑ j ∈ Finset.range (M + 1), C (((M.choose j : ℕ) : ℝ) / ((M - j).factorial : ℝ)) * X ^ (M + M - 2 * j) =
      ∑ i ∈ Finset.range (M + 1), C (((M.choose i : ℕ) : ℝ) / (i.factorial : ℝ)) * X ^ (2 * i) := by
    rw [← Finset.sum_range_reflect (fun i => C (((M.choose i : ℕ) : ℝ) / (i.factorial : ℝ)) * X ^ (2 * i)) (M + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show M + 1 - 1 - j = M - j by omega, Nat.choose_symm hjle,
      show M + M - 2 * j = 2 * (M - j) by omega]
  rw [h1]
  have huM :
      ∑ k ∈ Finset.range M, C (((M.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ)) * X ^ (2 * k) =
      ∑ k ∈ Finset.range (M + 1), C (((M.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ)) * X ^ (2 * k) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : M < M + 1)]
    simp
  rw [huM, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, ← map_sub]
  congr 2
  rw [Nat.choose_succ_succ M i]
  push_cast
  ring

private lemma heOp_succ_fSeries (M : ℕ) :
    heOp (M + 1) (fSeries M) = X * uSeries (M + 1) := by
  rw [heOp_fSeries, uSeries, ← mul_assoc]
  congr 1
  simp only [show min (M + 1) M = M by omega, uPoly, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => X * (C ((((M + 1).choose (i + 1) : ℕ) : ℝ) / (i.factorial : ℝ)) * X ^ (2 * i))) (M + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : M + 1 - 1 - j = M - j := by omega
  rw [hidx]
  have hsym : (M + 1).choose (M - j + 1) = (M + 1).choose j := by
    rw [← Nat.choose_symm (by omega : j ≤ M + 1), show M + 1 - j = M - j + 1 by omega]
  rw [hsym, show M + 1 + M - 2 * j = 2 * (M - j) + 1 by omega, pow_succ']
  ring

private lemma uSeries_eq_heOp_fSeries (M : ℕ) (hM : 2 ≤ M) :
    uSeries M =
      C (M : ℝ) * heOp (M - 1) (fSeries (M - 1)) -
        C ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) * heOp (M - 2) (fSeries M) := by
  rw [heOp_fSeries, heOp_fSeries, uSeries, ← mul_assoc, ← mul_assoc, ← sub_mul]
  congr 1
  simp only [min_self, show min (M - 2) M = M - 2 by omega, uPoly, Finset.mul_sum]
  have hA :
      ∑ j ∈ Finset.range (M - 1 + 1),
        C (M : ℝ) * (C ((((M - 1).choose j : ℕ) : ℝ) / ((M - 1 - j).factorial : ℝ)) * X ^ (M - 1 + (M - 1) - 2 * j)) =
      ∑ i ∈ Finset.range M,
        C ((M : ℝ) * (((M - 1).choose i : ℕ) : ℝ) / (i.factorial : ℝ)) * X ^ (2 * i) := by
    rw [show M - 1 + 1 = M by omega,
      ← Finset.sum_range_reflect (fun i => C ((M : ℝ) * (((M - 1).choose i : ℕ) : ℝ) / (i.factorial : ℝ)) * X ^ (2 * i)) M]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ M - 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [Nat.choose_symm hjle,
      show M - 1 + (M - 1) - 2 * j = 2 * (M - 1 - j) by omega, ← mul_assoc, ← map_mul]
    congr 2
    ring
  have hB :
      ∑ j ∈ Finset.range (M - 2 + 1),
        C ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) *
          (C ((((M - 2).choose j : ℕ) : ℝ) / ((M - j).factorial : ℝ)) * X ^ (M - 2 + M - 2 * j)) =
      ∑ i ∈ Finset.range M,
        (if 1 ≤ i then
          C ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * (((M - 2).choose (i - 1) : ℕ) : ℝ) / ((i + 1).factorial : ℝ)) * X ^ (2 * i)
        else 0) := by
    have hsplitM :
        ∑ i ∈ Finset.range M,
          (if 1 ≤ i then
            C ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * (((M - 2).choose (i - 1) : ℕ) : ℝ) / ((i + 1).factorial : ℝ)) * X ^ (2 * i)
          else 0) =
        ∑ k ∈ Finset.range (M - 1),
          C ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * (((M - 2).choose k : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) * X ^ (2 * (k + 1)) := by
      conv_lhs => arg 1; rw [show M = (M - 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
    rw [hsplitM, show M - 2 + 1 = M - 1 by omega,
      ← Finset.sum_range_reflect
        (fun k => C ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * (((M - 2).choose k : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) * X ^ (2 * (k + 1))) (M - 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ M - 2 := by
      have := Finset.mem_range.mp hj
      omega
    have hidx : M - 1 - 1 - j = M - 2 - j := by omega
    rw [hidx, Nat.choose_symm hjle,
      show M - 2 - j + 2 = M - j by omega,
      show M - 2 + M - 2 * j = 2 * (M - 2 - j + 1) by omega, ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [hA, hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiM : i < M := Finset.mem_range.mp hi
  cases i with
  | zero =>
    simp [Nat.choose_one_right]
  | succ k =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, ← sub_mul, ← map_sub]
    congr 2
    have habs1 : (M - 1) * (M - 2).choose k = (k + 1) * (M - 1).choose (k + 1) := by
      have h := add_one_mul_choose_eq (M - 2) k
      rw [show M - 2 + 1 = M - 1 by omega] at h
      exact h
    have habs2 : M * (M - 1).choose (k + 1) = (k + 2) * M.choose (k + 2) := by
      have h := add_one_mul_choose_eq (M - 1) (k + 1)
      rw [show M - 1 + 1 = M by omega] at h
      exact h
    have habs1R : ((M - 1 : ℕ) : ℝ) * (((M - 2).choose k : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (((M - 1).choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast habs1
    have habs2R : (M : ℝ) * (((M - 1).choose (k + 1) : ℕ) : ℝ) =
        ((k + 2 : ℕ) : ℝ) * ((M.choose (k + 2) : ℕ) : ℝ) := by exact_mod_cast habs2
    have hch : M.choose (k + 1 + 1) = M.choose (k + 2) := rfl
    rw [hch, Nat.factorial_succ (k + 1)]
    have hne1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at habs1R habs2R ⊢
    field_simp [hne1, hne2]
    nlinarith [habs1R, habs2R]

/-! ### Section 4: `gSeries`, Differential Equations, Factorial Matching, and `vSeries` Collapse -/

noncomputable def gSeries (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun d =>
    if n - 1 ≤ d ∧ Even (d - (n - 1)) then gCoeff n ((d - (n - 1)) / 2) else 0

private lemma coeff_gSeries (n k : ℕ) :
    coeff (n - 1 + 2 * k) (gSeries n) = gCoeff n k := by
  unfold gSeries
  rw [coeff_mk, if_pos ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact ⟨k, by omega⟩⟩]
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma coeff_gSeries_of_lt {n d : ℕ} (h : d < n - 1) :
    coeff d (gSeries n) = 0 := by
  unfold gSeries
  rw [coeff_mk, if_neg (fun hc => by omega)]

private lemma coeff_gSeries_of_odd {n d : ℕ} (h : ¬ Even (d - (n - 1))) :
    coeff d (gSeries n) = 0 := by
  unfold gSeries
  rw [coeff_mk, if_neg (fun hc => h hc.2)]

private lemma gCoeff_zero (n : ℕ) : gCoeff n 0 = 1 / ((n - 1).factorial : ℝ) := by
  simp [gCoeff]

private lemma gCoeff_recurrence (n k : ℕ) (hn : 1 ≤ n) :
    ((n + 2 * k + 1 : ℕ) : ℝ) * gCoeff n (k + 1) - 2 * gCoeff n k =
      ((n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * ((n - 1).factorial : ℝ)) := by
  unfold gCoeff
  set T : ℕ → ℕ → ℝ := fun a j =>
    1 / ((2 : ℝ) ^ (a - j) * ((a - j).factorial : ℝ) *
      ((n - 1).factorial : ℝ) * ∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ))
  change ((n + 2 * k + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 2), T (k + 1) j) -
      2 * (∑ j ∈ Finset.range (k + 1), T k j) = _
  rw [Finset.mul_sum]
  have hsplit : ∀ j ∈ Finset.range (k + 2),
      ((n + 2 * k + 1 : ℕ) : ℝ) * T (k + 1) j =
        (2 * ((k + 1 - j : ℕ) : ℝ)) * T (k + 1) j +
        ((n - 1 + 2 * j : ℕ) : ℝ) * T (k + 1) j := by
    intro j hj
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat : 2 * (k + 1 - j) + (n - 1 + 2 * j) = n + 2 * k + 1 := by omega
    have hreal : (2 * ((k + 1 - j : ℕ) : ℝ)) + ((n - 1 + 2 * j : ℕ) : ℝ) = ((n + 2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [← add_mul, hreal]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hS1 :
      ∑ j ∈ Finset.range (k + 2), (2 * ((k + 1 - j : ℕ) : ℝ)) * T (k + 1) j =
      ∑ j ∈ Finset.range (k + 1), T k j := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - j = (k - j) + 1 := by omega
    simp only [T, hsub, pow_succ, Nat.factorial_succ]
    have hne1 : ((k - j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (2 : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne4 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : (∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ => by positivity
    push_cast
    field_simp [hne1, hne2, hne3, hne4, hne5]
  have hS2 :
      ∑ j ∈ Finset.range (k + 2), ((n - 1 + 2 * j : ℕ) : ℝ) * T (k + 1) j =
      ((n - 1 : ℕ) : ℝ) * T (k + 1) 0 + ∑ j ∈ Finset.range (k + 1), T k j := by
    rw [Finset.sum_range_succ' (fun j => ((n - 1 + 2 * j : ℕ) : ℝ) * T (k + 1) j) (k + 1), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, Finset.prod_range_succ, Nat.add_sub_add_right]
    have hidx : n - 1 + 2 * (j + 1) = n + 2 * j + 1 := by omega
    rw [hidx]
    have hne1 : ((n + 2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (2 : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne4 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : (∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ => by positivity
    field_simp [hne1, hne2, hne3, hne4, hne5]
  rw [hS1, hS2]
  simp only [T, Nat.sub_zero, Finset.range_zero, Finset.prod_empty, mul_one]
  ring

private lemma coeff_X_pow_mul : ∀ m d (f : PowerSeries ℝ),
    coeff d (X ^ m * f) = if m ≤ d then coeff (d - m) f else 0
  | 0, d, f => by simp
  | m + 1, 0, f => by
    rw [pow_succ', mul_assoc, coeff_zero_X_mul, if_neg (by omega)]
  | m + 1, d + 1, f => by
    rw [pow_succ', mul_assoc, coeff_succ_X_mul, coeff_X_pow_mul m d f]
    simp

private lemma D_sub_two_X_gSeries_one :
    D (gSeries 1) - C 2 * X * gSeries 1 = 0 := by
  ext d
  simp only [map_sub, coeff_D, mul_assoc, coeff_C_mul, map_zero]
  cases d with
  | zero =>
    have hodd : ¬ Even (0 + 1 - (1 - 1)) := by decide
    rw [coeff_zero_X_mul, coeff_gSeries_of_odd hodd]
    ring
  | succ m =>
    rw [coeff_succ_X_mul]
    by_cases hm : Even m
    · obtain ⟨k, rfl⟩ := hm
      have h2k : k + k = 2 * k := by omega
      rw [h2k]
      have h1 : coeff (2 * k + 1 + 1) (gSeries 1) = gCoeff 1 (k + 1) := by
        rw [show 2 * k + 1 + 1 = 1 - 1 + 2 * (k + 1) by omega]
        exact coeff_gSeries 1 (k + 1)
      have h0 : coeff (2 * k) (gSeries 1) = gCoeff 1 k := by
        simpa using coeff_gSeries 1 k
      rw [h1, h0]
      have hrec := gCoeff_recurrence 1 k (le_refl 1)
      simp only [Nat.sub_self, Nat.cast_zero, zero_div] at hrec
      rw [show 2 * k + 1 + 1 = 1 + 2 * k + 1 by omega]
      linarith
    · have hnot1 : ¬ Even (m + 1 + 1) := fun ⟨k, hk⟩ => hm ⟨k - 1, by omega⟩
      rw [coeff_gSeries_of_odd (by simpa using hnot1), coeff_gSeries_of_odd (by simpa using hm)]
      ring

private lemma D_sub_two_X_gSeries (n : ℕ) (hn : 2 ≤ n) :
    D (gSeries n) - C 2 * X * gSeries n = fSeries (n - 2) := by
  ext d
  simp only [map_sub, coeff_D, mul_assoc, coeff_C_mul, fSeries]
  by_cases hd : d < n - 2
  · have h1 : coeff (d + 1) (gSeries n) = 0 := coeff_gSeries_of_lt (by omega)
    have hX : coeff d (X * gSeries n) = 0 := by
      cases d with
      | zero => exact coeff_zero_X_mul _
      | succ m =>
        rw [coeff_succ_X_mul]
        exact coeff_gSeries_of_lt (by omega)
    have hf : coeff d (X ^ (n - 2) * expHalf) = 0 := by
      rw [coeff_X_pow_mul, if_neg (by omega)]
    rw [h1, hX, hf]
    ring
  · obtain ⟨s, rfl⟩ : ∃ s, d = n - 2 + s := ⟨d - (n - 2), by omega⟩
    have hf : coeff (n - 2 + s) (X ^ (n - 2) * expHalf) = coeff s expHalf := by
      rw [coeff_X_pow_mul, if_pos (by omega), Nat.add_sub_cancel_left]
    rw [hf]
    cases s with
    | zero =>
      have h1 : coeff (n - 2 + 0 + 1) (gSeries n) = gCoeff n 0 := by
        rw [show n - 2 + 0 + 1 = n - 1 + 2 * 0 by omega]
        exact coeff_gSeries n 0
      have hX : coeff (n - 2 + 0) (X * gSeries n) = 0 := by
        cases h : n - 2 with
        | zero => simp [coeff_zero_X_mul]
        | succ m =>
          rw [add_zero, coeff_succ_X_mul]
          exact coeff_gSeries_of_lt (by omega)
      rw [h1, hX, gCoeff_zero, coeff_zero_expHalf]
      have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show n - 2 + 0 + 1 = n - 1 by omega, hfac]
      push_cast
      field_simp [hne1, hne2]
      ring
    | succ t =>
      by_cases ht : Odd t
      · obtain ⟨k, rfl⟩ := ht
        have h1 : coeff (n - 2 + (2 * k + 1 + 1) + 1) (gSeries n) = gCoeff n (k + 1) := by
          rw [show n - 2 + (2 * k + 1 + 1) + 1 = n - 1 + 2 * (k + 1) by omega]
          exact coeff_gSeries n (k + 1)
        have hX : coeff (n - 2 + (2 * k + 1 + 1)) (X * gSeries n) = gCoeff n k := by
          rw [show n - 2 + (2 * k + 1 + 1) = (n - 1 + 2 * k) + 1 by omega, coeff_succ_X_mul]
          exact coeff_gSeries n k
        have hE : coeff (2 * k + 1 + 1) expHalf = (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
          exact coeff_expHalf_two_mul (k + 1)
        rw [h1, hX, hE]
        have hrec := gCoeff_recurrence n k (by omega)
        have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
          rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
        have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne4 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
        have hdeg : n - 2 + (2 * k + 1 + 1) + 1 = n + 2 * k + 1 := by omega
        rw [hdeg]
        calc
          gCoeff n (k + 1) * ((n + 2 * k + 1 : ℕ) : ℝ) - 2 * gCoeff n k
              = ((n + 2 * k + 1 : ℕ) : ℝ) * gCoeff n (k + 1) - 2 * gCoeff n k := by ring
          _ = ((n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * ((n - 1).factorial : ℝ)) := hrec
          _ = ((n - 2).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              rw [hfac, one_div, inv_pow]
              push_cast
              field_simp [hne1, hne2, hne3, hne4]
      · obtain ⟨k, rfl⟩ : Even t := Nat.not_odd_iff_even.mp ht
        have h2k : k + k = 2 * k := by omega
        rw [h2k]
        have hodd1 : ¬ Even (n - 2 + (2 * k + 1) + 1 - (n - 1)) := by
          rw [show n - 2 + (2 * k + 1) + 1 - (n - 1) = 2 * k + 1 by omega]
          exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        have h1 : coeff (n - 2 + (2 * k + 1) + 1) (gSeries n) = 0 := coeff_gSeries_of_odd hodd1
        have hX : coeff (n - 2 + (2 * k + 1)) (X * gSeries n) = 0 := by
          rw [show n - 2 + (2 * k + 1) = (n - 2 + 2 * k) + 1 by omega, coeff_succ_X_mul]
          cases k with
          | zero => exact coeff_gSeries_of_lt (by omega)
          | succ k' =>
            have hodd2 : ¬ Even (n - 2 + 2 * (k' + 1) - (n - 1)) := by
              rw [show n - 2 + 2 * (k' + 1) - (n - 1) = 2 * k' + 1 by omega]
              exact Nat.not_even_iff_odd.mpr ⟨k', rfl⟩
            exact coeff_gSeries_of_odd hodd2
        rw [h1, hX, coeff_expHalf_two_mul_add_one k]
        ring

private lemma eq_zero_of_D_sub_two_X_eq_zero {h : PowerSeries ℝ}
    (hD : D h - C 2 * X * h = 0) (h0 : constantCoeff h = 0) : h = 0 := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, h0, map_zero]
    | succ m =>
      have hc := congr_arg (coeff m) hD
      simp only [map_sub, coeff_D, mul_assoc, coeff_C_mul, map_zero] at hc
      have hX : coeff m (X * h) = 0 := by
        cases m with
        | zero => exact coeff_zero_X_mul _
        | succ m' =>
          rw [coeff_succ_X_mul, ih m' (by omega), map_zero]
      rw [hX, mul_zero, sub_zero] at hc
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have := mul_eq_zero.mp hc
      exact this.resolve_right hne

private lemma gSeries_add_two (n : ℕ) (hn : 1 ≤ n) :
    gSeries (n + 2) = C ((n : ℝ)⁻¹) * gSeries n - C ((n : ℝ)⁻¹) * fSeries (n - 1) := by
  suffices h : gSeries (n + 2) - (C ((n : ℝ)⁻¹) * gSeries n - C ((n : ℝ)⁻¹) * fSeries (n - 1)) = 0 by
    exact sub_eq_zero.mp h
  apply eq_zero_of_D_sub_two_X_eq_zero
  · have hD1 : D (gSeries (n + 2)) - C 2 * X * gSeries (n + 2) = fSeries n :=
      D_sub_two_X_gSeries (n + 2) (by omega)
    have hDf : D (fSeries (n - 1)) - C 2 * X * fSeries (n - 1) =
        (if 2 ≤ n then C ((n - 1 : ℕ) : ℝ) * C (((n - 1).factorial : ℝ)⁻¹) * (X ^ (n - 2) * expHalf) else 0) -
        C (n : ℝ) * fSeries n := by
      unfold fSeries
      rw [D_C_mul, D_mul, D_X_pow, D_expHalf]
      have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have hnat : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          rw [Nat.factorial_succ, show n - 1 + 1 = n by omega]
        exact_mod_cast hnat
      have hne1 : (n : ℝ) ≠ 0 := by positivity
      have hne2 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hCn : C (n : ℝ) * C ((n.factorial : ℝ)⁻¹) = C (((n - 1).factorial : ℝ)⁻¹) := by
        rw [← map_mul, hfac]
        congr 1
        field_simp [hne1, hne2]
      have hpow : (X : PowerSeries ℝ) ^ (n - 1) * X = X ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      split_ifs with hn2
      · rw [show n - 1 - 1 = n - 2 by omega]
        calc
          C (((n - 1).factorial : ℝ)⁻¹) *
              (X ^ (n - 1) * (X * expHalf) + expHalf * (C ((n - 1 : ℕ) : ℝ) * X ^ (n - 2))) -
              C 2 * X * (C (((n - 1).factorial : ℝ)⁻¹) * (X ^ (n - 1) * expHalf))
              = C ((n - 1 : ℕ) : ℝ) * C (((n - 1).factorial : ℝ)⁻¹) * (X ^ (n - 2) * expHalf) -
                C (((n - 1).factorial : ℝ)⁻¹) * ((X ^ (n - 1) * X) * expHalf) := by rw [C_two]; ring
          _ = C ((n - 1 : ℕ) : ℝ) * C (((n - 1).factorial : ℝ)⁻¹) * (X ^ (n - 2) * expHalf) -
                C (n : ℝ) * (C ((n.factorial : ℝ)⁻¹) * (X ^ n * expHalf)) := by
              rw [hpow, ← mul_assoc (C (n : ℝ)), hCn]
      · have hn1 : n = 1 := by omega
        subst hn1
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul,
          Nat.cast_one, map_one, pow_one, Nat.factorial_zero, Nat.factorial_one, inv_one, C_two]
        ring
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hCinv : C ((n : ℝ)⁻¹) * C (n : ℝ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have hlin : D (gSeries (n + 2) - (C ((n : ℝ)⁻¹) * gSeries n - C ((n : ℝ)⁻¹) * fSeries (n - 1))) -
        C 2 * X * (gSeries (n + 2) - (C ((n : ℝ)⁻¹) * gSeries n - C ((n : ℝ)⁻¹) * fSeries (n - 1))) =
        (D (gSeries (n + 2)) - C 2 * X * gSeries (n + 2)) -
        C ((n : ℝ)⁻¹) * (D (gSeries n) - C 2 * X * gSeries n) +
        C ((n : ℝ)⁻¹) * (D (fSeries (n - 1)) - C 2 * X * fSeries (n - 1)) := by
      simp only [D_sub, D_C_mul]
      ring
    rw [hlin, hD1, hDf]
    by_cases hn2 : 2 ≤ n
    · rw [if_pos hn2, D_sub_two_X_gSeries n hn2]
      have hfac : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
        push_cast
        have : (n - 2 : ℕ) + 1 = n - 1 := by omega
        have hR : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcoef : C ((n - 1 : ℕ) : ℝ) * C (((n - 1).factorial : ℝ)⁻¹) = C (((n - 2).factorial : ℝ)⁻¹) := by
        rw [← map_mul, hfac]
        congr 1
        field_simp [hne1, hne2]
      rw [hcoef]
      have hf2 : C (((n - 2).factorial : ℝ)⁻¹) * (X ^ (n - 2) * expHalf) = fSeries (n - 2) := rfl
      rw [hf2, mul_sub, ← mul_assoc, hCinv, one_mul]
      ring
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [if_neg (by omega), D_sub_two_X_gSeries_one]
      simp only [Nat.cast_one, inv_one, map_one, mul_zero, sub_zero, zero_sub, one_mul, add_neg_cancel]
  · simp only [map_sub, map_mul, constantCoeff_C]
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply]
    have hg2 : coeff 0 (gSeries (n + 2)) = 0 := coeff_gSeries_of_lt (by omega)
    rw [hg2]
    by_cases hn2 : 2 ≤ n
    · have hg : coeff 0 (gSeries n) = 0 := coeff_gSeries_of_lt (by omega)
      have hf : coeff 0 (fSeries (n - 1)) = 0 := by
        unfold fSeries
        rw [coeff_C_mul, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rw [coeff_X_pow, if_neg (by omega), zero_mul, mul_zero]
      rw [hg, hf]
      ring
    · have hn1 : n = 1 := by omega
      subst hn1
      have hg : coeff 0 (gSeries 1) = 1 := by
        simpa [gCoeff_zero] using coeff_gSeries 1 0
      have hf : coeff 0 (fSeries 0) = 1 := by
        unfold fSeries
        simp [constantCoeff_expHalf]
      rw [hg, hf]
      ring

private lemma factorial_mul_coeff_heOp (a s r : ℕ) (γ : ℕ → ℝ) (F : PowerSeries ℝ)
    (hF : ∀ d, coeff d F =
      if a + 2 * s ≤ d ∧ Even (d - (a + 2 * s)) then γ ((d - (a + 2 * s)) / 2) else 0) :
    ((2 * r).factorial : ℝ) * coeff (2 * r) (heOp a F) =
      if s ≤ r then
        (-1 : ℝ) ^ s * (-1 : ℝ) ^ r *
          ∑ k ∈ Finset.range (r - s + 1),
            Dcoeff a (r - s - k) * ((-1 : ℝ) ^ k * (((a + 2 * s + 2 * k).factorial : ℝ) * γ k))
      else 0 := by
  rw [heOp_eq_sum, map_sum, Finset.mul_sum]
  split_ifs with hsr
  · set M := max (a / 2) (r - s) + 1
    have hLHS :
        ∑ m ∈ Finset.range (a / 2 + 1),
          ((2 * r).factorial : ℝ) * coeff (2 * r) (C ((-1 : ℝ) ^ m * Dcoeff a m) * D^[a - 2 * m] F) =
        ∑ m ∈ Finset.range M,
          ((2 * r).factorial : ℝ) * coeff (2 * r) (C ((-1 : ℝ) ^ m * Dcoeff a m) * D^[a - 2 * m] F) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot => ?_
      have hgt : a < 2 * m := by
        have := mt Finset.mem_range.mpr hnot
        omega
      simp [Dcoeff_eq_zero_of_gt hgt]
    have hRHS :
        ∑ m ∈ Finset.range M,
          ((2 * r).factorial : ℝ) * coeff (2 * r) (C ((-1 : ℝ) ^ m * Dcoeff a m) * D^[a - 2 * m] F) =
        ∑ m ∈ Finset.range (r - s + 1),
          (-1 : ℝ) ^ m * Dcoeff a m * (((2 * r + a - 2 * m).factorial : ℝ) * γ (r - s - m)) := by
      rw [← Finset.sum_subset (Finset.range_mono (show r - s + 1 ≤ M by omega))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmrs : m ≤ r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        by_cases h2m : 2 * m ≤ a
        · rw [coeff_C_mul, coeff_D_iterate, hF]
          have hle : a + 2 * s ≤ 2 * r + (a - 2 * m) := by omega
          have hsub : 2 * r + (a - 2 * m) - (a + 2 * s) = 2 * (r - s - m) := by omega
          have hev : Even (2 * r + (a - 2 * m) - (a + 2 * s)) := ⟨r - s - m, by omega⟩
          rw [if_pos ⟨hle, hev⟩, hsub, Nat.mul_div_cancel_left _ (by omega)]
          have hfac : (2 * r).factorial * (2 * r + 1).ascFactorial (a - 2 * m) = (2 * r + (a - 2 * m)).factorial :=
            factorial_mul_ascFactorial (2 * r) (a - 2 * m)
          have hfacR : ((2 * r).factorial : ℝ) * (((2 * r + 1).ascFactorial (a - 2 * m) : ℕ) : ℝ) =
              ((2 * r + (a - 2 * m)).factorial : ℝ) := by exact_mod_cast hfac
          rw [show 2 * r + a - 2 * m = 2 * r + (a - 2 * m) by omega]
          calc
            ((2 * r).factorial : ℝ) * ((-1 : ℝ) ^ m * Dcoeff a m *
                ((((2 * r + 1).ascFactorial (a - 2 * m) : ℕ) : ℝ) * γ (r - s - m)))
                = (-1 : ℝ) ^ m * Dcoeff a m *
                  ((((2 * r).factorial : ℝ) * (((2 * r + 1).ascFactorial (a - 2 * m) : ℕ) : ℝ)) * γ (r - s - m)) := by ring
            _ = (-1 : ℝ) ^ m * Dcoeff a m * (((2 * r + (a - 2 * m)).factorial : ℝ) * γ (r - s - m)) := by rw [hfacR]
        · have hgt : a < 2 * m := by omega
          simp [Dcoeff_eq_zero_of_gt hgt]
      · intro m _ hnot
        have hmgt : r - s < m := by
          have := mt Finset.mem_range.mpr hnot
          omega
        by_cases h2m : 2 * m ≤ a
        · rw [coeff_C_mul, coeff_D_iterate, hF]
          have hnotle : ¬ (a + 2 * s ≤ 2 * r + (a - 2 * m)) := by omega
          simp [hnotle]
        · simp [Dcoeff_eq_zero_of_gt (by omega : a < 2 * m)]
    rw [hLHS, hRHS, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun k =>
        (-1 : ℝ) ^ s * (-1 : ℝ) ^ r *
          (Dcoeff a (r - s - k) * ((-1 : ℝ) ^ k * (((a + 2 * s + 2 * k).factorial : ℝ) * γ k)))) (r - s + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmrs : m ≤ r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx1 : r - s + 1 - 1 - m = r - s - m := by omega
    have hidx2 : r - s - (r - s - m) = m := by omega
    have hidx3 : a + 2 * s + 2 * (r - s - m) = 2 * r + a - 2 * m := by omega
    rw [hidx1, hidx2, hidx3]
    have hsgn : (-1 : ℝ) ^ s * (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - s - m) = (-1 : ℝ) ^ m := by
      have hexp : s + r + (r - s - m) = m + 2 * (r - m) := by omega
      rw [← pow_add, ← pow_add, hexp, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ m * Dcoeff a m * (((2 * r + a - 2 * m).factorial : ℝ) * γ (r - s - m))
          = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - s - m)) *
            Dcoeff a m * (((2 * r + a - 2 * m).factorial : ℝ) * γ (r - s - m)) := by rw [hsgn]
      _ = (-1 : ℝ) ^ s * (-1 : ℝ) ^ r *
            (Dcoeff a m * ((-1 : ℝ) ^ (r - s - m) * (((2 * r + a - 2 * m).factorial : ℝ) * γ (r - s - m)))) := by ring
  · refine Finset.sum_eq_zero fun m hm => ?_
    have h2m : 2 * m ≤ a := by
      have := Finset.mem_range.mp hm
      omega
    rw [coeff_C_mul, coeff_D_iterate, hF]
    have hnotle : ¬ (a + 2 * s ≤ 2 * r + (a - 2 * m)) := by omega
    simp [hnotle]

noncomputable def vSeries (n : ℕ) : PowerSeries ℝ :=
  C (n : ℝ) * heOp (n - 1) (gSeries n) -
  (if 2 ≤ n then C (2 * ((n - 1 : ℕ) : ℝ)) * heOp (n - 2) (X * gSeries n) else 0) +
  (if 3 ≤ n then C ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * heOp (n - 3) (gSeries (n + 2)) else 0)

private lemma momentFormula_eq_factorial_mul_coeff_vSeries (n : ℕ) (_hn : 1 ≤ n) (r : ℕ) :
    momentFormula n r = ((2 * r).factorial : ℝ) * coeff (2 * r) (vSeries n) := by
  unfold momentFormula wishartSum vSeries
  simp only [map_add, map_sub]
  have h0 : ((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 1) (gSeries n)) =
      (-1 : ℝ) ^ r * ∑ k ∈ Finset.range (r + 1),
        Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k * (((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k)) := by
    have h := factorial_mul_coeff_heOp (n - 1) 0 r (gCoeff n) (gSeries n) (by
      intro d; simp [gSeries])
    simpa using h
  have h1 : 2 ≤ n → ((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 2) (X * gSeries n)) =
      if 1 ≤ r then
        -((-1 : ℝ) ^ r * ∑ k ∈ Finset.range r,
          Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k * (((n + 2 * k).factorial : ℝ) * gCoeff n k)))
      else 0 := by
    intro hn2
    have h := factorial_mul_coeff_heOp (n - 2) 1 r (gCoeff n) (X * gSeries n) (by
      intro d
      have hidx : n - 2 + 2 * 1 = n := by omega
      rw [hidx]
      cases d with
      | zero =>
        rw [coeff_zero_X_mul, if_neg (by omega)]
      | succ m =>
        rw [coeff_succ_X_mul]
        simp only [gSeries, coeff_mk]
        have heq2 : m + 1 - n = m - (n - 1) := by omega
        rw [heq2]
        by_cases hA : n - 1 ≤ m ∧ Even (m - (n - 1))
        · rw [if_pos hA, if_pos ⟨by omega, hA.2⟩]
        · rw [if_neg hA, if_neg (fun hB => hA ⟨by omega, hB.2⟩)])
    rw [h]
    split_ifs with hr
    · rw [show r - 1 + 1 = r by omega, show n - 2 + 2 * 1 = n by omega]
      simp only [pow_one, neg_mul, one_mul]
    · rfl
  have h2 : 3 ≤ n → ((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 3) (gSeries (n + 2))) =
      if 2 ≤ r then
        (-1 : ℝ) ^ r * ∑ k ∈ Finset.range (r - 1),
          Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k * (((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k))
      else 0 := by
    intro hn3
    have h := factorial_mul_coeff_heOp (n - 3) 2 r (gCoeff (n + 2)) (gSeries (n + 2)) (by
      intro d
      unfold gSeries
      rw [coeff_mk, show n - 3 + 2 * 2 = n + 1 by omega, show n + 2 - 1 = n + 1 by omega])
    rw [h]
    split_ifs with hr
    · rw [show r - 2 + 1 = r - 1 by omega, show n - 3 + 2 * 2 = n + 1 by omega]
      norm_num
    · rfl
  have ht0 :
      (-1 : ℝ) ^ r * ((n : ℝ) * ∑ k ∈ Finset.range (r + 1),
        Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k * (((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k))) =
      ((2 * r).factorial : ℝ) * coeff (2 * r) (C (n : ℝ) * heOp (n - 1) (gSeries n)) := by
    rw [coeff_C_mul, mul_left_comm ((-1 : ℝ) ^ r), ← h0]
    ring
  have ht1 :
      (-1 : ℝ) ^ r * (if 2 ≤ n ∧ 1 ≤ r then
        ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
          Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k *
            (2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k))
      else 0) =
      -(((2 * r).factorial : ℝ) * coeff (2 * r)
        (if 2 ≤ n then C (2 * ((n - 1 : ℕ) : ℝ)) * heOp (n - 2) (X * gSeries n) else 0)) := by
    by_cases hn2 : 2 ≤ n
    · rw [if_pos hn2, coeff_C_mul]
      have hfac_eq : ∀ k, 2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k =
          2 * (((n + 2 * k).factorial : ℝ) * gCoeff n k) := by
        intro k
        rw [show n + 2 * k = (n - 1 + 2 * k) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      by_cases hr1 : 1 ≤ r
      · rw [if_pos ⟨hn2, hr1⟩]
        have h1' := h1 hn2
        rw [if_pos hr1] at h1'
        have hsum_eq :
            ∑ k ∈ Finset.range r, Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k *
              (2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k)) =
            2 * ∑ k ∈ Finset.range r, Dcoeff (n - 2) (r - 1 - k) *
              ((-1 : ℝ) ^ k * (((n + 2 * k).factorial : ℝ) * gCoeff n k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hfac_eq k]
          ring
        rw [hsum_eq]
        set S1 := ∑ k ∈ Finset.range r, Dcoeff (n - 2) (r - 1 - k) *
          ((-1 : ℝ) ^ k * (((n + 2 * k).factorial : ℝ) * gCoeff n k))
        have h1'' : (-1 : ℝ) ^ r * S1 = -(((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 2) (X * gSeries n))) := by
          linarith
        calc
          (-1 : ℝ) ^ r * (((n - 1 : ℕ) : ℝ) * (2 * S1))
              = 2 * ((n - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ r * S1) := by ring
          _ = -(((2 * r).factorial : ℝ) * (2 * ((n - 1 : ℕ) : ℝ) * coeff (2 * r) (heOp (n - 2) (X * gSeries n)))) := by
              rw [h1'']; ring
      · rw [if_neg (fun h => hr1 h.2)]
        have h1' := h1 hn2
        rw [if_neg hr1] at h1'
        have : ((2 * r).factorial : ℝ) * (2 * ((n - 1 : ℕ) : ℝ) * coeff (2 * r) (heOp (n - 2) (X * gSeries n))) =
            2 * ((n - 1 : ℕ) : ℝ) * (((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 2) (X * gSeries n))) := by ring
        rw [this, h1']
        ring
    · rw [if_neg hn2, if_neg (fun h => hn2 h.1)]
      simp
  have ht2 :
      (-1 : ℝ) ^ r * (if 3 ≤ n ∧ 2 ≤ r then
        ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
          Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k *
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k))
      else 0) =
      ((2 * r).factorial : ℝ) * coeff (2 * r)
        (if 3 ≤ n then C ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * heOp (n - 3) (gSeries (n + 2)) else 0) := by
    by_cases hn3 : 3 ≤ n
    · rw [if_pos hn3, coeff_C_mul]
      by_cases hr2 : 2 ≤ r
      · rw [if_pos ⟨hn3, hr2⟩]
        have h2' := h2 hn3
        rw [if_pos hr2] at h2'
        have hsum_eq :
            ∑ k ∈ Finset.range (r - 1), Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k *
              ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k)) =
            (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
              Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k * (((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_eq]
        set S2 := ∑ k ∈ Finset.range (r - 1),
          Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k * (((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k))
        calc
          (-1 : ℝ) ^ r * (((n - 2 : ℕ) : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * S2))
              = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ r * S2) := by ring
          _ = ((2 * r).factorial : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
                coeff (2 * r) (heOp (n - 3) (gSeries (n + 2)))) := by rw [← h2']; ring
      · rw [if_neg (fun h => hr2 h.2)]
        have h2' := h2 hn3
        rw [if_neg hr2] at h2'
        have : ((2 * r).factorial : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
              coeff (2 * r) (heOp (n - 3) (gSeries (n + 2)))) =
            (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
              (((2 * r).factorial : ℝ) * coeff (2 * r) (heOp (n - 3) (gSeries (n + 2)))) := by ring
        rw [this, h2']
        ring
    · rw [if_neg hn3, if_neg (fun h => hn3 h.1)]
      simp
  rw [mul_add, mul_add, ht0, ht1, ht2]
  ring

/-- One-line closed form `v_N = u_{N-1} + He_{N-1}(D) g_N` for all `N ≥ 1`. -/
theorem vSeries_eq_uSeries_add_heOp (n : ℕ) (hn : 1 ≤ n) :
    vSeries n = uSeries (n - 1) + heOp (n - 1) (gSeries n) := by
  by_cases hn3 : 3 ≤ n
  · unfold vSeries
    rw [if_pos (by omega), if_pos hn3]
    set m := n - 3
    have hm1 : n - 2 = m + 1 := by omega
    have hm2 : n - 1 = m + 2 := by omega
    have hm3 : n = m + 3 := by omega
    rw [hm1, hm2]
    -- 1. Commute X past heOp (m + 1)
    have hX := heOp_X_mul m (gSeries n)
    -- 2. Substitute gSeries (n + 2)
    have hg2 := gSeries_add_two n hn
    -- 3. Use 3-term Hermite recurrence + (D - 2X) commutator on heOp (m + 1) (gSeries n)
    have hrec : heOp (m + 2) (gSeries n) =
        D (heOp (m + 1) (gSeries n)) - C ((m + 1 : ℕ) : ℝ) * heOp m (gSeries n) := rfl
    have hcomm := D_sub_two_X_heOp m (gSeries n)
    rw [D_sub_two_X_gSeries n (by omega), hm1] at hcomm
    -- Hence 2 * X * Y_{m+1} + (m + 1) * Y_m = Y_{m+2} - heOp (m + 1) (fSeries (m + 1))
    have helim : C 2 * X * heOp (m + 1) (gSeries n) + C ((m + 1 : ℕ) : ℝ) * heOp m (gSeries n) =
        heOp (m + 2) (gSeries n) - heOp (m + 1) (fSeries (m + 1)) := by
      rw [hrec]
      have h2m : C ((2 * (m + 1) : ℕ) : ℝ) = 2 * C ((m + 1 : ℕ) : ℝ) := by
        rw [← C_two, ← map_mul]; congr 1; push_cast; ring
      rw [h2m, C_two] at hcomm
      rw [C_two]
      linear_combination -hcomm
    have hu := uSeries_eq_heOp_fSeries (m + 2) (by omega)
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hu
    rw [hX, hg2, heOp_sub, heOp_C_mul, heOp_C_mul, hm2]
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hCinv : C ((n : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * C ((n : ℝ)⁻¹) =
        C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← map_mul]; congr 1; field_simp [hne]
    have hCn : C (n : ℝ) = C ((m + 2 : ℕ) : ℝ) + 1 := by
      rw [← C_one, ← map_add]; congr 1; rw [hm3]; push_cast; ring
    have hC2m2 : C (2 * ((m + 2 : ℕ) : ℝ)) = 2 * C ((m + 2 : ℕ) : ℝ) := by
      rw [← C_two, ← map_mul]
    have hCm21 : C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        C ((m + 2 : ℕ) : ℝ) * C ((m + 1 : ℕ) : ℝ) := map_mul _ _ _
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hCinv, hu, hCn, hC2m2, hCm21]
    rw [C_two] at helim
    linear_combination -C ((m + 2 : ℕ) : ℝ) * helim
  · by_cases hn2 : 2 ≤ n
    · have h2 : n = 2 := by omega
      subst h2
      unfold vSeries
      rw [if_pos (le_refl 2), if_neg (by omega), add_zero]
      have hD := D_sub_two_X_gSeries 2 (le_refl 2)
      simp only [Nat.sub_self, show 2 - 1 = 1 by omega, Nat.cast_one, Nat.cast_ofNat, mul_one,
        heOp, uSeries_one, fSeries, Nat.factorial_zero, inv_one, pow_zero, one_mul, C_one, C_two] at hD ⊢
      linear_combination hD
    · have h1 : n = 1 := by omega
      subst h1
      simp [vSeries, uSeries_zero]

/-! ### Section 5: Ledoux Proposition 4 and Harer–Zagier ODE -/

private lemma D_mul_expHalf (P : PowerSeries ℝ) :
    D (P * expHalf) = (D P + X * P) * expHalf := by
  rw [D_mul, D_expHalf]
  ring

private lemma D_D_mul_expHalf (P : PowerSeries ℝ) :
    D (D (P * expHalf)) = (D (D P) + C 2 * X * D P + (X ^ 2 + 1) * P) * expHalf := by
  rw [D_mul_expHalf, D_mul_expHalf, D_add, D_X_mul, C_two]
  ring

private lemma coeff_uPoly_even (M k : ℕ) :
    coeff (2 * k) (uPoly M) = ((M.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) := by
  unfold uPoly
  rw [map_sum]
  by_cases hk : k < M
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega : M < k + 1), Nat.cast_zero, zero_div]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjM := Finset.mem_range.mp hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private lemma coeff_uPoly_odd (M k : ℕ) :
    coeff (2 * k + 1) (uPoly M) = 0 := by
  unfold uPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private lemma choose_absorb_right (M k : ℕ) :
    ((M + 1).choose (k + 1) : ℝ) * ((M : ℝ) - (k : ℝ)) =
      ((M + 1 : ℕ) : ℝ) * ((M.choose (k + 1) : ℕ) : ℝ) := by
  by_cases h : k < M
  · have hnat : (M + 1).choose (k + 1) * (M - k) = (M + 1) * M.choose (k + 1) := by
      have h1 := choose_mul_sub M (k + 1) (by omega)
      rw [show M + 1 - (k + 1) = M - k by omega] at h1
      exact h1
    have hR : (((M + 1).choose (k + 1) : ℕ) : ℝ) * ((M - k : ℕ) : ℝ) =
        ((M + 1 : ℕ) : ℝ) * ((M.choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : k ≤ M)] at hR
    exact hR
  · by_cases heq : k = M
    · subst heq
      rw [Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : M + 1 < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : M < k + 1)]
      simp

private lemma choose_absorb_left (M k : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) * (((M - 1).choose (k + 1) : ℕ) : ℝ) =
      ((M : ℝ) - (k : ℝ) - 1) * ((M.choose (k + 1) : ℕ) : ℝ) := by
  have h := choose_absorb_right (M - 1) k
  rw [show M - 1 + 1 = M by omega] at h
  have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub hM, Nat.cast_one]
  rw [hsub] at h
  linarith

private lemma choose_step (n k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * ((n.choose (k + 2) : ℕ) : ℝ) =
      ((n : ℝ) - (k : ℝ) - 1) * ((n.choose (k + 1) : ℕ) : ℝ) := by
  by_cases h : k + 1 < n
  · have hnat : (k + 2) * n.choose (k + 2) = (n - (k + 1)) * n.choose (k + 1) := by
      have h1 := Nat.choose_succ_right_eq n (k + 1)
      linarith
    have hR : ((k + 2 : ℕ) : ℝ) * ((n.choose (k + 2) : ℕ) : ℝ) =
        ((n - (k + 1) : ℕ) : ℝ) * ((n.choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : k + 1 ≤ n)] at hR
    push_cast at hR ⊢
    linarith
  · by_cases heq : k + 1 = n
    · rw [← heq, Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2)]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
      simp

/-- Ledoux Proposition 4 in `PowerSeries ℝ`, for all `n ≥ 1`. -/
theorem ledoux_prop4_series (n : ℕ) (hn : 1 ≤ n) :
    D (D (vSeries n)) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * vSeries n =
      D (D (uSeries n)) - (X ^ 2 + C (4 * (n : ℝ) - 3)) * uSeries n := by
  by_cases hn2 : 2 ≤ n
  · set M := n - 1
    have hM : 1 ≤ M := by omega
    have hnM : n = M + 1 := by omega
    rw [vSeries_eq_uSeries_add_heOp n hn]
    -- Apply operator L_n(f) = D²f - (4 X² + (4M + 2)) f = (D + 2X)(D - 2X) f - 4M f to Y_M := heOp M (gSeries n)
    set Y := heOp M (gSeries n)
    have hfac : ∀ f : PowerSeries ℝ,
        D (D f) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * f =
        (D (D f - C 2 * X * f) + C 2 * X * (D f - C 2 * X * f)) - C (4 * (M : ℝ)) * f := by
      intro f
      rw [D_sub, mul_assoc (C 2), D_C_mul, D_X_mul]
      have hCn : C (4 * (n : ℝ) - 2) = C (4 * (M : ℝ)) + 2 := by
        rw [← C_two, ← map_add]; congr 1; rw [hnM]; push_cast; ring
      rw [C_four, C_two, hCn]
      ring
    have hDY : D Y - C 2 * X * Y =
        C ((2 * M : ℕ) : ℝ) * heOp (M - 1) (gSeries n) + heOp M (fSeries (M - 1)) := by
      have h := D_sub_two_X_heOp (M - 1) (gSeries n)
      rw [show M - 1 + 1 = M by omega, D_sub_two_X_gSeries n hn2, show n - 2 = M - 1 by omega] at h
      exact h
    have hcancel : D (heOp (M - 1) (gSeries n)) + C 2 * X * heOp (M - 1) (gSeries n) - C 2 * Y =
        -heOp (M - 1) (fSeries (M - 1)) := by
      by_cases hM2 : 2 ≤ M
      · have hrec : Y = D (heOp (M - 1) (gSeries n)) - C ((M - 1 : ℕ) : ℝ) * heOp (M - 2) (gSeries n) := by
          have : M = (M - 2) + 2 := by omega
          show heOp M (gSeries n) = _
          rw [this, show M - 2 + 2 - 1 = M - 2 + 1 by omega, show M - 2 + 2 - 2 = M - 2 by omega]
          rfl
        have hcomm := D_sub_two_X_heOp (M - 2) (gSeries n)
        rw [show M - 2 + 1 = M - 1 by omega, D_sub_two_X_gSeries n hn2,
          show n - 2 = M - 1 by omega] at hcomm
        have h2m : C ((2 * (M - 1) : ℕ) : ℝ) = 2 * C ((M - 1 : ℕ) : ℝ) := by
          rw [← C_two, ← map_mul]; congr 1; push_cast; ring
        rw [h2m, C_two] at hcomm
        rw [hrec, C_two]
        linear_combination -hcomm
      · have hM1 : M = 1 := by omega
        have hD := D_sub_two_X_gSeries n hn2
        rw [show n - 2 = 0 by omega] at hD
        simp only [Y, hM1, Nat.sub_self, heOp, C_two] at hD ⊢
        linear_combination -hD
    have hLY : D (D Y) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * Y =
        (D (X * uSeries M) + C 2 * X * (X * uSeries M)) - C (2 * (M : ℝ)) * (uSeries M - uSeries (M - 1)) := by
      rw [hfac Y, hDY, D_add, D_C_mul]
      have hf1 : heOp M (fSeries (M - 1)) = X * uSeries M := by
        simpa [show M - 1 + 1 = M by omega] using heOp_succ_fSeries (M - 1)
      have hf0 : heOp (M - 1) (fSeries (M - 1)) = uSeries M - uSeries (M - 1) := by
        simpa [show M - 1 + 1 = M by omega] using heOp_fSeries_self (M - 1)
      rw [hf1]
      have hC2M : C ((2 * M : ℕ) : ℝ) = C (2 * (M : ℝ)) := by congr 1; push_cast; ring
      have hC4M : C (4 * (M : ℝ)) = C (2 * (M : ℝ)) * C 2 := by rw [← map_mul]; congr 1; ring
      rw [hC2M, hC4M]
      linear_combination C (2 * (M : ℝ)) * hcancel + C (2 * (M : ℝ)) * congr_arg Neg.neg hf0
    have hLHS :
        D (D (uSeries M + Y)) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * (uSeries M + Y) =
        (D (D (uPoly M)) + C 3 * X * D (uPoly M) - C (6 * (M : ℝ)) * uPoly M +
          C (2 * (M : ℝ)) * uPoly (M - 1)) * expHalf := by
      rw [D_add, D_add, mul_add]
      have hsplit :
          (D (D (uSeries M)) + D (D Y)) -
            ((C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * uSeries M +
             (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * Y) =
          (D (D (uSeries M)) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * uSeries M) +
          (D (D Y) - (C 4 * X ^ 2 + C (4 * (n : ℝ) - 2)) * Y) := by ring
      rw [hsplit, hLY, D_X_mul, uSeries, uSeries, D_D_mul_expHalf, D_mul_expHalf]
      have hCn : C (4 * (n : ℝ) - 2) = C (4 * (M : ℝ)) + 2 := by
        rw [← C_two, ← map_add]; congr 1; rw [hnM]; push_cast; ring
      have hC6 : C (6 * (M : ℝ)) = C (4 * (M : ℝ)) + C (2 * (M : ℝ)) := by
        rw [← map_add]; congr 1; ring
      rw [C_four, C_three, C_two, hCn, hC6]
      ring
    have hRHS :
        D (D (uSeries n)) - (X ^ 2 + C (4 * (n : ℝ) - 3)) * uSeries n =
        (D (D (uPoly (M + 1))) + C 2 * X * D (uPoly (M + 1)) - C (4 * (M : ℝ)) * uPoly (M + 1)) * expHalf := by
      rw [hnM, uSeries, D_D_mul_expHalf]
      have hCn : C (4 * ((M + 1 : ℕ) : ℝ) - 3) = C (4 * (M : ℝ)) + 1 := by
        rw [← C_one, ← map_add]; congr 1; push_cast; ring
      rw [hCn]
      ring
    rw [hLHS, hRHS]
    congr 1
    -- Check polynomial equality coefficient by coefficient!
    ext d
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      have hDD : ∀ m, coeff (2 * k) (D (D (uPoly m))) =
          ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) *
            ((m.choose (k + 2) : ℕ) : ℝ) / ((k + 1).factorial : ℝ) := by
        intro m
        rw [coeff_D, coeff_D, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, coeff_uPoly_even]
        ring
      have hXD : ∀ m, coeff (2 * k) (X * D (uPoly m)) =
          ((2 * k : ℕ) : ℝ) * ((m.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) := by
        intro m
        cases k with
        | zero => simp [coeff_zero_X_mul]
        | succ k' =>
          rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_succ_X_mul, coeff_D,
            show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega, coeff_uPoly_even]
          ring
      simp only [map_add, map_sub, mul_assoc, coeff_C_mul, hDD, hXD, coeff_uPoly_even]
      have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ k]
      have hpas : ((M + 1).choose (k + 2) : ℝ) = (M.choose (k + 1) : ℝ) + (M.choose (k + 2) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ M (k + 1)
      have hab1 := choose_absorb_right M k
      have hab2 := choose_absorb_left M k hM
      push_cast at *
      field_simp [hne1, hne2]
      nlinarith [hpas, hab1, hab2]
    · -- All odd coefficients vanish!
      have hDD : ∀ m, coeff (2 * k + 1) (D (D (uPoly m))) = 0 := by
        intro m
        rw [coeff_D, coeff_D, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, coeff_uPoly_odd]
        ring
      have hXD : ∀ m, coeff (2 * k + 1) (X * D (uPoly m)) = 0 := by
        intro m
        rw [coeff_succ_X_mul, coeff_D, coeff_uPoly_odd]
        ring
      simp only [map_add, map_sub, mul_assoc, coeff_C_mul, hDD, hXD, coeff_uPoly_odd]
      ring
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [vSeries_eq_uSeries_add_heOp 1 (le_refl 1), Nat.sub_self, uSeries_zero, zero_add, heOp, uSeries_one]
    have hD1 : D (gSeries 1) = C 2 * X * gSeries 1 := sub_eq_zero.mp D_sub_two_X_gSeries_one
    have hDD1 : D (D (gSeries 1)) = (C 4 * X ^ 2 + C 2) * gSeries 1 := by
      rw [hD1, mul_assoc (C 2), D_C_mul, D_X_mul, hD1, C_four, C_two]
      ring
    have hDDu : D (D expHalf) = (X ^ 2 + 1) * expHalf := by
      rw [D_expHalf, D_X_mul, D_expHalf]
      ring
    rw [hDD1, hDDu]
    simp only [Nat.cast_one]
    have h1 : (4 * (1 : ℝ) - 2) = 2 := by norm_num
    have h2 : (4 * (1 : ℝ) - 3) = 1 := by norm_num
    rw [h1, h2, C_one]
    ring

/-- Harer–Zagier 2nd-order ODE for the GUE Laplace transform `uSeries n`. -/
theorem harer_zagier_ode (n : ℕ) :
    X * D (D (uSeries n)) + C 3 * D (uSeries n) - X * (X ^ 2 + C (4 * (n : ℝ))) * uSeries n = 0 := by
  rw [uSeries, D_D_mul_expHalf, D_mul_expHalf]
  have hfactor :
      X * ((D (D (uPoly n)) + C 2 * X * D (uPoly n) + (X ^ 2 + 1) * uPoly n) * expHalf) +
      C 3 * ((D (uPoly n) + X * uPoly n) * expHalf) -
      X * (X ^ 2 + C (4 * (n : ℝ))) * (uPoly n * expHalf) =
      (X * D (D (uPoly n)) + C 3 * D (uPoly n) + C 2 * X ^ 2 * D (uPoly n) +
        C (4 - 4 * (n : ℝ)) * X * uPoly n) * expHalf := by
    have hC4 : C (4 - 4 * (n : ℝ)) = 4 - C (4 * (n : ℝ)) := by
      rw [← C_four, ← map_sub]
    rw [C_three, C_two, hC4]
    ring
  rw [hfactor]
  suffices hP : X * D (D (uPoly n)) + C 3 * D (uPoly n) + C 2 * X ^ 2 * D (uPoly n) +
      C (4 - 4 * (n : ℝ)) * X * uPoly n = 0 by
    rw [hP, zero_mul]
  ext d
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, map_zero]
    have h1 : coeff (2 * k) (X * D (D (uPoly n))) = 0 := by
      cases k with
      | zero => exact coeff_zero_X_mul _
      | succ k' =>
        rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_succ_X_mul, coeff_D, coeff_D,
          show 2 * k' + 1 + 1 + 1 = 2 * (k' + 1) + 1 by omega, coeff_uPoly_odd]
        ring
    have h2 : coeff (2 * k) (D (uPoly n)) = 0 := by
      rw [coeff_D, coeff_uPoly_odd]
      ring
    have h3 : coeff (2 * k) (X ^ 2 * D (uPoly n)) = 0 := by
      cases k with
      | zero =>
        rw [pow_two, mul_assoc, coeff_zero_X_mul]
      | succ k' =>
        rw [pow_two, mul_assoc, show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_succ_X_mul,
          coeff_succ_X_mul, coeff_D, coeff_uPoly_odd]
        ring
    have h4 : coeff (2 * k) (X * uPoly n) = 0 := by
      cases k with
      | zero => exact coeff_zero_X_mul _
      | succ k' =>
        rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_succ_X_mul, coeff_uPoly_odd]
    simp only [map_add, mul_assoc, coeff_C_mul, h1, h2, h3, h4]
    ring
  · rw [map_zero]
    have h1 : coeff (2 * k + 1) (X * D (D (uPoly n))) =
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) *
          ((n.choose (k + 2) : ℕ) : ℝ) / ((k + 1).factorial : ℝ) := by
      rw [coeff_succ_X_mul, coeff_D, coeff_D, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, coeff_uPoly_even]
      ring
    have h2 : coeff (2 * k + 1) (D (uPoly n)) =
        ((2 * k + 2 : ℕ) : ℝ) * ((n.choose (k + 2) : ℕ) : ℝ) / ((k + 1).factorial : ℝ) := by
      rw [coeff_D, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, coeff_uPoly_even]
      ring
    have h3 : coeff (2 * k + 1) (X ^ 2 * D (uPoly n)) =
        ((2 * k : ℕ) : ℝ) * ((n.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) := by
      cases k with
      | zero =>
        rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
        simp
      | succ k' =>
        rw [pow_two, mul_assoc, coeff_succ_X_mul, show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega,
          coeff_succ_X_mul, coeff_D, show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega, coeff_uPoly_even]
        ring
    have h4 : coeff (2 * k + 1) (X * uPoly n) =
        ((n.choose (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) := by
      rw [coeff_succ_X_mul, coeff_uPoly_even]
    simp only [map_add, mul_assoc, coeff_C_mul, h1, h2, h3, h4]
    rw [Nat.factorial_succ k]
    have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep := choose_step n k
    push_cast at *
    field_simp [hne1, hne2]
    nlinarith [hstep]

/-! ### Section 6: Coefficient Extraction and Ledoux's 5-Term Recurrence -/

noncomputable def uMoment (n r : ℕ) : ℝ :=
  ((2 * r).factorial : ℝ) * coeff (2 * r) (uSeries n)

private lemma uMoment_zero (n : ℕ) : uMoment n 0 = (n : ℝ) := by
  unfold uMoment uSeries
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_mul,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [coeff_zero_expHalf, mul_one]
  simpa using coeff_uPoly_even n 0

private lemma momentFormula_zero (n : ℕ) (hn : 1 ≤ n) : momentFormula n 0 = (n : ℝ) := by
  unfold momentFormula wishartSum
  rw [Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.sub_zero, Dcoeff_zero, mul_zero,
    Nat.not_le.mpr Nat.zero_lt_one, and_false, ↓reduceIte, add_zero,
    show ¬ (3 ≤ n ∧ 2 ≤ 0) by omega, gCoeff_zero]
  have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hne]

private lemma coeff_X_sq_mul (f : PowerSeries ℝ) (k : ℕ) :
    coeff (2 * k) (X ^ 2 * f) = if 1 ≤ k then coeff (2 * (k - 1)) f else 0 := by
  cases k with
  | zero =>
    rw [pow_two, mul_assoc, coeff_zero_X_mul]
    simp
  | succ k' =>
    rw [pow_two, mul_assoc, show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_succ_X_mul]
    simp

private lemma prop4_coeff_gen (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    let N : ℝ := n
    momentFormula n (m + 1) - (4 * N - 2) * momentFormula n m -
      (if 1 ≤ m then 4 * ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * momentFormula n (m - 1) else 0) =
    uMoment n (m + 1) - (4 * N - 3) * uMoment n m -
      (if 1 ≤ m then ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * uMoment n (m - 1) else 0) := by
  intro N
  have hc := congr_arg (fun F => ((2 * m).factorial : ℝ) * coeff (2 * m) F) (ledoux_prop4_series n hn)
  have hDD : ∀ F : PowerSeries ℝ,
      ((2 * m).factorial : ℝ) * coeff (2 * m) (D (D F)) =
        ((2 * (m + 1)).factorial : ℝ) * coeff (2 * (m + 1)) F := by
    intro F
    rw [coeff_D, coeff_D, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
    push_cast
    ring
  have hX2 : ∀ F : PowerSeries ℝ,
      ((2 * m).factorial : ℝ) * coeff (2 * m) (X ^ 2 * F) =
        if 1 ≤ m then
          ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * (((2 * (m - 1)).factorial : ℝ) * coeff (2 * (m - 1)) F)
        else 0 := by
    intro F
    rw [coeff_X_sq_mul]
    split_ifs with hm
    · rw [show 2 * m = (2 * m - 1) + 1 by omega, Nat.factorial_succ (2 * m - 1),
        show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.factorial_succ (2 * (m - 1))]
      push_cast
      ring
    · simp
  have hcoeff_sub : ∀ A B : PowerSeries ℝ, coeff (2 * m) (A - B) = coeff (2 * m) A - coeff (2 * m) B :=
    fun A B => map_sub (coeff (2 * m)) A B
  have hcoeff_add : ∀ A B : PowerSeries ℝ, coeff (2 * m) (A + B) = coeff (2 * m) A + coeff (2 * m) B :=
    fun A B => map_add (coeff (2 * m)) A B
  rw [add_mul, add_mul, hcoeff_sub, hcoeff_sub, hcoeff_add, hcoeff_add,
    mul_assoc (C 4), coeff_C_mul, coeff_C_mul, coeff_C_mul] at hc
  have hL :
      ((2 * m).factorial : ℝ) *
        (coeff (2 * m) (D (D (vSeries n))) -
          (4 * coeff (2 * m) (X ^ 2 * vSeries n) + (4 * N - 2) * coeff (2 * m) (vSeries n))) =
      momentFormula n (m + 1) - (4 * N - 2) * momentFormula n m -
        (if 1 ≤ m then 4 * ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * momentFormula n (m - 1) else 0) := by
    rw [mul_sub, mul_add, ← mul_assoc ((2 * m).factorial : ℝ) 4, mul_comm ((2 * m).factorial : ℝ) 4,
      mul_assoc 4, ← mul_assoc ((2 * m).factorial : ℝ) (4 * N - 2),
      mul_comm ((2 * m).factorial : ℝ) (4 * N - 2), mul_assoc (4 * N - 2),
      hDD, hX2, ← momentFormula_eq_factorial_mul_coeff_vSeries n hn (m + 1),
      ← momentFormula_eq_factorial_mul_coeff_vSeries n hn m]
    split_ifs with hm
    · rw [← momentFormula_eq_factorial_mul_coeff_vSeries n hn (m - 1)]
      ring
    · ring
  have hR :
      ((2 * m).factorial : ℝ) *
        (coeff (2 * m) (D (D (uSeries n))) -
          (coeff (2 * m) (X ^ 2 * uSeries n) + (4 * N - 3) * coeff (2 * m) (uSeries n))) =
      uMoment n (m + 1) - (4 * N - 3) * uMoment n m -
        (if 1 ≤ m then ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * uMoment n (m - 1) else 0) := by
    rw [mul_sub, mul_add, ← mul_assoc ((2 * m).factorial : ℝ) (4 * N - 3),
      mul_comm ((2 * m).factorial : ℝ) (4 * N - 3), mul_assoc (4 * N - 3),
      hDD, hX2]
    unfold uMoment
    split_ifs <;> ring
  rw [← hL, ← hR]
  exact hc

private lemma hz_coeff_gen (n m : ℕ) :
    let N : ℝ := n
    (((m + 2 : ℕ) : ℝ) * uMoment n (m + 1) - (4 * (m : ℝ) + 2) * N * uMoment n m -
      (if 1 ≤ m then (m : ℝ) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) * uMoment n (m - 1) else 0)) = 0 := by
  intro N
  have hc := congr_arg (fun F => ((2 * m + 1).factorial : ℝ) * coeff (2 * m + 1) F) (harer_zagier_ode n)
  rw [map_zero, mul_zero] at hc
  have h1 : ((2 * m + 1).factorial : ℝ) * coeff (2 * m + 1) (X * D (D (uSeries n))) =
      ((2 * m + 1 : ℕ) : ℝ) * uMoment n (m + 1) := by
    rw [coeff_succ_X_mul, coeff_D, coeff_D, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    unfold uMoment
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1)]
    push_cast
    ring
  have h2 : ((2 * m + 1).factorial : ℝ) * coeff (2 * m + 1) (D (uSeries n)) =
      uMoment n (m + 1) := by
    rw [coeff_D, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    unfold uMoment
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1)]
    push_cast
    ring
  have h3 : ((2 * m + 1).factorial : ℝ) * coeff (2 * m + 1) (X * uSeries n) =
      ((2 * m + 1 : ℕ) : ℝ) * uMoment n m := by
    rw [coeff_succ_X_mul]
    unfold uMoment
    rw [Nat.factorial_succ (2 * m)]
    push_cast
    ring
  have h4 : ((2 * m + 1).factorial : ℝ) * coeff (2 * m + 1) (X ^ 3 * uSeries n) =
      if 1 ≤ m then
        ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * uMoment n (m - 1)
      else 0 := by
    rw [show (X : PowerSeries ℝ) ^ 3 * uSeries n = X * (X ^ 2 * uSeries n) by ring,
      coeff_succ_X_mul, coeff_X_sq_mul]
    split_ifs with hm
    · unfold uMoment
      rw [Nat.factorial_succ (2 * m), show 2 * m = (2 * m - 1) + 1 by omega,
        Nat.factorial_succ (2 * m - 1), show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
        Nat.factorial_succ (2 * (m - 1))]
      push_cast
      ring
    · simp
  have hrew : X * (X ^ 2 + C (4 * (n : ℝ))) * uSeries n =
      X ^ 3 * uSeries n + C (4 * N) * (X * uSeries n) := by ring
  rw [hrew] at hc
  simp only [map_sub, map_add, coeff_C_mul] at hc
  have hmul :
      ((2 * m + 1).factorial : ℝ) *
        (coeff (2 * m + 1) (X * D (D (uSeries n))) + 3 * coeff (2 * m + 1) (D (uSeries n)) -
          (coeff (2 * m + 1) (X ^ 3 * uSeries n) + 4 * N * coeff (2 * m + 1) (X * uSeries n))) =
      2 * (((m + 2 : ℕ) : ℝ) * uMoment n (m + 1) - (4 * (m : ℝ) + 2) * N * uMoment n m -
        (if 1 ≤ m then (m : ℝ) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) * uMoment n (m - 1) else 0)) := by
    rw [mul_sub, mul_add, mul_add,
      ← mul_assoc ((2 * m + 1).factorial : ℝ) 3, mul_comm ((2 * m + 1).factorial : ℝ) 3, mul_assoc 3,
      ← mul_assoc ((2 * m + 1).factorial : ℝ) (4 * N), mul_comm ((2 * m + 1).factorial : ℝ) (4 * N), mul_assoc (4 * N),
      h1, h2, h3, h4]
    split_ifs with hm
    · have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
      rw [hsub]
      push_cast
      ring
    · push_cast
      ring
  rw [hmul] at hc
  linarith

private lemma prop4_r (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : 2 ≤ r) :
    let N : ℝ := n
    let p : ℝ := r
    momentFormula n r - (4 * N - 2) * momentFormula n (r - 1) -
      4 * (2 * p - 2) * (2 * p - 3) * momentFormula n (r - 2) -
      uMoment n r + (4 * N - 3) * uMoment n (r - 1) +
      (2 * p - 2) * (2 * p - 3) * uMoment n (r - 2) = 0 := by
  intro N p
  have h := prop4_coeff_gen n hn (r - 1)
  simp only [if_pos (by omega : 1 ≤ r - 1), show r - 1 + 1 = r by omega,
    show r - 1 - 1 = r - 2 by omega] at h
  have h1 : ((2 * (r - 1) : ℕ) : ℝ) = 2 * p - 2 := by
    have : 2 * (r - 1) = 2 * r - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast; ring
  have h2 : ((2 * (r - 1) - 1 : ℕ) : ℝ) = 2 * p - 3 := by
    have : 2 * (r - 1) - 1 = 2 * r - 3 := by omega
    rw [this, Nat.cast_sub (by omega : 3 ≤ 2 * r)]; push_cast; ring
  rw [h1, h2] at h
  linarith

private lemma hz_r (n : ℕ) (r : ℕ) (hr : 2 ≤ r) :
    let N : ℝ := n
    let p : ℝ := r
    (p + 1) * uMoment n r - (4 * p - 2) * N * uMoment n (r - 1) -
      (p - 1) * (2 * p - 1) * (2 * p - 3) * uMoment n (r - 2) = 0 := by
  intro N p
  have h := hz_coeff_gen n (r - 1)
  rw [if_pos (by omega : 1 ≤ r - 1), show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at h
  have h1 : ((r - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp [p]
  have h2 : ((r - 1 + 2 : ℕ) : ℝ) = p + 1 := by
    have : r - 1 + 2 = r + 1 := by omega
    rw [this]; push_cast; rfl
  rw [h2, h1] at h
  linarith

/-- Master Theorem: Ledoux's 5-term GOE recurrence and base cases `r = 0, 1, 2, 3`
from the Wishart-sum formula `momentFormula n r`. -/
theorem ledoux_of_momentFormula (n : ℕ) (hn : 1 ≤ n) (b : ℕ → ℝ)
    (hb : ∀ r, b r = momentFormula n r) :
    let N : ℝ := n
    b 0 = N ∧
    b 1 = N ^ 2 + N ∧
    b 2 = 2 * N ^ 3 + 5 * N ^ 2 + 5 * N ∧
    b 3 = 5 * N ^ 4 + 22 * N ^ 3 + 52 * N ^ 2 + 41 * N ∧
    ∀ r : ℕ, 4 ≤ r →
      let p : ℝ := r
      (p + 1) * b r =
        (4 * p - 1) * (2 * N - 1) * b (r - 1) +
        (2 * p - 3) * (10 * p ^ 2 - 9 * p - 8 * N ^ 2 + 8 * N) * b (r - 2) -
        5 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * N - 1) * b (r - 3) -
        2 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * p - 6) * (2 * p - 7) * b (r - 4) := by
  intro N
  have hb0 : momentFormula n 0 = N := momentFormula_zero n hn
  have hu0 : uMoment n 0 = N := uMoment_zero n
  have hu1 : uMoment n 1 = N ^ 2 := by
    have h := hz_coeff_gen n 0
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte,
      sub_zero, Nat.cast_ofNat, hu0] at h
    nlinarith
  have hu2 : uMoment n 2 = 2 * N ^ 3 + N := by
    have h := hz_r n 2 (le_refl 2)
    norm_num [hu0, hu1] at h
    nlinarith
  have hu3 : uMoment n 3 = 5 * N ^ 4 + 10 * N ^ 2 := by
    have h := hz_r n 3 (by omega)
    norm_num [hu1, hu2] at h
    nlinarith
  have hb1 : momentFormula n 1 = N ^ 2 + N := by
    have h := prop4_coeff_gen n hn 0
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, sub_zero, hb0, hu0, hu1] at h
    linarith
  have hb2 : momentFormula n 2 = 2 * N ^ 3 + 5 * N ^ 2 + 5 * N := by
    have h := prop4_r n hn 2 (le_refl 2)
    norm_num [hb0, hb1, hu0, hu1, hu2] at h
    linarith
  have hb3 : momentFormula n 3 = 5 * N ^ 4 + 22 * N ^ 3 + 52 * N ^ 2 + 41 * N := by
    have h := prop4_r n hn 3 (by omega)
    norm_num [hb1, hb2, hu1, hu2, hu3] at h
    linarith
  refine ⟨by rw [hb 0, hb0], by rw [hb 1, hb1], by rw [hb 2, hb2], by rw [hb 3, hb3], ?_⟩
  intro r hr p
  rw [hb r, hb (r - 1), hb (r - 2), hb (r - 3), hb (r - 4)]
  -- Denominator-free `ring` elimination (Certificates C & D) from Prop. 4 and Harer–Zagier
  have hP0 := prop4_r n hn r (by omega)
  have hP1 := prop4_r n hn (r - 1) (by omega)
  have hP2 := prop4_r n hn (r - 2) (by omega)
  have hH0 := hz_r n r (by omega)
  have hH1 := hz_r n (r - 1) (by omega)
  have hH2 := hz_r n (r - 2) (by omega)
  have hcast1 : ((r - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp [p]
  have hcast2 : ((r - 2 : ℕ) : ℝ) = p - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; simp [p]
  simp only [show r - 1 - 1 = r - 2 by omega, show r - 1 - 2 = r - 3 by omega,
    show r - 2 - 1 = r - 3 by omega, show r - 2 - 2 = r - 4 by omega, hcast1, hcast2]
    at hP1 hP2 hH1 hH2
  set L : ℝ :=
    (p + 1) * momentFormula n r -
    (4 * p - 1) * (2 * N - 1) * momentFormula n (r - 1) -
    (2 * p - 3) * (10 * p ^ 2 - 9 * p - 8 * N ^ 2 + 8 * N) * momentFormula n (r - 2) +
    5 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * N - 1) * momentFormula n (r - 3) +
    2 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * p - 6) * (2 * p - 7) * momentFormula n (r - 4)
  have hElim : (2 * p - 1) * L = 0 := by
    calc
      (2 * p - 1) * L
          = (p + 1) * ((2 * p - 1) * (momentFormula n r - (4 * N - 2) * momentFormula n (r - 1) -
              4 * (2 * p - 2) * (2 * p - 3) * momentFormula n (r - 2) - uMoment n r +
              (4 * N - 3) * uMoment n (r - 1) + (2 * p - 2) * (2 * p - 3) * uMoment n (r - 2)) +
              2 * ((p + 1) * uMoment n r - (4 * p - 2) * N * uMoment n (r - 1) -
              (p - 1) * (2 * p - 1) * (2 * p - 3) * uMoment n (r - 2))) -
            (2 * p - 1) * (2 * N - 1) * ((2 * (p - 1) - 1) * (momentFormula n (r - 1) -
              (4 * N - 2) * momentFormula n (r - 2) -
              4 * (2 * (p - 1) - 2) * (2 * (p - 1) - 3) * momentFormula n (r - 3) - uMoment n (r - 1) +
              (4 * N - 3) * uMoment n (r - 2) + (2 * (p - 1) - 2) * (2 * (p - 1) - 3) * uMoment n (r - 3)) +
              2 * (((p - 1) + 1) * uMoment n (r - 1) - (4 * (p - 1) - 2) * N * uMoment n (r - 2) -
              ((p - 1) - 1) * (2 * (p - 1) - 1) * (2 * (p - 1) - 3) * uMoment n (r - 3))) -
            (p - 2) * (2 * p - 1) * (2 * p - 3) * ((2 * (p - 2) - 1) * (momentFormula n (r - 2) -
              (4 * N - 2) * momentFormula n (r - 3) -
              4 * (2 * (p - 2) - 2) * (2 * (p - 2) - 3) * momentFormula n (r - 4) - uMoment n (r - 2) +
              (4 * N - 3) * uMoment n (r - 3) + (2 * (p - 2) - 2) * (2 * (p - 2) - 3) * uMoment n (r - 4)) +
              2 * (((p - 2) + 1) * uMoment n (r - 2) - (4 * (p - 2) - 2) * N * uMoment n (r - 3) -
              ((p - 2) - 1) * (2 * (p - 2) - 1) * (2 * (p - 2) - 3) * uMoment n (r - 4))) -
            3 * ((p + 1) * uMoment n r - (4 * p - 2) * N * uMoment n (r - 1) -
              (p - 1) * (2 * p - 1) * (2 * p - 3) * uMoment n (r - 2)) +
            3 * (2 * p - 1) * (((p - 1) + 1) * uMoment n (r - 1) - (4 * (p - 1) - 2) * N * uMoment n (r - 2) -
              ((p - 1) - 1) * (2 * (p - 1) - 1) * (2 * (p - 1) - 3) * uMoment n (r - 3)) := by ring
      _ = 0 := by
          rw [hP0, hP1, hP2, hH0, hH1, hH2]
          ring
  have hp4 : (4 : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast hr
  have hne : 2 * p - 1 ≠ 0 := by linarith
  have hL0 : L = 0 := (mul_eq_zero.mp hElim).resolve_left hne
  linarith [hL0]

end MO403309.PS

namespace MO403309.Wishart

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ## Shared Interface Definitions -/

noncomputable def stdGaussN2 (n : ℕ) : Measure ((Fin n × Fin 2) → ℝ) :=
  Measure.pi fun _ : Fin n × Fin 2 => gaussianReal 0 1

instance instIsProbabilityMeasureStdGaussN2 (n : ℕ) : IsProbabilityMeasure (stdGaussN2 n) := by
  unfold stdGaussN2
  infer_instance

def w00 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, (Y (i, 0)) ^ 2
def w11 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, (Y (i, 1)) ^ 2
def w01 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, Y (i, 0) * Y (i, 1)
def trW {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := w00 Y + w11 Y
def detW {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := w00 Y * w11 Y - (w01 Y) ^ 2
def trW2 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := (w00 Y) ^ 2 + 2 * (w01 Y) ^ 2 + (w11 Y) ^ 2

noncomputable def gCoeff (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    1 / ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) *
      ((n - 1).factorial : ℝ) * ∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ))

/-! ## Part 1: 1D Centered Gaussian Moments -/

lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp) k

lemma gaussianReal_moment_add_two (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (k + 2) ∂gaussianReal 0 v =
      ((k + 1 : ℕ) : ℝ) * (v : ℝ) * ∫ x, x ^ k ∂gaussianReal 0 v := by
  let M : ℝ → ℝ := fun t => Real.exp ((v : ℝ) * t ^ 2 / 2)
  have hM : mgf (fun x : ℝ => x) (gaussianReal 0 v) = M := by
    ext t
    simp [M, mgf_fun_id_gaussianReal]
  have hM_eq : ∀ m : ℕ, iteratedDeriv m M 0 = ∫ x, x ^ m ∂gaussianReal 0 v := by
    intro m
    rw [← hM, iteratedDeriv_mgf_zero (by simp)]
    rfl
  have hderiv : deriv M = fun t => ((v : ℝ) * t) * M t := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ => (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun s : ℝ => (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * (2 * t) / 2) t :=
        (hsq.const_mul (v : ℝ)).div_const 2
      have heq : (v : ℝ) * (2 * t) / 2 = (v : ℝ) * t := by ring
      rwa [heq] at h2
    simpa [M, mul_comm] using h1.exp.deriv
  have hcd1 : ContDiffAt ℝ (k + 1 : ℕ) (fun t : ℝ => (v : ℝ) * t) 0 := by fun_prop
  have hcd2 : ContDiffAt ℝ (k + 1 : ℕ) M 0 := by fun_prop
  rw [← hM_eq (k + 2), ← hM_eq k]
  rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ', hderiv]
  rw [iteratedDeriv_fun_mul hcd1 hcd2]
  rw [Finset.sum_eq_single 1]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp [Nat.choose_one_right]
  · intro i _ hne
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero, if_neg hne]
    simp
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem gaussianReal_moment_odd (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂gaussianReal 0 v = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, gaussianReal_moment_add_two, ih, mul_zero]

private lemma doubleFactorial_two_mul_add_one (k : ℕ) :
    (2 * k + 1).doubleFactorial = (2 * k + 1) * (2 * k - 1).doubleFactorial := by
  cases k with
  | zero => simp
  | succ m =>
    have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h, h2, Nat.doubleFactorial_add_two]

theorem gaussianReal_moment_even (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 v =
      ((2 * k - 1).doubleFactorial : ℝ) * (v : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, gaussianReal_moment_add_two, ih]
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hsub, doubleFactorial_two_mul_add_one]
    push_cast
    ring

private lemma factorial_two_mul_eq (k : ℕ) :
    ((2 * k).factorial : ℝ) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h2, h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      doubleFactorial_two_mul_add_one]
    push_cast
    rw [ih]
    ring

private lemma gaussianReal_moment_even_factorial (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 1 =
      ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  rw [gaussianReal_moment_even, NNReal.coe_one, one_pow, mul_one, factorial_two_mul_eq]
  have hne : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-! ## Part 2: Polynomial `L^p` and Integrability Toolkit -/

private def AllLp {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop :=
  ∀ p : ℝ≥0, MemLp f p μ

private lemma AllLp.const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (c : ℝ) : AllLp μ (fun _ => c) :=
  fun _ => memLp_const c

private lemma AllLp.add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun x => f x + g x) :=
  fun p => (hf p).add (hg p)

private lemma AllLp.sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun x => f x - g x) :=
  fun p => (hf p).sub (hg p)

private lemma AllLp.const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) {f : α → ℝ} (hf : AllLp μ f) : AllLp μ (fun x => c * f x) :=
  fun p => (hf p).const_mul c

private lemma AllLp.mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun x => f x * g x) := by
  intro p
  have hp : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor
    by_cases h0 : p = 0
    · simp [h0]
    · rw [ENNReal.coe_mul, ENNReal.coe_ofNat,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (hg (2 * p)).mul' (hf (2 * p)) (hpqr := hp)

private lemma AllLp.pow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AllLp μ f) : ∀ k : ℕ, AllLp μ (fun x => (f x) ^ k)
  | 0 => by simpa using AllLp.const (μ := μ) 1
  | k + 1 => by
    simpa [pow_succ] using (AllLp.pow hf k).mul hf

private lemma AllLp.finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AllLp μ (f i)) :
    AllLp μ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (μ := μ) 0
  | insert a s ha ih =>
    have h1 : AllLp μ (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : AllLp μ (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma AllLp.comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : AllLp ν f) : AllLp μ (fun x => f (g x)) :=
  fun p => (hf p).comp_measurePreserving hg

private lemma AllLp.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AllLp μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (by simpa using hf 1)

private lemma allLp_id_gaussianReal : AllLp (gaussianReal 0 1) (fun x : ℝ => x) :=
  fun p => memLp_id_gaussianReal p

private lemma allLp_eval_stdGauss {ι : Type*} [Fintype ι] (i : ι) :
    AllLp (Measure.pi fun _ : ι => gaussianReal 0 1) (fun x : ι → ℝ => x i) :=
  allLp_id_gaussianReal.comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

private lemma allLp_w00 (n : ℕ) : AllLp (stdGaussN2 n) (w00 (n := n)) :=
  AllLp.finset_sum Finset.univ fun i _ => (allLp_eval_stdGauss (i, (0 : Fin 2))).pow 2

private lemma allLp_w11 (n : ℕ) : AllLp (stdGaussN2 n) (w11 (n := n)) :=
  AllLp.finset_sum Finset.univ fun i _ => (allLp_eval_stdGauss (i, (1 : Fin 2))).pow 2

private lemma allLp_w01 (n : ℕ) : AllLp (stdGaussN2 n) (w01 (n := n)) :=
  AllLp.finset_sum Finset.univ fun i _ =>
    (allLp_eval_stdGauss (i, (0 : Fin 2))).mul (allLp_eval_stdGauss (i, (1 : Fin 2)))

private lemma allLp_trW (n : ℕ) : AllLp (stdGaussN2 n) (trW (n := n)) :=
  (allLp_w00 n).add (allLp_w11 n)

private lemma allLp_detW (n : ℕ) : AllLp (stdGaussN2 n) (detW (n := n)) :=
  ((allLp_w00 n).mul (allLp_w11 n)).sub ((allLp_w01 n).pow 2)

private lemma allLp_trW2 (n : ℕ) : AllLp (stdGaussN2 n) (trW2 (n := n)) :=
  (((allLp_w00 n).pow 2).add (((allLp_w01 n).pow 2).const_mul 2)).add ((allLp_w11 n).pow 2)

theorem integrable_trW2_pow (n k : ℕ) :
    Integrable (fun Y => (trW2 Y) ^ k) (stdGaussN2 n) :=
  ((allLp_trW2 n).pow k).integrable

theorem integrable_trW_mul_trW2_pow (n k : ℕ) :
    Integrable (fun Y => trW Y * (trW2 Y) ^ k) (stdGaussN2 n) :=
  ((allLp_trW n).mul ((allLp_trW2 n).pow k)).integrable

theorem integrable_detW_mul_trW2_pow (n k : ℕ) :
    Integrable (fun Y => detW Y * (trW2 Y) ^ k) (stdGaussN2 n) :=
  ((allLp_detW n).mul ((allLp_trW2 n).pow k)).integrable

/-! ## Part 3: `Ring.multichoose` Identities & Chi-Squared Moments (Zero Gamma) -/

private lemma multichoose_succ_real (x : ℝ) (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) * Ring.multichoose x (d + 1) = (x + d) * Ring.multichoose x d := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x (d + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x d
  rw [_root_.ascPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast] at h1
  simp only [pow_one, pow_zero, nsmul_eq_mul, Nat.cast_mul, Nat.factorial_succ] at h1 h2
  rw [← h2] at h1
  have hne : (d.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination h1

private lemma multichoose_shift_real (x : ℝ) (d : ℕ) :
    x * Ring.multichoose (x + 1) d = (x + d) * Ring.multichoose x d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have h1 := multichoose_succ_real (x + 1) d
    have h2 := multichoose_succ_real x d
    push_cast at h1 h2 ⊢
    linear_combination x * h1 + (x + (d : ℝ) + 1) * ih - (x + (d : ℝ) + 1) * h2

private lemma multichoose_add_real (x y : ℝ) (p : ℕ) :
    Ring.multichoose (x + y) p =
      ∑ a ∈ Finset.range (p + 1), Ring.multichoose x a * Ring.multichoose y (p - a) := by
  have hchoose := Ring.add_choose_eq p (Commute.all (-x) (-y))
  rw [show -x + -y = -(x + y) by ring] at hchoose
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => Ring.choose (-x) a * Ring.choose (-y) b)] at hchoose
  have hneg : ∀ (z : ℝ) (m : ℕ), Ring.choose (-z) m = (-1 : ℝ) ^ m * Ring.multichoose z m := by
    intro z m
    rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [hneg] at hchoose
  have hne : (-1 : ℝ) ^ p ≠ 0 := by simp
  apply mul_left_cancel₀ hne
  rw [hchoose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [hneg x a, hneg y (p - a)]
  have hpow : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (p - a) = (-1 : ℝ) ^ p := by
    rw [← pow_add, Nat.add_sub_cancel' hap]
  calc
    (-1 : ℝ) ^ a * Ring.multichoose x a * ((-1 : ℝ) ^ (p - a) * Ring.multichoose y (p - a))
      = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ (p - a)) * (Ring.multichoose x a * Ring.multichoose y (p - a)) := by
        ring
    _ = (-1 : ℝ) ^ p * (Ring.multichoose x a * Ring.multichoose y (p - a)) := by rw [hpow]

private lemma multichoose_nat_eq_factorial (N d : ℕ) (hN : 1 ≤ N) :
    Ring.multichoose (N : ℝ) d =
      ((N - 1 + d).factorial : ℝ) / (((N - 1).factorial : ℝ) * (d.factorial : ℝ)) := by
  induction d with
  | zero =>
    have hne : ((N - 1).factorial : ℝ) ≠ 0 := by positivity
    simp [hne]
  | succ d ih =>
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd1
    rw [multichoose_succ_real, ih]
    have hstep : N - 1 + (d + 1) = (N - 1 + d) + 1 := by omega
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [hN1]
    have hne1 : ((N - 1).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (d.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hd1]
    ring

private def chi2Moment (n p : ℕ) : ℝ :=
  ∏ j ∈ Finset.range p, ((n + 2 * j : ℕ) : ℝ)

private lemma chi2Moment_pos (n p : ℕ) (hn : 1 ≤ n) : 0 < chi2Moment n p := by
  unfold chi2Moment
  refine Finset.prod_pos fun j _ => ?_
  have : 0 < n + 2 * j := by omega
  exact_mod_cast this

private lemma chi2Moment_eq_multichoose (n p : ℕ) :
    chi2Moment n p = (2 : ℝ) ^ p * (p.factorial : ℝ) * Ring.multichoose ((n : ℝ) / 2) p := by
  induction p with
  | zero => simp [chi2Moment]
  | succ p ih =>
    unfold chi2Moment at ih ⊢
    rw [Finset.prod_range_succ, ih]
    have hsucc := multichoose_succ_real ((n : ℝ) / 2) p
    rw [Nat.factorial_succ]
    push_cast at hsucc ⊢
    linear_combination (2 : ℝ) ^ p * (p.factorial : ℝ) * (2 * hsucc.symm)

private lemma chi2Moment_one (p : ℕ) :
    chi2Moment 1 p = ((2 * p - 1).doubleFactorial : ℝ) := by
  induction p with
  | zero => simp [chi2Moment]
  | succ p ih =>
    unfold chi2Moment at ih ⊢
    rw [Finset.prod_range_succ, ih]
    have h1 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    rw [h1, doubleFactorial_two_mul_add_one]
    push_cast
    ring

private lemma chi2Moment_two (p : ℕ) :
    chi2Moment 2 p = (2 : ℝ) ^ p * (p.factorial : ℝ) := by
  induction p with
  | zero => simp [chi2Moment]
  | succ p ih =>
    unfold chi2Moment at ih ⊢
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma chi2Moment_succ_right (n p : ℕ) :
    chi2Moment n (p + 1) = ((n + 2 * p : ℕ) : ℝ) * chi2Moment n p := by
  unfold chi2Moment
  rw [Finset.prod_range_succ, mul_comm]

private lemma chi2Moment_succ_shift (n p : ℕ) :
    chi2Moment n (p + 1) = (n : ℝ) * chi2Moment (n + 2) p := by
  unfold chi2Moment
  rw [Finset.prod_range_succ']
  simp only [mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have : n + 2 * (j + 1) = n + 2 + 2 * j := by omega
  rw [this]

private lemma chi2Moment_add (n m p : ℕ) :
    chi2Moment (n + m) p =
      ∑ a ∈ Finset.range (p + 1),
        (p.choose a : ℝ) * chi2Moment n a * chi2Moment m (p - a) := by
  rw [chi2Moment_eq_multichoose, Nat.cast_add, add_div, multichoose_add_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [chi2Moment_eq_multichoose n a, chi2Moment_eq_multichoose m (p - a)]
  have hpow : (2 : ℝ) ^ a * (2 : ℝ) ^ (p - a) = (2 : ℝ) ^ p := by
    rw [← pow_add, Nat.add_sub_cancel' hap]
  have hch : (p.choose a : ℝ) * (a.factorial : ℝ) * ((p - a).factorial : ℝ) = (p.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hap
  calc
    (2 : ℝ) ^ p * (p.factorial : ℝ) *
        (Ring.multichoose ((n : ℝ) / 2) a * Ring.multichoose ((m : ℝ) / 2) (p - a))
      = ((2 : ℝ) ^ a * (2 : ℝ) ^ (p - a)) *
          ((p.choose a : ℝ) * (a.factorial : ℝ) * ((p - a).factorial : ℝ)) *
          (Ring.multichoose ((n : ℝ) / 2) a * Ring.multichoose ((m : ℝ) / 2) (p - a)) := by
        rw [hpow, hch]
    _ = (p.choose a : ℝ) *
          ((2 : ℝ) ^ a * (a.factorial : ℝ) * Ring.multichoose ((n : ℝ) / 2) a) *
          ((2 : ℝ) ^ (p - a) * ((p - a).factorial : ℝ) * Ring.multichoose ((m : ℝ) / 2) (p - a)) := by
        ring

private lemma factorial_add_two_mul (n j : ℕ) (hn : 1 ≤ n) :
    ((n - 1 + 2 * j).factorial : ℝ) =
      ((n - 1).factorial : ℝ) * chi2Moment n j *
        ∏ m ∈ Finset.range j, ((n + 2 * m + 1 : ℕ) : ℝ) := by
  induction j with
  | zero => simp [chi2Moment]
  | succ j ih =>
    have hstep : n - 1 + 2 * (j + 1) = (n - 1 + 2 * j + 1) + 1 := by omega
    have h1 : n - 1 + 2 * j + 1 = n + 2 * j := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, chi2Moment_succ_right,
      Finset.prod_range_succ, h1, Nat.cast_mul, Nat.cast_mul, ih]
    ring

private noncomputable def stdGauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

private instance instIsProbabilityMeasureStdGauss (n : ℕ) : IsProbabilityMeasure (stdGauss n) := by
  unfold stdGauss
  infer_instance

private def sumSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i) ^ 2

private lemma allLp_sumSq (n : ℕ) : AllLp (stdGauss n) (sumSq (n := n)) :=
  AllLp.finset_sum Finset.univ fun i _ => (allLp_eval_stdGauss i).pow 2

private lemma integral_sumSq_pow (n p : ℕ) :
    ∫ x, (sumSq x) ^ p ∂stdGauss n = chi2Moment n p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | zero => simp [chi2Moment, stdGauss]
    | succ p =>
      simp [sumSq, chi2Moment, Finset.prod_range_succ']
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
    change ∫ x, (sumSq x) ^ p ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) = _
    rw [← hmp.integral_comp']
    have hsum : ∀ z : ℝ × (Fin n → ℝ),
        sumSq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z) =
          z.1 ^ 2 + sumSq z.2 := by
      intro z
      simp [sumSq, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hsum, add_pow]
    change ∫ x : ℝ × (Fin n → ℝ),
      ∑ m ∈ Finset.range (p + 1), (x.1 ^ 2) ^ m * (sumSq x.2) ^ (p - m) * (p.choose m : ℝ)
      ∂((gaussianReal 0 1).prod (stdGauss n)) = _
    have hint : ∀ a ∈ Finset.range (p + 1),
        Integrable (fun z : ℝ × (Fin n → ℝ) => (z.1 ^ 2) ^ a * (sumSq z.2) ^ (p - a) * (p.choose a : ℝ))
          ((gaussianReal 0 1).prod (stdGauss n)) := by
      intro a _
      have h1 : AllLp ((gaussianReal 0 1).prod (stdGauss n)) (fun z : ℝ × (Fin n → ℝ) => z.1) :=
        allLp_id_gaussianReal.comp_measurePreserving measurePreserving_fst
      have h2 : AllLp ((gaussianReal 0 1).prod (stdGauss n)) (fun z : ℝ × (Fin n → ℝ) => sumSq z.2) :=
        (allLp_sumSq n).comp_measurePreserving measurePreserving_snd
      exact ((((h1.pow 2).pow a).mul (h2.pow (p - a))).mul (AllLp.const _)).integrable
    rw [integral_finsetSum _ hint]
    rw [show n + 1 = 1 + n by omega, chi2Moment_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hrew : (fun z : ℝ × (Fin n → ℝ) => (z.1 ^ 2) ^ a * (sumSq z.2) ^ (p - a) * (p.choose a : ℝ)) =
        (fun z : ℝ × (Fin n → ℝ) => (p.choose a : ℝ) * (z.1 ^ (2 * a) * (sumSq z.2) ^ (p - a))) := by
      ext z; rw [← pow_mul]; ring
    rw [hrew, integral_const_mul,
      integral_prod_mul (f := fun t : ℝ => t ^ (2 * a)) (g := fun y : Fin n → ℝ => (sumSq y) ^ (p - a)),
      gaussianReal_moment_even, ih (p - a)]
    rw [NNReal.coe_one, one_pow, mul_one, chi2Moment_one]
    ring

/-! ## Part 4: Formal Power Series Identity `((1 - a X)^2 - r^2 X^2)^{-n/2}` -/

private lemma powerSeries_ode_unique {A B P Q : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 1)
    (h0 : PowerSeries.constantCoeff P = PowerSeries.constantCoeff Q)
    (hP : A * PowerSeries.derivative ℝ P = B * P)
    (hQ : A * PowerSeries.derivative ℝ Q = B * Q) :
    P = Q := by
  suffices h : P - Q = 0 from sub_eq_zero.mp h
  set R := P - Q
  have hR0 : PowerSeries.constantCoeff R = 0 := by simp [R, h0]
  have hRode : A * PowerSeries.derivative ℝ R = B * R := by
    simp only [R, map_sub, mul_sub, hP, hQ]
  ext m
  have hstrong : ∀ k ≤ m, PowerSeries.coeff k R = 0 := by
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hR0
    | succ m ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · have hcoeff := congrArg (PowerSeries.coeff m) hRode
        have hBR : PowerSeries.coeff m (B * R) = 0 := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a B * PowerSeries.coeff b R)]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [ih (m - i) (Nat.sub_le m i), mul_zero]
        rw [hBR, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a A * PowerSeries.coeff b (PowerSeries.derivative ℝ R))] at hcoeff
        rw [Finset.sum_eq_single 0] at hcoeff
        · rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hA, one_mul,
            PowerSeries.coeff_derivative] at hcoeff
          have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp hcoeff).resolve_right hne
        · intro i hi hne
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : m - i + 1 ≤ m := by omega
          rw [PowerSeries.coeff_derivative, ih (m - i + 1) hsub, zero_mul, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hmem
  exact hstrong m le_rfl

private noncomputable def negBinomSeries (n : ℕ) (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => Ring.multichoose ((n : ℝ) / 2) m * c ^ m

private lemma negBinomSeries_ode (n : ℕ) (c : ℝ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative ℝ (negBinomSeries n c) =
      PowerSeries.C ((n : ℝ) / 2 * c) * negBinomSeries n c := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp [negBinomSeries]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [negBinomSeries, PowerSeries.coeff_mk]
    have h1 := multichoose_succ_real ((n : ℝ) / 2) (m + 1)
    push_cast at h1 ⊢
    linear_combination c ^ (m + 2) * h1

private lemma negBinomSeries_prod_ode (n : ℕ) (a r : ℝ) :
    (1 - PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.C (a ^ 2 - r ^ 2) * PowerSeries.X ^ 2) *
        PowerSeries.derivative ℝ (negBinomSeries n (a + r) * negBinomSeries n (a - r)) =
      (PowerSeries.C ((n : ℝ) * a) - PowerSeries.C ((n : ℝ) * (a ^ 2 - r ^ 2)) * PowerSeries.X) *
        (negBinomSeries n (a + r) * negBinomSeries n (a - r)) := by
  set F := negBinomSeries n (a + r)
  set G := negBinomSeries n (a - r)
  set L1 : PowerSeries ℝ := 1 - PowerSeries.C (a + r) * PowerSeries.X
  set L2 : PowerSeries ℝ := 1 - PowerSeries.C (a - r) * PowerSeries.X
  have hA : (1 - PowerSeries.C (2 * a) * PowerSeries.X +
      PowerSeries.C (a ^ 2 - r ^ 2) * PowerSeries.X ^ 2) = L1 * L2 := by
    have ha1 : 2 * a = (a + r) + (a - r) := by ring
    have ha2 : a ^ 2 - r ^ 2 = (a + r) * (a - r) := by ring
    rw [ha1, ha2]
    simp only [L1, L2, map_add, map_mul]
    ring
  have hF := negBinomSeries_ode n (a + r)
  have hG := negBinomSeries_ode n (a - r)
  have hB : PowerSeries.C ((n : ℝ) * a) - PowerSeries.C ((n : ℝ) * (a ^ 2 - r ^ 2)) * PowerSeries.X =
      PowerSeries.C ((n : ℝ) / 2 * (a + r)) * L2 + PowerSeries.C ((n : ℝ) / 2 * (a - r)) * L1 := by
    have hb1 : (n : ℝ) * a = (n : ℝ) / 2 * (a + r) + (n : ℝ) / 2 * (a - r) := by ring
    have hb2 : (n : ℝ) * (a ^ 2 - r ^ 2) =
        (n : ℝ) / 2 * (a + r) * (a - r) + (n : ℝ) / 2 * (a - r) * (a + r) := by ring
    rw [hb1, hb2]
    simp only [L1, L2, map_add, map_mul]
    ring
  rw [hA, hB, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    L1 * L2 * (F * PowerSeries.derivative ℝ G + G * PowerSeries.derivative ℝ F)
      = L1 * F * (L2 * PowerSeries.derivative ℝ G) + L2 * G * (L1 * PowerSeries.derivative ℝ F) := by
        ring
    _ = L1 * F * (PowerSeries.C ((n : ℝ) / 2 * (a - r)) * G) +
          L2 * G * (PowerSeries.C ((n : ℝ) / 2 * (a + r)) * F) := by
        rw [hF, hG]
    _ = (PowerSeries.C ((n : ℝ) / 2 * (a + r)) * L2 + PowerSeries.C ((n : ℝ) / 2 * (a - r)) * L1) *
          (F * G) := by
        ring

private noncomputable def rhsTerm (n : ℕ) (a r : ℝ) (m j : ℕ) : ℝ :=
  if 2 * j ≤ m then
    Ring.multichoose ((n : ℝ) / 2) j * Ring.multichoose ((n + 2 * j : ℕ) : ℝ) (m - 2 * j) *
      a ^ (m - 2 * j) * r ^ (2 * j)
  else 0

private noncomputable def rhsCoeff (n : ℕ) (a r : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), rhsTerm n a r m j

private noncomputable def rhsSeries (n : ℕ) (a r : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (rhsCoeff n a r)

private lemma rhsTerm_zero_step (n : ℕ) (a r : ℝ) (M : ℕ) (hM : 2 ≤ M) :
    ((M + 1 : ℕ) : ℝ) * rhsTerm n a r (M + 1) 0 -
      ((2 * M + n : ℕ) : ℝ) * a * rhsTerm n a r M 0 +
      ((M - 1 + n : ℕ) : ℝ) * a ^ 2 * rhsTerm n a r (M - 1) 0 = 0 := by
  have hM1 : M = (M - 1) + 1 := by omega
  have hM2 : M + 1 = (M - 1) + 2 := by omega
  simp only [rhsTerm, mul_zero, Nat.zero_le, ite_true, Ring.multichoose_zero_right, one_mul,
    Nat.add_zero, Nat.sub_zero, pow_zero, mul_one]
  set d := M - 1
  have h1 := multichoose_succ_real (n : ℝ) (d + 1)
  have h2 := multichoose_succ_real (n : ℝ) d
  rw [hM2, hM1]
  push_cast at h1 h2 ⊢
  linear_combination a ^ (d + 2) * h1 - a ^ (d + 2) * h2

private lemma rhsTerm_succ_step (n : ℕ) (a r : ℝ) (M j : ℕ) (hM : 2 ≤ M) :
    ((M + 1 : ℕ) : ℝ) * rhsTerm n a r (M + 1) (j + 1) -
      ((2 * M + n : ℕ) : ℝ) * a * rhsTerm n a r M (j + 1) +
      ((M - 1 + n : ℕ) : ℝ) * a ^ 2 * rhsTerm n a r (M - 1) (j + 1) =
    r ^ 2 * ((M - 1 + n : ℕ) : ℝ) * rhsTerm n a r (M - 1) j := by
  have hc : 2 * ((j + 1 : ℕ) : ℝ) * Ring.multichoose ((n : ℝ) / 2) (j + 1) =
      ((n + 2 * j : ℕ) : ℝ) * Ring.multichoose ((n : ℝ) / 2) j := by
    have h := multichoose_succ_real ((n : ℝ) / 2) j
    push_cast at h ⊢
    linear_combination 2 * h
  by_cases hA : M + 1 < 2 * (j + 1)
  · have h1 : ¬ 2 * (j + 1) ≤ M + 1 := by omega
    have h2 : ¬ 2 * (j + 1) ≤ M := by omega
    have h3 : ¬ 2 * (j + 1) ≤ M - 1 := by omega
    have h4 : ¬ 2 * j ≤ M - 1 := by omega
    simp [rhsTerm, h1, h2, h3, h4]
  · by_cases hB : M + 1 = 2 * (j + 1)
    · have h1 : 2 * (j + 1) ≤ M + 1 := by omega
      have h2 : ¬ 2 * (j + 1) ≤ M := by omega
      have h3 : ¬ 2 * (j + 1) ≤ M - 1 := by omega
      have h4 : 2 * j ≤ M - 1 := by omega
      have hd1 : M + 1 - 2 * (j + 1) = 0 := by omega
      have hd4 : M - 1 - 2 * j = 0 := by omega
      have hM1n : M - 1 + n = n + 2 * j := by omega
      simp only [rhsTerm, h1, h2, h3, h4, ite_true, ite_false, hd1, hd4,
        Ring.multichoose_zero_right, pow_zero, mul_one, mul_zero, sub_zero, add_zero]
      rw [hB, hM1n]
      push_cast at hc ⊢
      linear_combination r ^ (2 * j + 2) * hc
    · by_cases hC : M = 2 * (j + 1)
      · have h1 : 2 * (j + 1) ≤ M + 1 := by omega
        have h2 : 2 * (j + 1) ≤ M := by omega
        have h3 : ¬ 2 * (j + 1) ≤ M - 1 := by omega
        have h4 : 2 * j ≤ M - 1 := by omega
        have hd1 : M + 1 - 2 * (j + 1) = 1 := by omega
        have hd2 : M - 2 * (j + 1) = 0 := by omega
        have hd4 : M - 1 - 2 * j = 1 := by omega
        have hM1n : M - 1 + n = n + 2 * j + 1 := by omega
        simp only [rhsTerm, h1, h2, h3, h4, ite_true, ite_false, hd1, hd2, hd4,
          Ring.multichoose_zero_right, Ring.multichoose_one_right, pow_zero, pow_one, mul_one,
          mul_zero, add_zero]
        rw [hM1n, hC]
        push_cast at hc ⊢
        linear_combination ((n : ℝ) + 2 * (j : ℝ) + 1) * a * r ^ (2 * j + 2) * hc
      · have h3 : 2 * (j + 1) ≤ M - 1 := by omega
        have h1 : 2 * (j + 1) ≤ M + 1 := by omega
        have h2 : 2 * (j + 1) ≤ M := by omega
        have h4 : 2 * j ≤ M - 1 := by omega
        set d := M - 1 - 2 * (j + 1)
        have hd1 : M + 1 - 2 * (j + 1) = d + 2 := by omega
        have hd2 : M - 2 * (j + 1) = d + 1 := by omega
        have hd3 : M - 1 - 2 * (j + 1) = d := rfl
        have hd4 : M - 1 - 2 * j = d + 2 := by omega
        have hM1 : M + 1 = 2 * (j + 1) + (d + 2) := by omega
        have hM0 : M = 2 * (j + 1) + (d + 1) := by omega
        have hMm1 : M - 1 = 2 * (j + 1) + d := by omega
        simp only [rhsTerm, h1, h2, h3, h4, ite_true, hd1, hd2, hd3, hd4]
        set N : ℝ := ((n + 2 * j : ℕ) : ℝ)
        have hN2 : ((n + 2 * (j + 1) : ℕ) : ℝ) = N + 2 := by
          simp only [N]; push_cast; ring
        have hs1 := multichoose_succ_real (N + 2) (d + 1)
        have hs2 := multichoose_succ_real (N + 2) d
        have hpas := Ring.multichoose_succ_succ (N + 1) (d + 1)
        have hsh := multichoose_shift_real N (d + 2)
        have hd11 : d + 1 + 1 = d + 2 := rfl
        rw [show (N + 1) + 1 = N + 2 by ring, hd11] at hpas
        rw [hd11] at hs1
        rw [hN2, hM1, hMm1, hM0]
        have hNdef : ((n : ℝ) + 2 * (j : ℝ)) = N := by simp only [N]; push_cast; ring
        push_cast at hc hs1 hs2 hpas hsh ⊢
        linear_combination
          Ring.multichoose ((n : ℝ) / 2) (j + 1) * a ^ (d + 2) * r ^ (2 * j + 2) *
            (hs1 - hs2 + (2 * (j : ℝ) + 2) * hpas) +
          Ring.multichoose (N + 1) (d + 2) * a ^ (d + 2) * r ^ (2 * j + 2) * hc +
          Ring.multichoose ((n : ℝ) / 2) j * a ^ (d + 2) * r ^ (2 * j + 2) * hsh -
          (Ring.multichoose ((n : ℝ) / 2) (j + 1) * Ring.multichoose (N + 2) (d + 1) -
            Ring.multichoose ((n : ℝ) / 2) (j + 1) * Ring.multichoose (N + 2) d +
            Ring.multichoose ((n : ℝ) / 2) j * Ring.multichoose N (d + 2)) *
            a ^ (d + 2) * r ^ (2 * j + 2) * hNdef

private lemma rhsSeries_ode (n : ℕ) (a r : ℝ) :
    (1 - PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.C (a ^ 2 - r ^ 2) * PowerSeries.X ^ 2) *
        PowerSeries.derivative ℝ (rhsSeries n a r) =
      (PowerSeries.C ((n : ℝ) * a) - PowerSeries.C ((n : ℝ) * (a ^ 2 - r ^ 2)) * PowerSeries.X) *
        rhsSeries n a r := by
  ext m
  have hL : PowerSeries.coeff m
      ((1 - PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.C (a ^ 2 - r ^ 2) * PowerSeries.X ^ 2) *
        PowerSeries.derivative ℝ (rhsSeries n a r)) =
      PowerSeries.coeff m (PowerSeries.derivative ℝ (rhsSeries n a r)) -
      2 * a * PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℝ (rhsSeries n a r)) +
      (a ^ 2 - r ^ 2) * PowerSeries.coeff m (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (rhsSeries n a r)) := by
    rw [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hR : PowerSeries.coeff m
      ((PowerSeries.C ((n : ℝ) * a) - PowerSeries.C ((n : ℝ) * (a ^ 2 - r ^ 2)) * PowerSeries.X) *
        rhsSeries n a r) =
      (n : ℝ) * a * PowerSeries.coeff m (rhsSeries n a r) -
      (n : ℝ) * (a ^ 2 - r ^ 2) * PowerSeries.coeff m (PowerSeries.X * rhsSeries n a r) := by
    rw [sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rw [hL, hR]
  match m with
  | 0 =>
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      pow_two, mul_assoc, add_zero, rhsSeries, PowerSeries.coeff_mk]
    simp [rhsCoeff, Finset.sum_range_succ, rhsTerm]
  | 1 =>
    have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (rhsSeries n a r)) = 0 := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    rw [hX2_1, mul_zero, add_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [rhsSeries, PowerSeries.coeff_mk]
    have h2 : Ring.multichoose (n : ℝ) 2 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have hs := multichoose_succ_real (n : ℝ) 1
      rw [Ring.multichoose_one_right] at hs
      push_cast at hs
      linarith
    have hc0 : rhsCoeff n a r 0 = 1 := by
      simp [rhsCoeff, rhsTerm]
    have hc1 : rhsCoeff n a r 1 = (n : ℝ) * a := by
      simp [rhsCoeff, Finset.sum_range_succ, rhsTerm]
    have hc2 : rhsCoeff n a r 2 = (n : ℝ) * ((n : ℝ) + 1) / 2 * a ^ 2 + (n : ℝ) / 2 * r ^ 2 := by
      simp only [rhsCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, rhsTerm,
        zero_add, mul_zero, Nat.zero_le, ite_true, Nat.add_zero, Nat.sub_zero, pow_zero, mul_one,
        mul_one, le_refl, Nat.sub_self, Ring.multichoose_zero_right, Ring.multichoose_one_right, h2]
      norm_num
    rw [hc0, hc1, hc2]
    norm_num
    ring
  | M + 2 =>
    have hX2 : PowerSeries.coeff (M + 2) (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (rhsSeries n a r)) =
        PowerSeries.coeff M (PowerSeries.derivative ℝ (rhsSeries n a r)) := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    rw [hX2, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [rhsSeries, PowerSeries.coeff_mk]
    have hsum_eq :
        ((M + 3 : ℕ) : ℝ) * rhsCoeff n a r (M + 3) -
        ((2 * (M + 2) + n : ℕ) : ℝ) * a * rhsCoeff n a r (M + 2) +
        ((M + 1 + n : ℕ) : ℝ) * a ^ 2 * rhsCoeff n a r (M + 1) =
        r ^ 2 * ((M + 1 + n : ℕ) : ℝ) * rhsCoeff n a r (M + 1) := by
      have hpad1 : rhsCoeff n a r (M + 2) = ∑ j ∈ Finset.range (M + 4), rhsTerm n a r (M + 2) j := by
        symm
        unfold rhsCoeff
        rw [Finset.sum_range_succ]
        have h1 : ¬ 2 * (M + 3) ≤ M + 2 := by omega
        simp [rhsTerm, h1]
      have hpad2 : rhsCoeff n a r (M + 1) = ∑ j ∈ Finset.range (M + 4), rhsTerm n a r (M + 1) j := by
        symm
        unfold rhsCoeff
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : ¬ 2 * (M + 2) ≤ M + 1 := by omega
        have h2 : ¬ 2 * (M + 3) ≤ M + 1 := by omega
        simp [rhsTerm, h1, h2]
      have hpadR : rhsCoeff n a r (M + 1) = ∑ j ∈ Finset.range (M + 3), rhsTerm n a r (M + 1) j := by
        symm
        unfold rhsCoeff
        rw [Finset.sum_range_succ]
        have h1 : ¬ 2 * (M + 2) ≤ M + 1 := by omega
        simp [rhsTerm, h1]
      conv_lhs =>
        rw [hpad1, hpad2]
        unfold rhsCoeff
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [hpadR, Finset.mul_sum, Finset.sum_range_succ']
      rw [show M + 1 + n = (M + 2) - 1 + n by omega, show M + 1 = (M + 2) - 1 by omega]
      have h0 := rhsTerm_zero_step n a r (M + 2) (by omega)
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact rhsTerm_succ_step n a r (M + 2) j (by omega)
    push_cast at hsum_eq ⊢
    linear_combination hsum_eq

private lemma negBinomSeries_mul_eq_rhsSeries (n : ℕ) (a r : ℝ) :
    negBinomSeries n (a + r) * negBinomSeries n (a - r) = rhsSeries n a r := by
  refine powerSeries_ode_unique ?_ ?_ (negBinomSeries_prod_ode n a r) (rhsSeries_ode n a r)
  · simp
  · simp [negBinomSeries, rhsSeries, rhsCoeff, rhsTerm]

private lemma series_coeff_identity (n k : ℕ) (a r : ℝ) :
    ∑ p ∈ Finset.range (2 * k + 1),
      Ring.multichoose ((n : ℝ) / 2) p * Ring.multichoose ((n : ℝ) / 2) (2 * k - p) *
        (a + r) ^ p * (a - r) ^ (2 * k - p) =
    ∑ j ∈ Finset.range (k + 1),
      Ring.multichoose ((n : ℝ) / 2) j *
        Ring.multichoose ((n + 2 * j : ℕ) : ℝ) (2 * k - 2 * j) *
        a ^ (2 * k - 2 * j) * r ^ (2 * j) := by
  have h := congrArg (PowerSeries.coeff (2 * k)) (negBinomSeries_mul_eq_rhsSeries n a r)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => PowerSeries.coeff p (negBinomSeries n (a + r)) *
      PowerSeries.coeff q (negBinomSeries n (a - r)))] at h
  simp only [negBinomSeries, rhsSeries, PowerSeries.coeff_mk] at h
  have hL : ∑ p ∈ Finset.range (2 * k + 1),
      Ring.multichoose ((n : ℝ) / 2) p * (a + r) ^ p *
        (Ring.multichoose ((n : ℝ) / 2) (2 * k - p) * (a - r) ^ (2 * k - p)) =
      ∑ p ∈ Finset.range (2 * k + 1),
        Ring.multichoose ((n : ℝ) / 2) p * Ring.multichoose ((n : ℝ) / 2) (2 * k - p) *
          (a + r) ^ p * (a - r) ^ (2 * k - p) := by
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hL] at h
  rw [h]
  unfold rhsCoeff
  rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 2 * k + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hle : 2 * j ≤ 2 * k := by
      have := Finset.mem_range.mp hj
      omega
    simp [rhsTerm, hle]
  · intro j _ hj
    have hgt : ¬ 2 * j ≤ 2 * k := by
      have := Finset.mem_range.not.mp hj
      omega
    simp [rhsTerm, hgt]

/-! ## Part 5: 2D `SO(2)`-Invariance of `stdGaussN2 n` & Diagonalization -/

private noncomputable def gauss2 : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 => gaussianReal 0 1

private instance instIsProbabilityMeasureGauss2 : IsProbabilityMeasure gauss2 := by
  unfold gauss2
  infer_instance

private lemma gauss2_eq_withDensity :
    gauss2 = volume.withDensity (fun x : Fin 2 → ℝ => gaussianPDF 0 1 (x 0) * gaussianPDF 0 1 (x 1)) := by
  unfold gauss2
  refine Measure.pi_eq (μ := fun _ : Fin 2 => gaussianReal 0 1) fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi fun i => hS i)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun i => hS i)]
  let e := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hmp : MeasurePreserving e (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  have he0 : ∀ p : ℝ × ℝ, e p 0 = p.1 := fun ⟨x, y⟩ => by
    simp [e, MeasurableEquiv.finTwoArrow]
  have he1 : ∀ p : ℝ × ℝ, e p 1 = p.2 := fun ⟨x, y⟩ => by
    simp [e, MeasurableEquiv.finTwoArrow]
  have hind : ∀ p : ℝ × ℝ,
      (Set.pi Set.univ S).indicator (fun x : Fin 2 → ℝ => gaussianPDF 0 1 (x 0) * gaussianPDF 0 1 (x 1))
        (e p) =
      (S 0).indicator (gaussianPDF 0 1) p.1 * (S 1).indicator (gaussianPDF 0 1) p.2 := by
    intro ⟨x, y⟩
    have hmem : e (x, y) ∈ Set.pi Set.univ S ↔ x ∈ S 0 ∧ y ∈ S 1 := by
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two, he0, he1]
    by_cases hx : x ∈ S 0 <;> by_cases hy : y ∈ S 1 <;>
      simp [Set.indicator, hmem, hx, hy, he0, he1]
  refine Eq.trans (lintegral_congr fun p => hind p) ?_
  rw [lintegral_prod_mul ((measurable_gaussianPDF 0 1).indicator (hS 0)).aemeasurable
    ((measurable_gaussianPDF 0 1).indicator (hS 1)).aemeasurable]
  rw [lintegral_indicator (hS 0), lintegral_indicator (hS 1), Fin.prod_univ_two,
    gaussianReal_apply 0 one_ne_zero (S 0), gaussianReal_apply 0 one_ne_zero (S 1)]

private def rot2Lin (c s : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![c, -s; s, c]

private lemma rot2Lin_apply_zero (c s : ℝ) (x : Fin 2 → ℝ) :
    rot2Lin c s x 0 = c * x 0 - s * x 1 := by
  simp [rot2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma rot2Lin_apply_one (c s : ℝ) (x : Fin 2 → ℝ) :
    rot2Lin c s x 1 = s * x 0 + c * x 1 := by
  simp [rot2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma measurePreserving_rot2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rot2Lin c s) gauss2 gauss2 := by
  have hdet : LinearMap.det (rot2Lin c s) = 1 := by
    rw [rot2Lin, LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hcont : Continuous (rot2Lin c s) := LinearMap.continuous_of_finiteDimensional _
  have hvol_map : Measure.map (rot2Lin c s) (volume : Measure (Fin 2 → ℝ)) = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
      hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  have hvol : MeasurePreserving (rot2Lin c s) volume volume := ⟨hcont.measurable, hvol_map⟩
  refine ⟨hcont.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hcont.measurable hA, gauss2_eq_withDensity,
    withDensity_apply _ (hcont.measurable hA), withDensity_apply _ hA]
  let ρ : (Fin 2 → ℝ) → ℝ≥0∞ := fun x => gaussianPDF 0 1 (x 0) * gaussianPDF 0 1 (x 1)
  have hρ_meas : Measurable ρ :=
    ((measurable_gaussianPDF 0 1).comp (measurable_pi_apply 0)).mul
      ((measurable_gaussianPDF 0 1).comp (measurable_pi_apply 1))
  have hρ_inv : ∀ x : Fin 2 → ℝ, ρ (rot2Lin c s x) = ρ x := by
    intro x
    simp only [ρ, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [rot2Lin_apply_zero, rot2Lin_apply_one]
    have hsq : (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
    calc
      (√(2 * π))⁻¹ * Real.exp (-(c * x 0 - s * x 1) ^ 2 / 2) *
          ((√(2 * π))⁻¹ * Real.exp (-(s * x 0 + c * x 1) ^ 2 / 2))
        = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
            (Real.exp (-(c * x 0 - s * x 1) ^ 2 / 2) * Real.exp (-(s * x 0 + c * x 1) ^ 2 / 2)) := by
          ring
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
            Real.exp (-((c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) := by rw [hsq]
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (Real.exp (-x 0 ^ 2 / 2) * Real.exp (-x 1 ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (√(2 * π))⁻¹ * Real.exp (-x 0 ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-x 1 ^ 2 / 2)) := by
          ring
  calc
    ∫⁻ x in rot2Lin c s ⁻¹' A, ρ x ∂volume
      = ∫⁻ x in rot2Lin c s ⁻¹' A, ρ (rot2Lin c s x) ∂volume := by
        simp_rw [hρ_inv]
    _ = ∫⁻ x, (A.indicator ρ) (rot2Lin c s x) ∂volume := by
        rw [← lintegral_indicator (hcont.measurable hA)]
        refine lintegral_congr fun x => ?_
        by_cases hx : rot2Lin c s x ∈ A <;> simp [Set.indicator, hx]
    _ = ∫⁻ y, A.indicator ρ y ∂volume := by
        have hlm := lintegral_map (hρ_meas.indicator hA) hcont.measurable
          (μ := (volume : Measure (Fin 2 → ℝ)))
        rw [hvol.map_eq] at hlm
        exact hlm.symm
    _ = ∫⁻ y in A, ρ y ∂volume := lintegral_indicator hA _

private def curryN2 (n : ℕ) : ((Fin n × Fin 2) → ℝ) ≃ᵐ (Fin n → Fin 2 → ℝ) where
  toEquiv := Equiv.curry (Fin n) (Fin 2) ℝ
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply (i, j)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro ⟨i, j⟩
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurePreserving_curryN2 (n : ℕ) :
    MeasurePreserving (curryN2 n) (stdGaussN2 n) (Measure.pi fun _ : Fin n => gauss2) := by
  have hsymm : MeasurePreserving (curryN2 n).symm
      (Measure.pi fun _ : Fin n => gauss2) (stdGaussN2 n) := by
    refine ⟨(curryN2 n).symm.measurable, ?_⟩
    unfold stdGaussN2
    refine (Measure.pi_eq fun S _ => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : (curryN2 n).symm ⁻¹' Set.pi Set.univ S =
        Set.pi Set.univ fun i : Fin n => Set.pi Set.univ fun j : Fin 2 => S (i, j) := by
      ext f
      simp [curryN2, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [gauss2, Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact hsymm.symm

private def rotY {n : ℕ} (c s : ℝ) (Y : (Fin n × Fin 2) → ℝ) : (Fin n × Fin 2) → ℝ :=
  (curryN2 n).symm fun i => rot2Lin c s (curryN2 n Y i)

private lemma rotY_apply_zero {n : ℕ} (c s : ℝ) (Y : (Fin n × Fin 2) → ℝ) (i : Fin n) :
    rotY c s Y (i, 0) = c * Y (i, 0) - s * Y (i, 1) := by
  simpa [rotY, curryN2] using rot2Lin_apply_zero c s (curryN2 n Y i)

private lemma rotY_apply_one {n : ℕ} (c s : ℝ) (Y : (Fin n × Fin 2) → ℝ) (i : Fin n) :
    rotY c s Y (i, 1) = s * Y (i, 0) + c * Y (i, 1) := by
  simpa [rotY, curryN2] using rot2Lin_apply_one c s (curryN2 n Y i)

private lemma measurePreserving_rotY (n : ℕ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rotY (n := n) c s) (stdGaussN2 n) (stdGaussN2 n) :=
  ((measurePreserving_curryN2 n).symm.comp
    (measurePreserving_pi _ _ fun _ => measurePreserving_rot2 c s hcs)).comp
    (measurePreserving_curryN2 n)

private lemma exists_rot_diag (u v : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      Real.sqrt (u ^ 2 + v ^ 2) * (c ^ 2 - s ^ 2) = u ∧
      2 * Real.sqrt (u ^ 2 + v ^ 2) * c * s = v := by
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · refine ⟨1, 0, by ring, ?_, ?_⟩
    · have huv : u ^ 2 + v ^ 2 = 0 := by nlinarith
      have hu : u = 0 := by nlinarith
      simp [hr0, hu]
    · have huv : u ^ 2 + v ^ 2 = 0 := by nlinarith
      have hv : v = 0 := by nlinarith
      simp [hr0, hv]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hru1 : 0 ≤ r + u := by nlinarith [sq_nonneg v]
    have hru2 : 0 ≤ r - u := by nlinarith [sq_nonneg v]
    let sgn : ℝ := if 0 ≤ v then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by by_cases hv : 0 ≤ v <;> simp [sgn, hv]
    have hsgn_abs : sgn * |v| = v := by
      by_cases hv : 0 ≤ v
      · simp [sgn, hv, abs_of_nonneg hv]
      · simp [sgn, hv, abs_of_neg (lt_of_not_ge hv)]
    let c := Real.sqrt ((r + u) / (2 * r))
    let s := sgn * Real.sqrt ((r - u) / (2 * r))
    have hc_sq : c ^ 2 = (r + u) / (2 * r) := Real.sq_sqrt (div_nonneg hru1 (by positivity))
    have hs_sq : s ^ 2 = (r - u) / (2 * r) := by
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (div_nonneg hru2 (by positivity))]
    refine ⟨c, s, ?_, ?_, ?_⟩
    · rw [hc_sq, hs_sq]; field_simp [hr0]; ring
    · rw [hc_sq, hs_sq]; field_simp [hr0]; ring
    · have hprod : Real.sqrt ((r + u) / (2 * r)) * Real.sqrt ((r - u) / (2 * r)) = |v| / (2 * r) := by
        rw [← Real.sqrt_mul (div_nonneg hru1 (by positivity))]
        have heq : (r + u) / (2 * r) * ((r - u) / (2 * r)) = (|v| / (2 * r)) ^ 2 := by
          field_simp [hr0]
          rw [sq_abs]
          linear_combination hr_sq
        rw [heq, Real.sqrt_sq (div_nonneg (abs_nonneg v) (by positivity))]
      calc
        2 * r * c * s = sgn * (2 * r * (Real.sqrt ((r + u) / (2 * r)) * Real.sqrt ((r - u) / (2 * r)))) := by
          simp only [c, s]; ring
        _ = sgn * (2 * r * (|v| / (2 * r))) := by rw [hprod]
        _ = sgn * |v| := by field_simp [hr0]
        _ = v := hsgn_abs

private lemma trW_rotY {n : ℕ} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (Y : (Fin n × Fin 2) → ℝ) :
    trW (rotY c s Y) = trW Y := by
  simp only [trW, w00, w11, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rotY_apply_zero, rotY_apply_one]
  linear_combination (Y (i, 0) ^ 2 + Y (i, 1) ^ 2) * hcs

private lemma detW_rotY {n : ℕ} (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (Y : (Fin n × Fin 2) → ℝ) :
    detW (rotY c s Y) = detW Y := by
  have h00 : w00 (rotY c s Y) = c ^ 2 * w00 Y - 2 * c * s * w01 Y + s ^ 2 * w11 Y := by
    simp only [w00, w11, w01, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rotY_apply_zero]; ring
  have h11 : w11 (rotY c s Y) = s ^ 2 * w00 Y + 2 * c * s * w01 Y + c ^ 2 * w11 Y := by
    simp only [w00, w11, w01, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rotY_apply_one]; ring
  have h01 : w01 (rotY c s Y) = c * s * w00 Y + (c ^ 2 - s ^ 2) * w01 Y - c * s * w11 Y := by
    simp only [w00, w11, w01, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rotY_apply_zero, rotY_apply_one]; ring
  simp only [detW, h00, h11, h01]
  linear_combination (w00 Y * w11 Y - w01 Y ^ 2) * (c ^ 2 + s ^ 2 + 1) * hcs

private lemma trSW_rotY {n : ℕ} (a u v c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : Real.sqrt (u ^ 2 + v ^ 2) * (c ^ 2 - s ^ 2) = u)
    (hv : 2 * Real.sqrt (u ^ 2 + v ^ 2) * c * s = v)
    (Y : (Fin n × Fin 2) → ℝ) :
    (a + u) * w00 (rotY c s Y) + 2 * v * w01 (rotY c s Y) + (a - u) * w11 (rotY c s Y) =
      (a + Real.sqrt (u ^ 2 + v ^ 2)) * w00 Y + (a - Real.sqrt (u ^ 2 + v ^ 2)) * w11 Y := by
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  simp only [w00, w11, w01, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rotY_apply_zero, rotY_apply_one, ← hu, ← hv]
  linear_combination
    (a * (Y (i, 0) ^ 2 + Y (i, 1) ^ 2) + r * (c ^ 2 + s ^ 2 + 1) * (Y (i, 0) ^ 2 - Y (i, 1) ^ 2)) * hcs

/-! ## Part 6: Auxiliary `GOE(2)` Representation & Column-Split Moments -/

private noncomputable def stdGauss3 : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

private instance instIsProbabilityMeasureStdGauss3 : IsProbabilityMeasure stdGauss3 := by
  unfold stdGauss3
  infer_instance

private lemma map_linear3_stdGauss3 (c0 c1 c2 : ℝ) :
    stdGauss3.map (fun p : ℝ × ℝ × ℝ => c0 * p.1 + c1 * p.2.1 + c2 * p.2.2) =
      gaussianReal 0
        (NNReal.mk (c0 ^ 2) (sq_nonneg _) + NNReal.mk (c1 ^ 2) (sq_nonneg _) +
          NNReal.mk (c2 ^ 2) (sq_nonneg _)) := by
  let μ2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h2 : μ2.map (fun q : ℝ × ℝ => c1 * q.1 + c2 * q.2) =
      gaussianReal 0 (NNReal.mk (c1 ^ 2) (sq_nonneg _) + NNReal.mk (c2 ^ 2) (sq_nonneg _)) := by
    have hcomp : (fun q : ℝ × ℝ => c1 * q.1 + c2 * q.2) =
        (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (c1 * ·) (c2 * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) (by fun_prop) (by fun_prop)]
    change ((gaussianReal 0 1).map (c1 * ·)) ∗ ((gaussianReal 0 1).map (c2 * ·)) = _
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    simp
  have hcomp3 : (fun p : ℝ × ℝ × ℝ => c0 * p.1 + c1 * p.2.1 + c2 * p.2.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (c0 * ·) (fun q : ℝ × ℝ => c1 * q.1 + c2 * q.2) := by
    ext ⟨a, u, v⟩; simp [add_assoc]
  rw [stdGauss3, hcomp3, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map (gaussianReal 0 1) μ2 (by fun_prop) (by fun_prop)]
  change ((gaussianReal 0 1).map (c0 * ·)) ∗ (μ2.map (fun q : ℝ × ℝ => c1 * q.1 + c2 * q.2)) = _
  rw [gaussianReal_map_const_mul, h2, gaussianReal_conv_gaussianReal]
  simp [add_assoc]

private lemma trW2_pow_eq_integral_stdGauss3 {n : ℕ} (k : ℕ) (Y : (Fin n × Fin 2) → ℝ) :
    (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) =
      (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
        ∫ p, ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k) ∂stdGauss3 := by
  let c0 := w00 Y + w11 Y
  let c1 := w00 Y - w11 Y
  let c2 := 2 * w01 Y
  let L : ℝ × ℝ × ℝ → ℝ := fun p => c0 * p.1 + c1 * p.2.1 + c2 * p.2.2
  have hlin : (fun p : ℝ × ℝ × ℝ => ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k)) =
      fun p => (L p) ^ (2 * k) := by
    ext ⟨a, u, v⟩
    simp only [L, c0, c1, c2]
    congr 1; ring
  have hint_map : ∫ p, (L p) ^ (2 * k) ∂stdGauss3 = ∫ x, x ^ (2 * k) ∂(stdGauss3.map L) :=
    (integral_map (by fun_prop) (continuous_pow (2 * k)).aestronglyMeasurable).symm
  rw [hlin, hint_map, map_linear3_stdGauss3, gaussianReal_moment_even]
  have hvar : ((NNReal.mk (c0 ^ 2) (sq_nonneg _) + NNReal.mk (c1 ^ 2) (sq_nonneg _) +
      NNReal.mk (c2 ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) = 2 * trW2 Y := by
    simp only [NNReal.coe_add, NNReal.coe_mk, c0, c1, c2, trW2]
    ring
  rw [hvar, mul_pow, factorial_two_mul_eq]
  have hne1 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hne3 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hne4 : ((2 * k - 1).doubleFactorial : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]

private def splitCols (n : ℕ) : ((Fin n × Fin 2) → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) where
  toEquiv :=
    { toFun := fun Y => (fun i => Y (i, 0), fun i => Y (i, 1))
      invFun := fun p x => if x.2 = 0 then p.1 x.1 else p.2 x.1
      left_inv := fun Y => by
        ext ⟨i, j⟩
        fin_cases j <;> simp
      right_inv := fun ⟨c1, c2⟩ => by
        ext i <;> simp }
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]; intro i; exact measurable_pi_apply (i, 0)
    · rw [measurable_pi_iff]; intro i; exact measurable_pi_apply (i, 1)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro ⟨i, j⟩
    fin_cases j
    · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_snd

private lemma splitCols_symm_zero {n : ℕ} (c1 c2 : Fin n → ℝ) (i : Fin n) :
    (splitCols n).symm (c1, c2) (i, 0) = c1 i := rfl

private lemma splitCols_symm_one {n : ℕ} (c1 c2 : Fin n → ℝ) (i : Fin n) :
    (splitCols n).symm (c1, c2) (i, 1) = c2 i := rfl

private lemma measurePreserving_splitCols (n : ℕ) :
    MeasurePreserving (splitCols n) (stdGaussN2 n) ((stdGauss n).prod (stdGauss n)) := by
  have hsymm : MeasurePreserving (splitCols n).symm ((stdGauss n).prod (stdGauss n)) (stdGaussN2 n) := by
    refine ⟨(splitCols n).symm.measurable, ?_⟩
    unfold stdGaussN2
    refine (Measure.pi_eq fun S _ => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : (splitCols n).symm ⁻¹' Set.pi Set.univ S =
        (Set.pi Set.univ fun i : Fin n => S (i, 0)) ×ˢ (Set.pi Set.univ fun i : Fin n => S (i, 1)) := by
      ext ⟨c1, c2⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        Prod.forall, Fin.forall_fin_two, splitCols_symm_zero, splitCols_symm_one, forall_and]
    rw [hpre, Measure.prod_prod, stdGauss, Measure.pi_pi, Measure.pi_pi,
      Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two, Finset.prod_mul_distrib]
  exact hsymm.symm

private lemma integral_w00_pow_mul_w11_pow (n p q : ℕ) :
    ∫ Y, (w00 Y) ^ p * (w11 Y) ^ q ∂stdGaussN2 n = chi2Moment n p * chi2Moment n q := by
  rw [← (measurePreserving_splitCols n).symm.integral_comp']
  have hrew : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      (w00 ((splitCols n).symm z)) ^ p * (w11 ((splitCols n).symm z)) ^ q =
        (sumSq z.1) ^ p * (sumSq z.2) ^ q := by
    intro ⟨c1, c2⟩
    simp [w00, w11, sumSq, splitCols_symm_zero, splitCols_symm_one]
  simp_rw [hrew]
  rw [integral_prod_mul (f := fun c1 : Fin n → ℝ => (sumSq c1) ^ p)
    (g := fun c2 : Fin n → ℝ => (sumSq c2) ^ q),
    integral_sumSq_pow, integral_sumSq_pow]

private lemma integral_coord_mul_sumSq_pow_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (p : ℕ) :
    ∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n = 0 := by
  let g : Fin n → ℝ → ℝ := fun k t => if k = i then -t else t
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x k => g k (x k)
  have hf_mp : MeasurePreserving f (stdGauss n) (stdGauss n) := by
    unfold stdGauss
    refine measurePreserving_pi (ι := Fin n) (fun _ => gaussianReal 0 1)
      (fun _ => gaussianReal 0 1) (f := g) fun k => ?_
    by_cases hk : k = i
    · subst hk
      have hg : g k = fun t => -t := by ext t; simp [g]
      rw [hg]
      refine ⟨measurable_neg, ?_⟩
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    · have hg : g k = id := by ext t; simp [g, hk]
      rw [hg]
      exact MeasurePreserving.id (gaussianReal 0 1)
  have hsum : ∀ x, sumSq (f x) = sumSq x := by
    intro x
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i <;> simp [f, g, hk]
  have hneg : ∀ x, f x i * f x j * (sumSq (f x)) ^ p = -(x i * x j * (sumSq x) ^ p) := by
    intro x
    rw [hsum]
    simp [f, g, hij.symm]
  have hcomp : ∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n =
      ∫ x, f x i * f x j * (sumSq (f x)) ^ p ∂stdGauss n := by
    have haesm : AEStronglyMeasurable (fun x : Fin n → ℝ => x i * x j * (sumSq x) ^ p) (stdGauss n) :=
      (((allLp_eval_stdGauss i).mul (allLp_eval_stdGauss j)).mul ((allLp_sumSq n).pow p)).integrable.aestronglyMeasurable
    conv_lhs => rw [← hf_mp.map_eq]
    exact integral_map hf_mp.measurable.aemeasurable (by rwa [hf_mp.map_eq])
  have heq : ∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n =
      -(∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n) := by
    calc
      ∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n
        = ∫ x, f x i * f x j * (sumSq (f x)) ^ p ∂stdGauss n := hcomp
      _ = ∫ x, -(x i * x j * (sumSq x) ^ p) ∂stdGauss n := by simp_rw [hneg]
      _ = -(∫ x, x i * x j * (sumSq x) ^ p ∂stdGauss n) := integral_neg _
  linarith

private lemma integral_coord_sq_mul_sumSq_pow {n : ℕ} (i : Fin n) (p : ℕ) :
    ∫ x, (x i) ^ 2 * (sumSq x) ^ p ∂stdGauss n = chi2Moment (n + 2) p := by
  have hsymm : ∀ j : Fin n,
      ∫ x, (x j) ^ 2 * (sumSq x) ^ p ∂stdGauss n = ∫ x, (x i) ^ 2 * (sumSq x) ^ p ∂stdGauss n := by
    intro j
    let e := Equiv.swap i j
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) e
    change ∫ x, (x j) ^ 2 * (sumSq x) ^ p ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) = _
    rw [← hmp.integral_comp']
    change ∫ x, _ ∂stdGauss n = _
    congr 1
    ext x
    have hsq : sumSq (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x) = sumSq x := by
      simp only [sumSq, MeasurableEquiv.coe_piCongrLeft]
      exact (Fintype.sum_equiv e (fun k => (x k) ^ 2)
        (fun k => (Equiv.piCongrLeft (fun _ : Fin n => ℝ) e x k) ^ 2)
        fun k => by rw [Equiv.piCongrLeft_apply_apply]).symm
    have hpt : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x j = x i := by
      rw [MeasurableEquiv.coe_piCongrLeft]
      have hij' : j = e i := (Equiv.swap_apply_left i j).symm
      rw [hij', Equiv.piCongrLeft_apply_apply]
    rw [hsq, hpt]
  have hsum : (n : ℝ) * (∫ x, (x i) ^ 2 * (sumSq x) ^ p ∂stdGauss n) =
      ∫ x, (sumSq x) ^ (p + 1) ∂stdGauss n := by
    have hcard : (n : ℝ) * (∫ x, (x i) ^ 2 * (sumSq x) ^ p ∂stdGauss n) =
        ∑ j : Fin n, ∫ x, (x j) ^ 2 * (sumSq x) ^ p ∂stdGauss n := by
      simp_rw [hsymm]
      simp
    rw [hcard, ← integral_finsetSum]
    · congr 1
      ext x
      rw [pow_succ', sumSq, Finset.sum_mul]
    · intro j _
      exact (((allLp_eval_stdGauss j).pow 2).mul ((allLp_sumSq n).pow p)).integrable
  rw [integral_sumSq_pow, chi2Moment_succ_shift] at hsum
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    positivity
  exact mul_left_cancel₀ hn hsum

private lemma integral_detW_mul_w00_pow_w11_pow (n : ℕ) (hn : 2 ≤ n) (p q : ℕ) :
    ∫ Y, detW Y * (w00 Y) ^ p * (w11 Y) ^ q ∂stdGaussN2 n =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * chi2Moment (n + 2) p * chi2Moment (n + 2) q := by
  have hsplit : ∫ Y, detW Y * (w00 Y) ^ p * (w11 Y) ^ q ∂stdGaussN2 n =
      (∫ Y, (w00 Y) ^ (p + 1) * (w11 Y) ^ (q + 1) ∂stdGaussN2 n) -
      (∫ Y, (w01 Y) ^ 2 * (w00 Y) ^ p * (w11 Y) ^ q ∂stdGaussN2 n) := by
    have hfun : (fun Y : (Fin n × Fin 2) → ℝ => detW Y * (w00 Y) ^ p * (w11 Y) ^ q) =
        fun Y => (w00 Y) ^ (p + 1) * (w11 Y) ^ (q + 1) - (w01 Y) ^ 2 * (w00 Y) ^ p * (w11 Y) ^ q := by
      ext Y; simp only [detW]; ring
    rw [hfun, integral_sub]
    · exact (((allLp_w00 n).pow (p + 1)).mul ((allLp_w11 n).pow (q + 1))).integrable
    · exact ((((allLp_w01 n).pow 2).mul ((allLp_w00 n).pow p)).mul ((allLp_w11 n).pow q)).integrable
  rw [hsplit, integral_w00_pow_mul_w11_pow]
  have hcross : ∫ Y, (w01 Y) ^ 2 * (w00 Y) ^ p * (w11 Y) ^ q ∂stdGaussN2 n =
      (n : ℝ) * chi2Moment (n + 2) p * chi2Moment (n + 2) q := by
    rw [← (measurePreserving_splitCols n).symm.integral_comp']
    have hrew : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
        (w01 ((splitCols n).symm z)) ^ 2 * (w00 ((splitCols n).symm z)) ^ p *
          (w11 ((splitCols n).symm z)) ^ q =
        ∑ i : Fin n, ∑ j : Fin n,
          (z.1 i * z.1 j * (sumSq z.1) ^ p) * (z.2 i * z.2 j * (sumSq z.2) ^ q) := by
      intro ⟨c1, c2⟩
      simp only [w01, w00, w11, sumSq, splitCols_symm_zero, splitCols_symm_one]
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          ∑ j : Fin n, (z.1 i * z.1 j * (sumSq z.1) ^ p) * (z.2 i * z.2 j * (sumSq z.2) ^ q))
          ((stdGauss n).prod (stdGauss n)) := by
      intro i _
      refine (AllLp.finset_sum Finset.univ fun j _ => ?_).integrable
      have h1 : AllLp ((stdGauss n).prod (stdGauss n)) (fun z => z.1 i * z.1 j * (sumSq z.1) ^ p) :=
        ((((allLp_eval_stdGauss i).mul (allLp_eval_stdGauss j)).mul
          ((allLp_sumSq n).pow p)).comp_measurePreserving measurePreserving_fst)
      have h2 : AllLp ((stdGauss n).prod (stdGauss n)) (fun z => z.2 i * z.2 j * (sumSq z.2) ^ q) :=
        ((((allLp_eval_stdGauss i).mul (allLp_eval_stdGauss j)).mul
          ((allLp_sumSq n).pow q)).comp_measurePreserving measurePreserving_snd)
      exact h1.mul h2
    rw [integral_finsetSum _ hint1]
    have hinner : ∀ i : Fin n,
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          ∑ j : Fin n, (z.1 i * z.1 j * (sumSq z.1) ^ p) * (z.2 i * z.2 j * (sumSq z.2) ^ q)
          ∂((stdGauss n).prod (stdGauss n)) =
        chi2Moment (n + 2) p * chi2Moment (n + 2) q := by
      intro i
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · rw [integral_prod_mul
            (f := fun c1 : Fin n → ℝ => c1 i * c1 i * (sumSq c1) ^ p)
            (g := fun c2 : Fin n → ℝ => c2 i * c2 i * (sumSq c2) ^ q)]
          simp_rw [← pow_two]
          rw [integral_coord_sq_mul_sumSq_pow i p, integral_coord_sq_mul_sumSq_pow i q]
        · intro j _ hji
          rw [integral_prod_mul
            (f := fun c1 : Fin n → ℝ => c1 i * c1 j * (sumSq c1) ^ p)
            (g := fun c2 : Fin n → ℝ => c2 i * c2 j * (sumSq c2) ^ q),
            integral_coord_mul_sumSq_pow_ne hji.symm p, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _
        have h1 : AllLp ((stdGauss n).prod (stdGauss n)) (fun z => z.1 i * z.1 j * (sumSq z.1) ^ p) :=
          ((((allLp_eval_stdGauss i).mul (allLp_eval_stdGauss j)).mul
            ((allLp_sumSq n).pow p)).comp_measurePreserving measurePreserving_fst)
        have h2 : AllLp ((stdGauss n).prod (stdGauss n)) (fun z => z.2 i * z.2 j * (sumSq z.2) ^ q) :=
          ((((allLp_eval_stdGauss i).mul (allLp_eval_stdGauss j)).mul
            ((allLp_sumSq n).pow q)).comp_measurePreserving measurePreserving_snd)
        exact (h1.mul h2).integrable
    simp_rw [hinner]
    simp [mul_assoc]
  rw [hcross, chi2Moment_succ_shift, chi2Moment_succ_shift]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn1]
  ring

/-! ## Part 7: Master Integral over `stdGauss3` & The Three Wishart Moment Theorems -/

private lemma integral_master_stdGauss3 (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    ∫ p : ℝ × ℝ × ℝ,
      (∑ j ∈ Finset.range (2 * k + 1),
        Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j) *
          (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
          (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j)) ∂stdGauss3 =
      ((M - 1 + 2 * k).factorial : ℝ) * gCoeff M k := by
  have hpoint : ∀ p : ℝ × ℝ × ℝ,
      (∑ j ∈ Finset.range (2 * k + 1),
        Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j) *
          (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
          (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j)) =
      ∑ j ∈ Finset.range (k + 1),
        Ring.multichoose ((M : ℝ) / 2) j *
          Ring.multichoose ((M + 2 * j : ℕ) : ℝ) (2 * (k - j)) *
          p.1 ^ (2 * (k - j)) * (p.2.1 ^ 2 + p.2.2 ^ 2) ^ j := by
    intro p
    rw [series_coeff_identity M k p.1 (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 2 * k - 2 * j = 2 * (k - j) := by omega
    have hsqrt : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ^ (2 * j) = (p.2.1 ^ 2 + p.2.2 ^ 2) ^ j := by
      rw [pow_mul, Real.sq_sqrt (by positivity)]
    rw [hsub, hsqrt]
  simp_rw [hpoint]
  have hint : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun p : ℝ × ℝ × ℝ =>
        Ring.multichoose ((M : ℝ) / 2) j *
          Ring.multichoose ((M + 2 * j : ℕ) : ℝ) (2 * (k - j)) *
          p.1 ^ (2 * (k - j)) * (p.2.1 ^ 2 + p.2.2 ^ 2) ^ j) stdGauss3 := by
    intro j _
    have ha : AllLp stdGauss3 (fun p : ℝ × ℝ × ℝ => p.1) :=
      allLp_id_gaussianReal.comp_measurePreserving measurePreserving_fst
    have hu : AllLp stdGauss3 (fun p : ℝ × ℝ × ℝ => p.2.1) :=
      (allLp_id_gaussianReal.comp_measurePreserving measurePreserving_fst).comp_measurePreserving
        measurePreserving_snd
    have hv : AllLp stdGauss3 (fun p : ℝ × ℝ × ℝ => p.2.2) :=
      (allLp_id_gaussianReal.comp_measurePreserving measurePreserving_snd).comp_measurePreserving
        measurePreserving_snd
    exact (((AllLp.const _).mul (ha.pow (2 * (k - j)))).mul (((hu.pow 2).add (hv.pow 2)).pow j)).integrable
  rw [integral_finsetSum _ hint, gCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfactor : (fun p : ℝ × ℝ × ℝ =>
      Ring.multichoose ((M : ℝ) / 2) j *
        Ring.multichoose ((M + 2 * j : ℕ) : ℝ) (2 * (k - j)) *
        p.1 ^ (2 * (k - j)) * (p.2.1 ^ 2 + p.2.2 ^ 2) ^ j) =
      fun p => (Ring.multichoose ((M : ℝ) / 2) j *
        Ring.multichoose ((M + 2 * j : ℕ) : ℝ) (2 * (k - j))) *
        (p.1 ^ (2 * (k - j)) * (p.2.1 ^ 2 + p.2.2 ^ 2) ^ j) := by
    ext p; ring
  rw [hfactor, integral_const_mul, stdGauss3,
    integral_prod_mul (f := fun a : ℝ => a ^ (2 * (k - j)))
      (g := fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ j),
    gaussianReal_moment_even_factorial]
  have huv : ∫ q : ℝ × ℝ, (q.1 ^ 2 + q.2 ^ 2) ^ j ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (2 : ℝ) ^ j * (j.factorial : ℝ) := by
    have hmp := measurePreserving_finTwoArrow (gaussianReal 0 1)
    rw [← hmp.integral_comp']
    have hsq : ∀ x : Fin 2 → ℝ,
        (MeasurableEquiv.finTwoArrow x).1 ^ 2 + (MeasurableEquiv.finTwoArrow x).2 ^ 2 = sumSq x := by
      intro x; simp [sumSq, Fin.sum_univ_two]
    simp_rw [hsq]
    change ∫ x, (sumSq x) ^ j ∂stdGauss 2 = _
    rw [integral_sumSq_pow, chi2Moment_two]
  rw [huv]
  have hchi_eq := chi2Moment_eq_multichoose M j
  have hmc_nat := multichoose_nat_eq_factorial (M + 2 * j) (2 * (k - j)) (by omega)
  have hfac := factorial_add_two_mul M j hM
  have hidx1 : M + 2 * j - 1 + 2 * (k - j) = M - 1 + 2 * k := by omega
  have hidx2 : M + 2 * j - 1 = M - 1 + 2 * j := by omega
  rw [hidx1, hidx2] at hmc_nat
  rw [hmc_nat]
  have hne_chi : chi2Moment M j ≠ 0 := (chi2Moment_pos M j hM).ne'
  have hne_2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hne_jf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hne_2kj : (2 : ℝ) ^ (k - j) ≠ 0 := by positivity
  have hne_kjf : ((k - j).factorial : ℝ) ≠ 0 := by positivity
  have hne_2kjf : ((2 * (k - j)).factorial : ℝ) ≠ 0 := by positivity
  have hne_M1f : ((M - 1).factorial : ℝ) ≠ 0 := by positivity
  have hne_prod : (∏ m ∈ Finset.range j, ((M + 2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
    have : 0 < M + 2 * m + 1 := by omega
    exact_mod_cast this.ne'
  have hmc_half : Ring.multichoose ((M : ℝ) / 2) j =
      chi2Moment M j / ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by
    field_simp [hne_2j, hne_jf]
    linarith
  rw [hmc_half, hfac]
  field_simp [hne_chi, hne_2j, hne_jf, hne_2kj, hne_kjf, hne_2kjf, hne_M1f, hne_prod]

private lemma wishart_fubini_rot {n : ℕ} (k : ℕ) (Φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hΦ_lp : AllLp (stdGaussN2 n) Φ)
    (hΦ_rot : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ Y, Φ (rotY c s Y) = Φ Y) :
    ∫ Y, Φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n =
      (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
        ∫ p : ℝ × ℝ × ℝ,
          (∑ j ∈ Finset.range (2 * k + 1),
            ((2 * k).choose j : ℝ) *
              (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
              (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j) *
              ∫ Y, Φ Y * (w00 Y) ^ j * (w11 Y) ^ (2 * k - j) ∂stdGaussN2 n) ∂stdGauss3 := by
  have hstep1 : (fun Y : (Fin n × Fin 2) → ℝ => Φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)))) =
      fun Y => (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
        ∫ p : ℝ × ℝ × ℝ,
          Φ Y * ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k) ∂stdGauss3 := by
    ext Y
    rw [trW2_pow_eq_integral_stdGauss3 k Y, ← mul_assoc, mul_comm (Φ Y), mul_assoc,
      ← integral_const_mul]
  rw [hstep1, integral_const_mul]
  congr 1
  have hint_prod : Integrable (Function.uncurry fun (Y : (Fin n × Fin 2) → ℝ) (p : ℝ × ℝ × ℝ) =>
      Φ Y * ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k))
      ((stdGaussN2 n).prod stdGauss3) := by
    have hΦ' : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => Φ z.1) :=
      hΦ_lp.comp_measurePreserving measurePreserving_fst
    have hw00 : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => w00 z.1) :=
      (allLp_w00 n).comp_measurePreserving measurePreserving_fst
    have hw11 : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => w11 z.1) :=
      (allLp_w11 n).comp_measurePreserving measurePreserving_fst
    have hw01 : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => w01 z.1) :=
      (allLp_w01 n).comp_measurePreserving measurePreserving_fst
    have ha : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => z.2.1) :=
      (allLp_id_gaussianReal.comp_measurePreserving measurePreserving_fst).comp_measurePreserving
        measurePreserving_snd
    have hu : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => z.2.2.1) :=
      ((allLp_id_gaussianReal.comp_measurePreserving measurePreserving_fst).comp_measurePreserving
        measurePreserving_snd).comp_measurePreserving measurePreserving_snd
    have hv : AllLp ((stdGaussN2 n).prod stdGauss3) (fun z => z.2.2.2) :=
      ((allLp_id_gaussianReal.comp_measurePreserving measurePreserving_snd).comp_measurePreserving
        measurePreserving_snd).comp_measurePreserving measurePreserving_snd
    have hlin : AllLp ((stdGaussN2 n).prod stdGauss3)
        (fun z => (z.2.1 + z.2.2.1) * w00 z.1 + 2 * z.2.2.2 * w01 z.1 + (z.2.1 - z.2.2.1) * w11 z.1) :=
      (((ha.add hu).mul hw00).add ((hv.const_mul 2).mul hw01)).add ((ha.sub hu).mul hw11)
    exact (hΦ'.mul (hlin.pow (2 * k))).integrable
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  obtain ⟨c, s, hcs, hu, hv⟩ := exists_rot_diag p.2.1 p.2.2
  have hrot_int :
      ∫ Y, Φ Y * ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k) ∂stdGaussN2 n =
      ∫ Y, Φ (rotY c s Y) *
        ((p.1 + p.2.1) * w00 (rotY c s Y) + 2 * p.2.2 * w01 (rotY c s Y) +
          (p.1 - p.2.1) * w11 (rotY c s Y)) ^ (2 * k) ∂stdGaussN2 n := by
    have hmp := measurePreserving_rotY n c s hcs
    have haesm : AEStronglyMeasurable
        (fun Y : (Fin n × Fin 2) → ℝ =>
          Φ Y * ((p.1 + p.2.1) * w00 Y + 2 * p.2.2 * w01 Y + (p.1 - p.2.1) * w11 Y) ^ (2 * k))
        (stdGaussN2 n) :=
      (hΦ_lp.mul (((((allLp_w00 n).const_mul (p.1 + p.2.1)).add
        ((allLp_w01 n).const_mul (2 * p.2.2))).add
        ((allLp_w11 n).const_mul (p.1 - p.2.1))).pow (2 * k))).integrable.aestronglyMeasurable
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hrot_int]
  simp_rw [hΦ_rot c s hcs, trSW_rotY p.1 p.2.1 p.2.2 c s hcs hu hv]
  set r := Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)
  have hexp : ∀ Y, Φ Y * ((p.1 + r) * w00 Y + (p.1 - r) * w11 Y) ^ (2 * k) =
      ∑ j ∈ Finset.range (2 * k + 1),
        (((2 * k).choose j : ℝ) * (p.1 + r) ^ j * (p.1 - r) ^ (2 * k - j)) *
          (Φ Y * (w00 Y) ^ j * (w11 Y) ^ (2 * k - j)) := by
    intro Y
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  · intro j _
    exact (((AllLp.const _).mul ((hΦ_lp.mul ((allLp_w00 n).pow j)).mul
      ((allLp_w11 n).pow (2 * k - j))))).integrable

private lemma coeff_chi2_to_multichoose (M k j : ℕ) (hjk : j ≤ 2 * k) :
    (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
      (((2 * k).choose j : ℝ) * chi2Moment M j * chi2Moment M (2 * k - j)) =
      Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j) := by
  rw [chi2Moment_eq_multichoose M j, chi2Moment_eq_multichoose M (2 * k - j)]
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * k - j) = (4 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hjk, pow_mul]
    norm_num
  have hch : ((2 * k).choose j : ℝ) * (j.factorial : ℝ) * ((2 * k - j).factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hne1 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  calc
    (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
        (((2 * k).choose j : ℝ) *
          ((2 : ℝ) ^ j * (j.factorial : ℝ) * Ring.multichoose ((M : ℝ) / 2) j) *
          ((2 : ℝ) ^ (2 * k - j) * ((2 * k - j).factorial : ℝ) *
            Ring.multichoose ((M : ℝ) / 2) (2 * k - j)))
      = (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
          (((2 : ℝ) ^ j * (2 : ℝ) ^ (2 * k - j)) *
            (((2 * k).choose j : ℝ) * (j.factorial : ℝ) * ((2 * k - j).factorial : ℝ))) *
          (Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j)) := by
        ring
    _ = (1 / ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
          ((4 : ℝ) ^ k * ((2 * k).factorial : ℝ)) *
          (Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j)) := by
        rw [hpow, hch]
    _ = Ring.multichoose ((M : ℝ) / 2) j * Ring.multichoose ((M : ℝ) / 2) (2 * k - j) := by
        field_simp [hne1, hne2]

theorem wishart_I0_moment (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∫ Y, (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ∂stdGaussN2 n =
      ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k := by
  have h := wishart_fubini_rot (n := n) k (fun _ => 1) (AllLp.const 1) (fun _ _ _ _ => rfl)
  simp only [one_mul] at h
  rw [h, ← integral_const_mul, ← integral_master_stdGauss3 n hn k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_w00_pow_mul_w11_pow]
  have hcm := coeff_chi2_to_multichoose n k j hjk
  linear_combination
    (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
    (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j) * hcm

theorem wishart_I1_moment (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∫ Y, trW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n =
      2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * gCoeff n k := by
  have h := wishart_fubini_rot (n := n) k trW (allLp_trW n) (fun c s hcs Y => trW_rotY c s hcs Y)
  rw [h, mul_assoc (2 * ((n + 2 * k : ℕ) : ℝ)), ← integral_master_stdGauss3 n hn k,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have htr : ∫ Y, trW Y * (w00 Y) ^ j * (w11 Y) ^ (2 * k - j) ∂stdGaussN2 n =
      2 * ((n + 2 * k : ℕ) : ℝ) * (chi2Moment n j * chi2Moment n (2 * k - j)) := by
    have hfun : (fun Y : (Fin n × Fin 2) → ℝ => trW Y * (w00 Y) ^ j * (w11 Y) ^ (2 * k - j)) =
        fun Y => (w00 Y) ^ (j + 1) * (w11 Y) ^ (2 * k - j) +
          (w00 Y) ^ j * (w11 Y) ^ ((2 * k - j) + 1) := by
      ext Y; simp only [trW]; ring
    rw [hfun, integral_add
      (((allLp_w00 n).pow (j + 1)).mul ((allLp_w11 n).pow (2 * k - j))).integrable
      (((allLp_w00 n).pow j).mul ((allLp_w11 n).pow ((2 * k - j) + 1))).integrable,
      integral_w00_pow_mul_w11_pow, integral_w00_pow_mul_w11_pow,
      chi2Moment_succ_right, chi2Moment_succ_right]
    have hsum : ((n + 2 * j : ℕ) : ℝ) + ((n + 2 * (2 * k - j) : ℕ) : ℝ) =
        2 * ((n + 2 * k : ℕ) : ℝ) := by
      exact_mod_cast (show (n + 2 * j) + (n + 2 * (2 * k - j)) = 2 * (n + 2 * k) by omega)
    linear_combination (chi2Moment n j * chi2Moment n (2 * k - j)) * hsum
  rw [htr]
  have hcm := coeff_chi2_to_multichoose n k j hjk
  linear_combination
    2 * ((n + 2 * k : ℕ) : ℝ) *
    (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
    (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j) * hcm

theorem wishart_I2_moment (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∫ Y, detW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) * gCoeff (n + 2) k := by
  have h := wishart_fubini_rot (n := n) k detW (allLp_detW n) (fun c s hcs Y => detW_rotY c s hcs Y)
  have hidx : n + 2 - 1 + 2 * k = n + 1 + 2 * k := by omega
  rw [h, mul_assoc ((n : ℝ) * ((n - 1 : ℕ) : ℝ)), ← hidx,
    ← integral_master_stdGauss3 (n + 2) (by omega) k,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_detW_mul_w00_pow_w11_pow n hn j (2 * k - j)]
  have hcm := coeff_chi2_to_multichoose (n + 2) k j hjk
  linear_combination
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
    (p.1 + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ j *
    (p.1 - Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ (2 * k - j) * hcm

end MO403309.Wishart

namespace MO403309.Duality

open MeasureTheory ProbabilityTheory Matrix BigOperators Filter Topology
open scoped NNReal

/-! ### Shared Interface Contract -/

noncomputable def stdGaussN2 (n : ℕ) : Measure ((Fin n × Fin 2) → ℝ) :=
  Measure.pi fun _ : Fin n × Fin 2 => gaussianReal 0 1

def w00 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, (Y (i, 0)) ^ 2
def w11 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, (Y (i, 1)) ^ 2
def w01 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := ∑ i : Fin n, Y (i, 0) * Y (i, 1)
def trW {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := w00 Y + w11 Y
def detW {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := w00 Y * w11 Y - (w01 Y) ^ 2
def trW2 {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : ℝ := (w00 Y) ^ 2 + 2 * (w01 Y) ^ 2 + (w11 Y) ^ 2

noncomputable def Dcoeff (n m : ℕ) : ℝ :=
  if 2 * m ≤ n then
    (n.factorial : ℝ) / (((n - 2 * m).factorial : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ))
  else 0

noncomputable def wishartSum (n r : ℕ) (I0m I1m I2m : ℕ → ℝ) : ℝ :=
  (-1 : ℝ) ^ r * (
    (n : ℝ) * ∑ k ∈ Finset.range (r + 1),
      Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k * I0m k) +
    (if 2 ≤ n ∧ 1 ≤ r then
      ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
        Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k * I1m k)
    else 0) +
    (if 3 ≤ n ∧ 2 ≤ r then
      ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
        Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k * I2m k)
    else 0))

/-! ### Matrix Helpers -/

def symMat {n : ℕ} (x : (Fin n × Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x (min i j, max i j)

def matY {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i a => Y (i, a)

lemma isSymm_symMat {n : ℕ} (x : (Fin n × Fin n) → ℝ) : (symMat x).IsSymm := by
  ext i j
  simp [symMat, min_comm, max_comm]

lemma isHermitian_symMat {n : ℕ} (x : (Fin n × Fin n) → ℝ) : (symMat x).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, symMat, min_comm, max_comm]

lemma isSymm_matY_mul_transpose {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    (matY Y * (matY Y)ᵀ).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

lemma isHermitian_matY_mul_transpose {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    (matY Y * (matY Y)ᵀ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

lemma transpose_mul_matY_apply {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    ((matY Y)ᵀ * matY Y) 0 0 = w00 Y ∧
    ((matY Y)ᵀ * matY Y) 1 1 = w11 Y ∧
    ((matY Y)ᵀ * matY Y) 0 1 = w01 Y ∧
    ((matY Y)ᵀ * matY Y) 1 0 = w01 Y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matY, w00, w11, w01, Matrix.mul_apply, sq, mul_comm]

lemma trace_matY_mul_transpose {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    (matY Y * (matY Y)ᵀ).trace = trW Y := by
  rw [Matrix.trace_mul_comm, Matrix.trace, Fin.sum_univ_two]
  have h := transpose_mul_matY_apply Y
  simp [Matrix.diag, trW, h.1, h.2.1]

lemma trace_sq_matY_mul_transpose {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    ((matY Y * (matY Y)ᵀ) * (matY Y * (matY Y)ᵀ)).trace = trW2 Y := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := (matY Y)ᵀ * matY Y
  have hcyc : ((matY Y * (matY Y)ᵀ) * (matY Y * (matY Y)ᵀ)).trace = (W * W).trace := by
    calc ((matY Y * (matY Y)ᵀ) * (matY Y * (matY Y)ᵀ)).trace
        = ((matY Y * (matY Y)ᵀ * matY Y) * (matY Y)ᵀ).trace := by rw [← Matrix.mul_assoc]
      _ = ((matY Y)ᵀ * (matY Y * (matY Y)ᵀ * matY Y)).trace := Matrix.trace_mul_comm _ _
      _ = (W * W).trace := by simp only [W, Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have h := transpose_mul_matY_apply Y
  have h00 : W 0 0 = w00 Y := h.1
  have h11 : W 1 1 = w11 Y := h.2.1
  have h01 : W 0 1 = w01 Y := h.2.2.1
  have h10 : W 1 0 = w01 Y := h.2.2.2
  rw [h00, h11, h01, h10]
  unfold trW2
  ring

lemma trW2_nonneg {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) : 0 ≤ trW2 Y := by
  unfold trW2
  positivity

/-! ### Section 1: Polynomial Integrability and Orthogonal Invariance -/

lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) (gaussianReal 0 v)) := by
    simp
  simpa using integrable_pow_of_mem_interior_integrableExpSet h0 k

lemma integrable_abs_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 v) := by
  simpa [Real.norm_eq_abs, abs_pow] using (integrable_pow_gaussianReal v k).norm

lemma integrable_prod_pow_pi {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (e : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, (x i) ^ (e i))
      (Measure.pi fun i => gaussianReal 0 (v i)) :=
  Integrable.fintype_prod fun i => integrable_pow_gaussianReal (v i) (e i)

lemma integrable_prod_abs_pow_pi {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (e : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, |x i| ^ (e i))
      (Measure.pi fun i => gaussianReal 0 (v i)) :=
  Integrable.fintype_prod fun i => integrable_abs_pow_gaussianReal (v i) (e i)

lemma integrable_sum_sq_pow_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) (k : ℕ) :
    Integrable (fun x : ι → ℝ => (∑ i : ι, (x i) ^ 2) ^ k)
      (Measure.pi fun i => gaussianReal 0 (v i)) := by
  have h_eq : ∀ x : ι → ℝ, (∑ i : ι, (x i) ^ 2) ^ k =
      ∑ f : Fin k → ι, ∏ i : ι, (x i) ^ (2 * (Finset.univ.filter fun j : Fin k => f j = i).card) := by
    intro x
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    calc ∏ j ∈ Finset.univ.filter (fun j => f j = i), x (f j) ^ 2
        = ∏ _j ∈ Finset.univ.filter (fun j => f j = i), x i ^ 2 := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
      _ = (x i ^ 2) ^ (Finset.univ.filter (fun j => f j = i)).card := Finset.prod_const _
      _ = x i ^ (2 * (Finset.univ.filter (fun j => f j = i)).card) := by rw [← pow_mul]
  simp_rw [h_eq]
  exact integrable_finsetSum _ fun f _ => integrable_prod_pow_pi v _

lemma integrable_one_add_sum_sq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) (m : ℕ) :
    Integrable (fun x : ι → ℝ => (1 + ∑ i : ι, (x i) ^ 2) ^ m)
      (Measure.pi fun i => gaussianReal 0 (v i)) := by
  have h_eq : ∀ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (∑ i : ι, (x i) ^ 2) ^ k := by
    intro x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h_eq]
  exact integrable_finsetSum _ fun k _ => (integrable_sum_sq_pow_pi v k).const_mul _

instance instIsProbabilityMeasureStdGaussN2 (n : ℕ) : IsProbabilityMeasure (stdGaussN2 n) := by
  unfold stdGaussN2
  infer_instance

instance instIsProbabilityMeasureEntryLaw (n : ℕ) :
    IsProbabilityMeasure (OMA.S_mo_403309.entryLaw n) := by
  unfold OMA.S_mo_403309.entryLaw
  infer_instance

lemma strongDual_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = ∑ i : ι, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma charFunDual_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (Measure.pi fun i : ι => gaussianReal 0 (v i)) L =
      Complex.exp (-((∑ i : ι, (v i : ℝ) * (L (Pi.single i 1)) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_apply]
  have h_exp : ∀ x : ι → ℝ,
      Complex.exp ((L x : ℂ) * Complex.I) =
        ∏ i : ι, Complex.exp (((L (Pi.single i 1) : ℂ) * (x i : ℂ)) * Complex.I) := by
    intro x
    rw [strongDual_pi_apply L x, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul]
  simp_rw [h_exp]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) =>
    Complex.exp (((L (Pi.single i 1) : ℂ) * (y : ℂ)) * Complex.I))]
  have h_fac : ∀ i : ι,
      (∫ y : ℝ, Complex.exp (((L (Pi.single i 1) : ℂ) * (y : ℂ)) * Complex.I) ∂gaussianReal 0 (v i)) =
        Complex.exp (-((v i : ℂ) * (L (Pi.single i 1) : ℂ) ^ 2 / 2)) := by
    intro i
    have hc := charFun_gaussianReal (μ := 0) (v := v i) (L (Pi.single i 1))
    rw [charFun_apply_real] at hc
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] using hc
  simp_rw [h_fac, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, neg_div]

noncomputable def orthActY {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((Fin n × Fin 2) → ℝ) →L[ℝ] ((Fin n × Fin 2) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y p => ∑ j : Fin n, Q p.1 j * Y (j, p.2)
      map_add' := fun Y₁ Y₂ => by
        ext ⟨i, a⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        ext ⟨i, a⟩
        simp [Finset.mul_sum, mul_left_comm] }

lemma stdGaussN2_orth_invariant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    (stdGaussN2 n).map (orthActY Q) = stdGaussN2 n := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have : IsProbabilityMeasure ((stdGaussN2 n).map (orthActY Q)) :=
    Measure.isProbabilityMeasure_map (orthActY Q).continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map]
  unfold stdGaussN2
  rw [charFunDual_pi_gaussianReal, charFunDual_pi_gaussianReal]
  congr 1
  congr 1
  congr 1
  congr 1
  have hcomp : ∀ (j : Fin n) (a : Fin 2),
      (L.comp (orthActY Q)) (Pi.single (j, a) 1) =
        ∑ i : Fin n, Q i j * L (Pi.single (i, a) 1) := by
    intro j a
    rw [ContinuousLinearMap.comp_apply, strongDual_pi_apply L]
    rw [Fintype.sum_prod_type]
    have hact : ∀ (i : Fin n) (b : Fin 2),
        orthActY Q (Pi.single (M := fun _ => ℝ) (j, a) 1) (i, b) = if b = a then Q i j else 0 := by
      intro i b
      change ∑ k : Fin n, Q i k * Pi.single (M := fun _ => ℝ) (j, a) 1 (k, b) = _
      by_cases hba : b = a
      · subst hba
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · rw [if_neg hba]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (k, b) ≠ (j, a) := fun h => hba (Prod.mk.inj h).2
        simp [hne]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [hact, mul_comm]
    · intro b _ hba
      simp [hact, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp only [NNReal.coe_one, one_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 2,
      ∑ j : Fin n, (∑ i : Fin n, Q i j * L (Pi.single (i, a) 1)) ^ 2 =
        ∑ i : Fin n, (L (Pi.single (i, a) 1)) ^ 2 := by
    intro a
    calc ∑ j : Fin n, (∑ i : Fin n, Q i j * L (Pi.single (i, a) 1)) ^ 2
        = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (Q i₁ j * L (Pi.single (i₁, a) 1)) * (Q i₂ j * L (Pi.single (i₂, a) 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.mul_sum _ _ _
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (L (Pi.single (i₁, a) 1) * L (Pi.single (i₂, a) 1)) *
              (∑ j : Fin n, Q i₁ j * Q i₂ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (L (Pi.single (i₁, a) 1) * L (Pi.single (i₂, a) 1)) * (if i₁ = i₂ then 1 else 0) := by
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
          congr 1
          have h12 := congr_fun (congr_fun hQQ i₁) i₂
          simpa [Matrix.mul_apply, Matrix.one_apply] using h12
      _ = ∑ i₁ : Fin n, (L (Pi.single (i₁, a) 1)) ^ 2 := by
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          simp [sq]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hcomp]
  exact hinner a

noncomputable def symMatCLM (n : ℕ) : ((Fin n × Fin n) → ℝ) →L[ℝ] ((Fin n × Fin n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x p => symMat x p.1 p.2
      map_add' := fun x y => by ext ⟨i, j⟩; simp [symMat]
      map_smul' := fun c x => by ext ⟨i, j⟩; simp [symMat] }

noncomputable def conjMatCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((Fin n × Fin n) → ℝ) →L[ℝ] ((Fin n × Fin n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M p => (Qᵀ * Matrix.of (fun i j => M (i, j)) * Q) p.1 p.2
      map_add' := fun M₁ M₂ => by
        ext ⟨i, j⟩
        change (Qᵀ * Matrix.of (fun a b => M₁ (a, b) + M₂ (a, b)) * Q) i j =
          (Qᵀ * Matrix.of (fun a b => M₁ (a, b)) * Q) i j +
            (Qᵀ * Matrix.of (fun a b => M₂ (a, b)) * Q) i j
        have h : (Matrix.of fun a b => M₁ (a, b) + M₂ (a, b)) =
            Matrix.of (fun a b => M₁ (a, b)) + Matrix.of (fun a b => M₂ (a, b)) := by
          ext a b; rfl
        rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c M => by
        ext ⟨i, j⟩
        change (Qᵀ * Matrix.of (fun a b => c * M (a, b)) * Q) i j =
          c * (Qᵀ * Matrix.of (fun a b => M (a, b)) * Q) i j
        have h : (Matrix.of fun a b => c * M (a, b)) =
            c • Matrix.of (fun a b => M (a, b)) := by
          ext a b; rfl
        rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

lemma charFunDual_goe_symMat {n : ℕ} (L : StrongDual ℝ ((Fin n × Fin n) → ℝ)) :
    charFunDual ((OMA.S_mo_403309.entryLaw n).map (symMatCLM n)) L =
      let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single (i, j) 1)
      Complex.exp (-((((T + Tᵀ) * (T + Tᵀ)).trace : ℝ) : ℂ) / 4) := by
  dsimp only
  set T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single (i, j) 1)
  rw [charFunDual_map]
  unfold OMA.S_mo_403309.entryLaw
  rw [charFunDual_pi_gaussianReal]
  have hcomp : ∀ a b : Fin n,
      (L.comp (symMatCLM n)) (Pi.single (a, b) 1) =
        if a = b then T a a else if a < b then T a b + T b a else 0 := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, strongDual_pi_apply L, Fintype.sum_prod_type]
    have hval : ∀ i j : Fin n,
        symMatCLM n (Pi.single (M := fun _ => ℝ) (a, b) 1) (i, j) =
          if min i j = a ∧ max i j = b then 1 else 0 := by
      intro i j
      change Pi.single (M := fun _ => ℝ) (a, b) 1 (min i j, max i j) = _
      simp [Pi.single_apply, Prod.mk.injEq]
    simp_rw [hval]
    by_cases hab : a = b
    · rw [hab, if_pos rfl]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · simp [T]
        · intro j _ hjb
          have hne : ¬(min b j = b ∧ max b j = b) := by
            intro ⟨h1, h2⟩
            exact hjb (le_antisymm (le_trans (le_max_right b j) h2.le) (le_trans h1.ge (min_le_right b j)))
          rw [if_neg hne, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : ¬(min i j = b ∧ max i j = b) := by
          intro ⟨h1, h2⟩
          exact hib (le_antisymm (le_trans (le_max_left i j) h2.le) (le_trans h1.ge (min_le_left i j)))
        rw [if_neg hne, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [if_neg hab]
      by_cases hlt : a < b
      · rw [if_pos hlt]
        have hsum : ∀ i : Fin n,
            ∑ j : Fin n, L (Pi.single (i, j) 1) * (if min i j = a ∧ max i j = b then (1 : ℝ) else 0) =
              (if i = a then T a b else 0) + (if i = b then T b a else 0) := by
          intro i
          by_cases hia : i = a
          · rw [hia, if_pos rfl, if_neg hab, add_zero, Finset.sum_eq_single b]
            · have hmm : min a b = a ∧ max a b = b := ⟨min_eq_left hlt.le, max_eq_right hlt.le⟩
              rw [if_pos hmm, mul_one]; rfl
            · intro j _ hjb
              have hne : ¬(min a j = a ∧ max a j = b) := by
                intro ⟨_, h2⟩
                rcases le_total a j with h | h
                · rw [max_eq_right h] at h2; exact hjb h2
                · rw [max_eq_left h] at h2; exact hab h2
              rw [if_neg hne, mul_zero]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · rw [if_neg hia, zero_add]
            by_cases hib : i = b
            · rw [hib, if_pos rfl, Finset.sum_eq_single a]
              · have hmm : min b a = a ∧ max b a = b := ⟨min_eq_right hlt.le, max_eq_left hlt.le⟩
                rw [if_pos hmm, mul_one]; rfl
              · intro j _ hja
                have hne : ¬(min b j = a ∧ max b j = b) := by
                  intro ⟨h1, _⟩
                  rcases le_total b j with h | h
                  · rw [min_eq_left h] at h1; exact hab h1.symm
                  · rw [min_eq_right h] at h1; exact hja h1
                rw [if_neg hne, mul_zero]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            · rw [if_neg hib]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : ¬(min i j = a ∧ max i j = b) := by
                intro ⟨h1, h2⟩
                rcases le_total i j with h | h
                · rw [min_eq_left h] at h1; exact hia h1
                · rw [max_eq_left h] at h2; exact hib h2
              rw [if_neg hne, mul_zero]
        simp_rw [hsum]
        rw [Finset.sum_add_distrib]
        simp
      · rw [if_neg hlt]
        have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hne : ¬(min i j = a ∧ max i j = b) := by
          intro ⟨h1, h2⟩
          have hle : min i j ≤ max i j := min_le_max
          rw [h1, h2] at hle
          exact not_le_of_gt hba hle
        rw [if_neg hne, mul_zero]
  congr 1
  have hreal : (∑ p : Fin n × Fin n,
      ((if p.1 = p.2 then (2 : ℝ≥0) else 1 : ℝ≥0) : ℝ) *
        ((L.comp (symMatCLM n)) (Pi.single p 1)) ^ 2) =
      ((T + Tᵀ) * (T + Tᵀ)).trace / 2 := by
    rw [Fintype.sum_prod_type]
    have htr : ((T + Tᵀ) * (T + Tᵀ)).trace =
        ∑ a : Fin n, ∑ b : Fin n, (T a b + T b a) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [htr]
    have hsplit : ∑ a : Fin n, ∑ b : Fin n, (T a b + T b a) ^ 2 =
        ∑ a : Fin n, (2 * T a a) ^ 2 +
        ∑ a : Fin n, ∑ b : Fin n, (if a < b then (T a b + T b a) ^ 2 else 0) +
        ∑ a : Fin n, ∑ b : Fin n, (if b < a then (T a b + T b a) ^ 2 else 0) := by
      have hterm : ∀ a b : Fin n, (T a b + T b a) ^ 2 =
          (if a = b then (2 * T a a) ^ 2 else 0) +
          (if a < b then (T a b + T b a) ^ 2 else 0) +
          (if b < a then (T a b + T b a) ^ 2 else 0) := by
        intro a b
        rcases lt_trichotomy a b with h | rfl | h
        · simp [ne_of_lt h, h, not_lt_of_gt h]
        · simp; ring
        · simp [ne_of_gt h, not_lt_of_gt h, h]
      calc ∑ a : Fin n, ∑ b : Fin n, (T a b + T b a) ^ 2
          = ∑ a : Fin n, ∑ b : Fin n,
              ((if a = b then (2 * T a a) ^ 2 else 0) +
               (if a < b then (T a b + T b a) ^ 2 else 0) +
               (if b < a then (T a b + T b a) ^ 2 else 0)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
        _ = (∑ a : Fin n, ∑ b : Fin n, (if a = b then (2 * T a a) ^ 2 else 0)) +
            (∑ a : Fin n, ∑ b : Fin n, (if a < b then (T a b + T b a) ^ 2 else 0)) +
            (∑ a : Fin n, ∑ b : Fin n, (if b < a then (T a b + T b a) ^ 2 else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ = _ := by
            congr 2
            refine Finset.sum_congr rfl fun a _ => by simp
    have hswap : ∑ a : Fin n, ∑ b : Fin n, (if b < a then (T a b + T b a) ^ 2 else 0) =
        ∑ a : Fin n, ∑ b : Fin n, (if a < b then (T a b + T b a) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have htr2 : (∑ a : Fin n, ∑ b : Fin n, (T a b + T b a) ^ 2) / 2 =
        ∑ a : Fin n, 2 * (T a a) ^ 2 +
        ∑ a : Fin n, ∑ b : Fin n, (if a < b then (T a b + T b a) ^ 2 else 0) := by
      rw [hsplit, hswap]
      have h1 : ∑ a : Fin n, (2 * T a a) ^ 2 = 4 * ∑ a : Fin n, (T a a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have h2 : ∑ a : Fin n, 2 * (T a a) ^ 2 = 2 * ∑ a : Fin n, (T a a) ^ 2 := by
        rw [Finset.mul_sum]
      rw [h1, h2]
      ring
    rw [htr2]
    have hlhs : ∀ a b : Fin n,
        ((if a = b then (2 : ℝ≥0) else 1 : ℝ≥0) : ℝ) *
          ((L.comp (symMatCLM n)) (Pi.single (a, b) 1)) ^ 2 =
        (if a = b then 2 * (T a a) ^ 2 else 0) +
        (if a < b then (T a b + T b a) ^ 2 else 0) := by
      intro a b
      rw [hcomp a b]
      rcases lt_trichotomy a b with h | rfl | h
      · simp [ne_of_lt h, h]
      · simp
      · simp [ne_of_gt h, not_lt_of_gt h]
    simp_rw [hlhs, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [hreal]
  push_cast
  ring

lemma goe_orth_invariant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    (OMA.S_mo_403309.entryLaw n).map ((conjMatCLM Q).comp (symMatCLM n)) =
      (OMA.S_mo_403309.entryLaw n).map (symMatCLM n) := by
  have : IsProbabilityMeasure ((OMA.S_mo_403309.entryLaw n).map ((conjMatCLM Q).comp (symMatCLM n))) :=
    Measure.isProbabilityMeasure_map ((conjMatCLM Q).comp (symMatCLM n)).continuous.measurable.aemeasurable
  have : IsProbabilityMeasure ((OMA.S_mo_403309.entryLaw n).map (symMatCLM n)) :=
    Measure.isProbabilityMeasure_map (symMatCLM n).continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  have hmap : (OMA.S_mo_403309.entryLaw n).map ((conjMatCLM Q).comp (symMatCLM n)) =
      ((OMA.S_mo_403309.entryLaw n).map (symMatCLM n)).map (conjMatCLM Q) := by
    rw [Measure.map_map (conjMatCLM Q).continuous.measurable (symMatCLM n).continuous.measurable]
    rfl
  rw [hmap, charFunDual_map, charFunDual_goe_symMat, charFunDual_goe_symMat]
  dsimp only
  congr 4
  set T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single (i, j) 1)
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (L.comp (conjMatCLM Q)) (Pi.single (i, j) 1)
  have hS : S = Q * T * Qᵀ := by
    ext a b
    change (L.comp (conjMatCLM Q)) (Pi.single (a, b) 1) = (Q * T * Qᵀ) a b
    rw [ContinuousLinearMap.comp_apply, strongDual_pi_apply L, Fintype.sum_prod_type]
    have hact : ∀ i j : Fin n,
        conjMatCLM Q (Pi.single (M := fun _ => ℝ) (a, b) 1) (i, j) = Q a i * Q b j := by
      intro i j
      change (Qᵀ * Matrix.of (fun r c => Pi.single (M := fun _ => ℝ) (a, b) 1 (r, c)) * Q) i j = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra
          have hne : (r, b) ≠ (a, b) := fun h => hra (Prod.mk.inj h).1
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb
        have hzero : ∑ r : Fin n, Q r i * Pi.single (M := fun _ => ℝ) (a, b) 1 (r, c) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : (r, c) ≠ (a, b) := fun h => hcb (Prod.mk.inj h).2
          simp [hne]
        rw [hzero, zero_mul]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hact]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply]
    trans ∑ i : Fin n, ∑ j : Fin n, Q a i * L (Pi.single (i, j) 1) * Q b j
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
  have hSsym : S + Sᵀ = Q * (T + Tᵀ) * Qᵀ := by
    rw [hS]
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hSsym]
  calc ((Q * (T + Tᵀ) * Qᵀ) * (Q * (T + Tᵀ) * Qᵀ)).trace
      = (Q * (T + Tᵀ) * (Qᵀ * Q) * (T + Tᵀ) * Qᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * ((T + Tᵀ) * (T + Tᵀ)) * Qᵀ).trace := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Qᵀ * (Q * ((T + Tᵀ) * (T + Tᵀ)))).trace := Matrix.trace_mul_comm _ _
    _ = ((Qᵀ * Q) * ((T + Tᵀ) * (T + Tᵀ))).trace := by rw [Matrix.mul_assoc]
    _ = ((T + Tᵀ) * (T + Tᵀ)).trace := by rw [hQ, Matrix.one_mul]

lemma integral_goe_conj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (f : Matrix (Fin n) (Fin n) ℝ → ℂ)
    (hf : Continuous fun M : (Fin n × Fin n) → ℝ => f (Matrix.of fun i j => M (i, j))) :
    ∫ x, f (Qᵀ * symMat x * Q) ∂OMA.S_mo_403309.entryLaw n =
      ∫ x, f (symMat x) ∂OMA.S_mo_403309.entryLaw n := by
  let g : ((Fin n × Fin n) → ℝ) → ℂ := fun M => f (Matrix.of fun i j => M (i, j))
  have h1 : ∀ x, f (Qᵀ * symMat x * Q) = g (((conjMatCLM Q).comp (symMatCLM n)) x) := by
    intro x; rfl
  have h2 : ∀ x, f (symMat x) = g (symMatCLM n x) := by
    intro x; rfl
  simp_rw [h1, h2]
  rw [← integral_map ((conjMatCLM Q).comp (symMatCLM n)).continuous.measurable.aemeasurable
        hf.aestronglyMeasurable,
      ← integral_map (symMatCLM n).continuous.measurable.aemeasurable
        hf.aestronglyMeasurable,
      goe_orth_invariant Q hQ]

/-! ### Section 2: Step 1 — Auxiliary 2D Complex Gaussian Representation -/

lemma one_sub_I_mul_ne_zero (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

lemma one_le_norm_one_sub_I_mul (t : ℝ) : (1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := by
  have hre : ((1 : ℂ) - Complex.I * (t : ℂ)).re = 1 := by simp
  calc (1 : ℝ) = |((1 : ℂ) - Complex.I * (t : ℂ)).re| := by rw [hre, abs_one]
    _ ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := Complex.abs_re_le_norm _

lemma integral_cexp_sq_stdGauss_sq (t : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) / 2 * (x : ℂ) ^ 2) ∂gaussianReal 0 1) ^ 2 =
      ((1 : ℂ) - Complex.I * (t : ℂ))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  set b : ℂ := ((1 : ℂ) - Complex.I * (t : ℂ)) / 2
  have hb : 0 < b.re := by simp [b]
  have h_integrand : ∀ x : ℝ,
      gaussianPDFReal 0 1 x • Complex.exp (Complex.I * (t : ℂ) / 2 * (x : ℂ) ^ 2) =
        (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2) := by
    intro x
    rw [Complex.real_smul, gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    simp only [b]
    ring
  simp_rw [h_integrand]
  rw [integral_const_mul, mul_pow, integral_gaussian_sq_complex hb]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : ((((√(2 * Real.pi))⁻¹ : ℝ) : ℂ)) ^ 2 = ((2 * (Real.pi : ℂ))⁻¹) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hpi.le]
    push_cast
    rfl
  rw [hsq]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1t : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := one_sub_I_mul_ne_zero t
  simp only [b]
  field_simp

lemma spectral_theorem_real {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    let Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ X = Q * Matrix.diagonal hX.eigenvalues * Qᵀ := by
  dsimp only
  set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star Q = Qᵀ := by
    ext i j
    simp [Matrix.star_apply]
  have hQ1 : Qᵀ * Q = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hQ2 : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ1
  have hspec : X = Q * Matrix.diagonal hX.eigenvalues * Qᵀ := by
    have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Q, hstar] using h
  exact ⟨hQ1, hQ2, hspec⟩

lemma det_one_sub_smul_ofReal_eq_prod {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (z : ℝ) :
    (1 - (Complex.I * (z : ℂ)) • X.map Complex.ofReal).det =
      ∏ i : Fin n, ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) := by
  obtain ⟨hQ1, hQ2, hspec⟩ := spectral_theorem_real hX
  set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hQC2 : QC * QCᵀ = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hQ2
    rw [hmap_mul, Matrix.transpose_map, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one] at h
    exact h
  have hXC : X.map Complex.ofReal =
      QC * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * QCᵀ := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hspec
    rw [hmap_mul, hmap_mul, Matrix.transpose_map, Matrix.diagonal_map Complex.ofReal_zero] at h
    exact h
  have hmat : (1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • X.map Complex.ofReal =
      QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ := by
    rw [hXC]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = QC * (1 : Matrix (Fin n) (Fin n) ℂ) * QCᵀ := by
      rw [Matrix.mul_one, hQC2]
    calc (1 : Matrix (Fin n) (Fin n) ℂ) -
            (Complex.I * (z : ℂ)) • (QC * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * QCᵀ)
        = QC * (1 : Matrix (Fin n) (Fin n) ℂ) * QCᵀ -
            QC * ((Complex.I * (z : ℂ)) • Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) * QCᵀ := by
          conv_lhs => rw [h1]
          rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = QC * ((1 : Matrix (Fin n) (Fin n) ℂ) -
            (Complex.I * (z : ℂ)) • Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) * QCᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQC2, Matrix.det_one,
    one_mul, Matrix.det_diagonal]

lemma det_one_sub_smul_ofReal_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (z : ℝ) :
    (1 - (Complex.I * (z : ℂ)) • X.map Complex.ofReal).det ≠ 0 := by
  rw [det_one_sub_smul_ofReal_eq_prod hX z, Finset.prod_ne_zero_iff]
  intro i _
  have h := one_sub_I_mul_ne_zero (z * hX.eigenvalues i)
  simpa [Complex.ofReal_mul, mul_assoc] using h

lemma inv_det_eq_integral_stdGaussN2 {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (z : ℝ) :
    ((1 - (Complex.I * (z : ℂ)) • X.map Complex.ofReal).det)⁻¹ =
      ∫ Y, Complex.exp (Complex.I * (z : ℂ) / 2 * ((X * (matY Y * (matY Y)ᵀ)).trace : ℂ))
        ∂stdGaussN2 n := by
  obtain ⟨hQ1, hQ2, hspec⟩ := spectral_theorem_real hX
  set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hmeas : Continuous fun Y : (Fin n × Fin 2) → ℝ =>
      Complex.exp (Complex.I * (z : ℂ) / 2 * ((X * (matY Y * (matY Y)ᵀ)).trace : ℂ)) := by
    have htr : Continuous fun Y : (Fin n × Fin 2) → ℝ => (X * (matY Y * (matY Y)ᵀ)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matY, Matrix.of_apply,
        Matrix.transpose_apply]
      fun_prop
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp htr))
  have hsub :
      ∫ Y, Complex.exp (Complex.I * (z : ℂ) / 2 * ((X * (matY Y * (matY Y)ᵀ)).trace : ℂ))
        ∂stdGaussN2 n =
      ∫ Y, Complex.exp (Complex.I * (z : ℂ) / 2 *
        ((X * (matY (orthActY Q Y) * (matY (orthActY Q Y))ᵀ)).trace : ℂ)) ∂stdGaussN2 n := by
    conv_lhs => rw [← stdGaussN2_orth_invariant Q hQ1]
    rw [integral_map (orthActY Q).continuous.measurable.aemeasurable hmeas.aestronglyMeasurable]
  rw [hsub]
  have hmatY : ∀ Y : (Fin n × Fin 2) → ℝ, matY (orthActY Q Y) = Q * matY Y := by
    intro Y
    ext i a
    simp [matY, orthActY, Matrix.mul_apply]
  have htr_diag : ∀ Y : (Fin n × Fin 2) → ℝ,
      (X * (matY (orthActY Q Y) * (matY (orthActY Q Y))ᵀ)).trace =
        ∑ p : Fin n × Fin 2, hX.eigenvalues p.1 * (Y p) ^ 2 := by
    intro Y
    rw [hmatY Y, Matrix.transpose_mul]
    conv_lhs => rw [hspec]
    have h1 : (Q * Matrix.diagonal hX.eigenvalues * Qᵀ * (Q * matY Y * ((matY Y)ᵀ * Qᵀ))).trace =
        (Matrix.diagonal hX.eigenvalues * (matY Y * (matY Y)ᵀ)).trace := by
      calc (Q * Matrix.diagonal hX.eigenvalues * Qᵀ * (Q * matY Y * ((matY Y)ᵀ * Qᵀ))).trace
          = (Q * Matrix.diagonal hX.eigenvalues * (Qᵀ * Q) * (matY Y * (matY Y)ᵀ) * Qᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Q * (Matrix.diagonal hX.eigenvalues * (matY Y * (matY Y)ᵀ)) * Qᵀ).trace := by
            rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Qᵀ * (Q * (Matrix.diagonal hX.eigenvalues * (matY Y * (matY Y)ᵀ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Qᵀ * Q) * (Matrix.diagonal hX.eigenvalues * (matY Y * (matY Y)ᵀ))).trace := by
            rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal hX.eigenvalues * (matY Y * (matY Y)ᵀ)).trace := by
            rw [hQ1, Matrix.one_mul]
    rw [h1, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, matY, Matrix.of_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [htr_diag]
  have hprod : ∀ Y : (Fin n × Fin 2) → ℝ,
      Complex.exp (Complex.I * (z : ℂ) / 2 * ((∑ p : Fin n × Fin 2, hX.eigenvalues p.1 * (Y p) ^ 2 : ℝ) : ℂ)) =
        ∏ p : Fin n × Fin 2,
          Complex.exp (Complex.I * ((z * hX.eigenvalues p.1 : ℝ) : ℂ) / 2 * (Y p : ℂ) ^ 2) := by
    intro Y
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 1
    push_cast
    ring
  simp_rw [hprod]
  unfold stdGaussN2
  rw [integral_fintype_prod_eq_prod (f := fun (p : Fin n × Fin 2) (y : ℝ) =>
    Complex.exp (Complex.I * ((z * hX.eigenvalues p.1 : ℝ) : ℂ) / 2 * (y : ℂ) ^ 2))]
  rw [Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two, ← sq, integral_cexp_sq_stdGauss_sq]
  rw [det_one_sub_smul_ofReal_eq_prod hX z, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-! ### Section 3: Step 2a — 1D Complex Gaussian Shift and Matrix Polynomial Shift -/

lemma integral_pow_succ_gaussianReal (v : ℝ≥0) (m : ℕ) :
    ∫ g : ℝ, g ^ (m + 1) ∂gaussianReal 0 v =
      (m : ℝ) * (v : ℝ) * ∫ g : ℝ, g ^ (m - 1) ∂gaussianReal 0 v := by
  cases m with
  | zero =>
    simp [integral_id_gaussianReal]
  | succ k =>
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 v)) := by
      simp
    have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 v) =
        fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      ext t
      rw [mgf_fun_id_gaussianReal]
      simp
    have hderiv : deriv (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) =
        fun t : ℝ => ((v : ℝ) * t) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ => (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          have h := (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
          simpa [pow_two, two_mul] using h
        have h := (hsq.const_mul (v : ℝ)).div_const 2
        exact h.congr_deriv (by ring)
      have h2 := h1.exp
      rw [mul_comm] at h2
      exact h2.deriv
    have hsmooth1 : ContDiffAt ℝ (k + 1) (fun t : ℝ => (v : ℝ) * t) 0 := by fun_prop
    have hsmooth2 : ContDiffAt ℝ (k + 1) (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
      fun_prop
    have hid : iteratedDeriv (k + 2) (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 =
        ((k + 1 : ℕ) : ℝ) * (v : ℝ) *
          iteratedDeriv k (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
      rw [iteratedDeriv_succ', hderiv]
      change iteratedDeriv (k + 1)
          ((fun t : ℝ => (v : ℝ) * t) * (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2))) 0 = _
      rw [iteratedDeriv_mul hsmooth1 hsmooth2]
      have hlin_deriv : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => (v : ℝ) * t) 0 =
          if j = 1 then (v : ℝ) else 0 := by
        intro j
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
        split_ifs <;> ring
      rw [Finset.sum_eq_single 1]
      · simp only [Nat.choose_one_right, hlin_deriv, ↓reduceIte, Nat.add_sub_cancel]
      · intro j _ hj1
        simp [hlin_deriv, hj1]
      · intro h1
        exact absurd (Finset.mem_range.mpr (Nat.lt_add_of_pos_left (Nat.succ_pos k))) h1
    have hL := iteratedDeriv_mgf_zero h0 (k + 2)
    have hR := iteratedDeriv_mgf_zero h0 k
    rw [hmgf] at hL hR
    have hfinal := hL.symm.trans (hid.trans (by rw [hR]))
    simpa [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hfinal

lemma integral_mul_add_pow_gaussianReal (v : ℝ≥0) (a : ℂ) (k : ℕ) :
    ∫ g : ℝ, (g : ℂ) * ((g : ℂ) + a) ^ k ∂gaussianReal 0 v =
      (k : ℂ) * (v : ℂ) * ∫ g : ℝ, ((g : ℂ) + a) ^ (k - 1) ∂gaussianReal 0 v := by
  have hint : ∀ m : ℕ, Integrable (fun g : ℝ => (g : ℂ) ^ m) (gaussianReal 0 v) := by
    intro m
    have h := (integrable_pow_gaussianReal v m).ofReal (𝕜 := ℂ)
    simpa using h
  have hint1 : ∫ g : ℝ, (g : ℂ) ∂gaussianReal 0 v = 0 := by
    rw [integral_complex_ofReal, integral_id_gaussianReal, Complex.ofReal_zero]
  have hexp1 : ∀ g : ℝ, (g : ℂ) * ((g : ℂ) + a) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * a ^ (k - j) * (g : ℂ) ^ (j + 1) := by
    intro g
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp1]
  rw [integral_finsetSum _ fun j _ => (hint (j + 1)).const_mul _]
  cases k with
  | zero =>
    simp [hint1]
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : ∫ g : ℝ, ((m + 1).choose 0 : ℂ) * a ^ (m + 1 - 0) * (g : ℂ) ^ (0 + 1)
        ∂gaussianReal 0 v = 0 := by
      rw [integral_const_mul]
      simp [hint1]
    rw [h0, add_zero]
    have hexp2 : ∀ g : ℝ, ((g : ℂ) + a) ^ m =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * a ^ (m - j) * (g : ℂ) ^ j := by
      intro g
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [Nat.add_sub_cancel, hexp2]
    rw [integral_finsetSum _ fun j _ => (hint j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul]
    have hpow : ∫ g : ℝ, (g : ℂ) ^ (j + 1 + 1) ∂gaussianReal 0 v =
        ((j + 1 : ℕ) : ℂ) * (v : ℂ) * ∫ g : ℝ, (g : ℂ) ^ j ∂gaussianReal 0 v := by
      have hreal := integral_pow_succ_gaussianReal v (j + 1)
      have hcast := congr_arg Complex.ofReal hreal
      simpa only [← integral_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_natCast, Nat.add_sub_cancel] using hcast
    rw [hpow]
    have hchoose : ((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) := by
      have hnat : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
        rw [Nat.add_one_mul_choose_eq, mul_comm]
      exact_mod_cast hnat
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub]
    calc ((m + 1).choose (j + 1) : ℂ) * a ^ (m - j) *
          (((j + 1 : ℕ) : ℂ) * (v : ℂ) * ∫ g : ℝ, (g : ℂ) ^ j ∂gaussianReal 0 v)
        = (((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)) *
          (v : ℂ) * (a ^ (m - j) * ∫ g : ℝ, (g : ℂ) ^ j ∂gaussianReal 0 v) := by ring
      _ = ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) *
          (v : ℂ) * (a ^ (m - j) * ∫ g : ℝ, (g : ℂ) ^ j ∂gaussianReal 0 v) := by rw [hchoose]
      _ = ((m + 1 : ℕ) : ℂ) * (v : ℂ) *
          ((m.choose j : ℂ) * a ^ (m - j) * ∫ g : ℝ, (g : ℂ) ^ j ∂gaussianReal 0 v) := by ring

lemma integral_pow_mul_cexp_gaussianReal (v : ℝ≥0) (k : ℕ) :
    ∀ c : ℝ,
      ∫ g : ℝ, (g : ℂ) ^ k * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ)) ∂gaussianReal 0 v =
        Complex.exp (-((v : ℂ) * (c : ℂ) ^ 2 / 2)) *
          ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k ∂gaussianReal 0 v := by
  induction k with
  | zero =>
    intro c
    simp only [pow_zero, one_mul, integral_const, probReal_univ, one_smul, mul_one]
    have hc := charFun_gaussianReal (μ := 0) (v := v) c
    rw [charFun_apply_real] at hc
    simpa [mul_comm, mul_left_comm, mul_assoc] using hc
  | succ k ih =>
    intro c
    have hint_pow : ∀ m : ℕ, Integrable (fun g : ℝ => (g : ℂ) ^ m) (gaussianReal 0 v) := by
      intro m
      simpa using (integrable_pow_gaussianReal v m).ofReal (𝕜 := ℂ)
    have hL_deriv : HasDerivAt
        (fun t : ℝ => ∫ g : ℝ, (g : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (g : ℂ)) ∂gaussianReal 0 v)
        (∫ g : ℝ, Complex.I * (g : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ)) ∂gaussianReal 0 v) c := by
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := gaussianReal 0 v)
        (F := fun (t : ℝ) (g : ℝ) => (g : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (g : ℂ)))
        (F' := fun (t : ℝ) (g : ℝ) => Complex.I * (g : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (t : ℂ) * (g : ℂ)))
        (bound := fun g : ℝ => |g| ^ (k + 1))
        (s := Set.univ) (x₀ := c) Filter.univ_mem
        (Filter.Eventually.of_forall fun t => (by fun_prop : Continuous fun g : ℝ =>
          (g : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (g : ℂ))).aestronglyMeasurable)
        ((integrable_abs_pow_gaussianReal v k).mono'
          (by fun_prop : Continuous fun g : ℝ =>
            (g : ℂ) ^ k * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ))).aestronglyMeasurable
          (ae_of_all _ fun g => by
            have hnorm : ‖Complex.exp (Complex.I * (c : ℂ) * (g : ℂ))‖ = 1 := by
              have : Complex.I * (c : ℂ) * (g : ℂ) = ((c * g : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnorm, mul_one]))
        (by fun_prop : Continuous fun g : ℝ =>
          Complex.I * (g : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ))).aestronglyMeasurable
        (ae_of_all _ fun g t _ => by
          have hnorm : ‖Complex.exp (Complex.I * (t : ℂ) * (g : ℂ))‖ = 1 := by
            have : Complex.I * (t : ℂ) * (g : ℂ) = ((t * g : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, hnorm, mul_one])
        (integrable_abs_pow_gaussianReal v (k + 1))
        (ae_of_all _ fun g t _ => by
          have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) * (g : ℂ))
              (Complex.I * (g : ℂ)) t := by
            have h := ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).mul_const (g : ℂ)
            simpa using h
          have hexp : HasDerivAt
              (fun s : ℝ => (g : ℂ) ^ k * Complex.exp (Complex.I * (s : ℂ) * (g : ℂ)))
              ((g : ℂ) ^ k * (Complex.exp (Complex.I * (t : ℂ) * (g : ℂ)) * (Complex.I * (g : ℂ)))) t :=
            hlin.cexp.const_mul ((g : ℂ) ^ k)
          exact hexp.congr_deriv (by ring))
      exact hdom.2
    have hR_poly : ∀ t : ℝ,
        ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (t : ℂ)) ^ k ∂gaussianReal 0 v =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (∫ g : ℝ, (g : ℂ) ^ (k - j) ∂gaussianReal 0 v)) *
              (Complex.I * (v : ℂ) * (t : ℂ)) ^ j := by
      intro t
      have hexp : ∀ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (t : ℂ)) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (Complex.I * (v : ℂ) * (t : ℂ)) ^ j) * (g : ℂ) ^ (k - j) := by
        intro g
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun j _ => (hint_pow (k - j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
    have hP_deriv : HasDerivAt
        (fun t : ℝ => ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (t : ℂ)) ^ k ∂gaussianReal 0 v)
        ((k : ℂ) * (Complex.I * (v : ℂ)) *
          ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ (k - 1) ∂gaussianReal 0 v) c := by
      simp_rw [hR_poly]
      have hsum : HasDerivAt
          (fun t : ℝ => ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (∫ g : ℝ, (g : ℂ) ^ (k - j) ∂gaussianReal 0 v)) *
              (Complex.I * (v : ℂ) * (t : ℂ)) ^ j)
          (∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (∫ g : ℝ, (g : ℂ) ^ (k - j) ∂gaussianReal 0 v)) *
              ((j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ (j - 1) * (Complex.I * (v : ℂ)))) c :=
        HasDerivAt.fun_sum fun j _ => by
          have hlin : HasDerivAt (fun t : ℝ => Complex.I * (v : ℂ) * (t : ℂ))
              (Complex.I * (v : ℂ)) c := by
            simpa using (hasDerivAt_id c).ofReal_comp.const_mul (Complex.I * (v : ℂ))
          exact (hlin.pow j).const_mul
            ((k.choose j : ℂ) * ∫ g : ℝ, (g : ℂ) ^ (k - j) ∂gaussianReal 0 v)
      have hval : (k : ℂ) * (Complex.I * (v : ℂ)) *
          ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ (k - 1) ∂gaussianReal 0 v =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (∫ g : ℝ, (g : ℂ) ^ (k - j) ∂gaussianReal 0 v)) *
              ((j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ (j - 1) * (Complex.I * (v : ℂ))) := by
        cases k with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
          have hexp2 : ∀ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ m =
              ∑ j ∈ Finset.range (m + 1),
                ((m.choose j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ j) * (g : ℂ) ^ (m - j) := by
            intro g
            rw [add_comm, add_pow]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hexp2]
          rw [integral_finsetSum _ fun j _ => (hint_pow (m - j)).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul]
          have hchoose : ((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
              ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) := by
            have hnat : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
              rw [Nat.add_one_mul_choose_eq, mul_comm]
            exact_mod_cast hnat
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub]
          calc ((m + 1 : ℕ) : ℂ) * (Complex.I * (v : ℂ)) *
                ((m.choose j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ j *
                  ∫ g : ℝ, (g : ℂ) ^ (m - j) ∂gaussianReal 0 v)
              = (((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ)) *
                (∫ g : ℝ, (g : ℂ) ^ (m - j) ∂gaussianReal 0 v) *
                ((Complex.I * (v : ℂ) * (c : ℂ)) ^ j * (Complex.I * (v : ℂ))) := by ring
            _ = (((m + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)) *
                (∫ g : ℝ, (g : ℂ) ^ (m - j) ∂gaussianReal 0 v) *
                ((Complex.I * (v : ℂ) * (c : ℂ)) ^ j * (Complex.I * (v : ℂ))) := by rw [hchoose]
            _ = ((m + 1).choose (j + 1) : ℂ) *
                (∫ g : ℝ, (g : ℂ) ^ (m - j) ∂gaussianReal 0 v) *
                (((j + 1 : ℕ) : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ j * (Complex.I * (v : ℂ))) := by ring
      rwa [← hval] at hsum
    have hexp_deriv : HasDerivAt
        (fun t : ℝ => Complex.exp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)))
        ((-(v : ℂ) * (c : ℂ)) * Complex.exp (-((v : ℂ) * (c : ℂ) ^ 2 / 2))) c := by
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (c : ℂ)) c := by
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 c := by
          simpa using (hasDerivAt_id c).ofReal_comp
        have h := hid.fun_mul hid
        simpa [pow_two, two_mul] using h
      have h1 : HasDerivAt (fun t : ℝ => -((v : ℂ) * (t : ℂ) ^ 2 / 2)) (-(v : ℂ) * (c : ℂ)) c := by
        have h := ((hsq.const_mul (v : ℂ)).div_const 2).neg
        exact h.congr_deriv (by ring)
      have h2 := h1.cexp
      rw [mul_comm] at h2
      exact h2
    have hR_deriv := hexp_deriv.mul hP_deriv
    have heq_fn : (fun t : ℝ => ∫ g : ℝ, (g : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (g : ℂ)) ∂gaussianReal 0 v) =
        fun t : ℝ => Complex.exp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) *
          ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (t : ℂ)) ^ k ∂gaussianReal 0 v := funext ih
    rw [heq_fn] at hL_deriv
    have huniq := hL_deriv.unique hR_deriv
    have hpull : ∫ g : ℝ, Complex.I * (g : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ))
        ∂gaussianReal 0 v =
        Complex.I * ∫ g : ℝ, (g : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (c : ℂ) * (g : ℂ))
          ∂gaussianReal 0 v := by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    rw [hpull] at huniq
    have hstein := integral_mul_add_pow_gaussianReal v (Complex.I * (v : ℂ) * (c : ℂ)) k
    have hsplit : ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ (k + 1) ∂gaussianReal 0 v =
        (∫ g : ℝ, (g : ℂ) * ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k ∂gaussianReal 0 v) +
        (Complex.I * (v : ℂ) * (c : ℂ)) *
          ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k ∂gaussianReal 0 v := by
      have hint_add : ∀ m : ℕ, Integrable (fun g : ℝ => ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ m)
          (gaussianReal 0 v) := by
        intro m
        have hexp : ∀ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ m =
            ∑ j ∈ Finset.range (m + 1),
              ((m.choose j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ j) * (g : ℂ) ^ (m - j) := by
          intro g; rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp]
        exact integrable_finsetSum _ fun j _ => (hint_pow (m - j)).const_mul _
      have hint_mul : Integrable (fun g : ℝ => (g : ℂ) * ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k)
          (gaussianReal 0 v) := by
        have hexp : ∀ g : ℝ, (g : ℂ) * ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k =
            ∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℂ) * (Complex.I * (v : ℂ) * (c : ℂ)) ^ j) * (g : ℂ) ^ (k - j + 1) := by
          intro g; rw [add_comm, add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp]
        exact integrable_finsetSum _ fun j _ => (hint_pow (k - j + 1)).const_mul _
      have hterm : ∀ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ (k + 1) =
          (g : ℂ) * ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k +
          (Complex.I * (v : ℂ) * (c : ℂ)) * ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k := by
        intro g; ring
      simp_rw [hterm]
      rw [integral_add hint_mul ((hint_add k).const_mul _), integral_const_mul]
    rw [hsplit, hstein]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    rw [huniq]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -(Complex.exp (-((v : ℂ) * (c : ℂ) ^ 2 / 2)) * (v : ℂ) * (c : ℂ) *
        ∫ g : ℝ, ((g : ℂ) + Complex.I * (v : ℂ) * (c : ℂ)) ^ k ∂gaussianReal 0 v) * hI2

lemma integral_prod_pow_mul_cexp_pi {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (c : ι → ℝ) (e : ι → ℕ) :
    ∫ x, (∏ i, (x i : ℂ) ^ e i) * Complex.exp (∑ i, Complex.I * (c i : ℂ) * (x i : ℂ))
      ∂(Measure.pi fun i => gaussianReal 0 (v i)) =
    Complex.exp (-∑ i, (v i : ℂ) * (c i : ℂ) ^ 2 / 2) *
      ∫ x, ∏ i, ((x i : ℂ) + Complex.I * (v i : ℂ) * (c i : ℂ)) ^ e i
        ∂(Measure.pi fun i => gaussianReal 0 (v i)) := by
  have hL : ∀ x : ι → ℝ,
      (∏ i, (x i : ℂ) ^ e i) * Complex.exp (∑ i, Complex.I * (c i : ℂ) * (x i : ℂ)) =
        ∏ i, ((x i : ℂ) ^ e i * Complex.exp (Complex.I * (c i : ℂ) * (x i : ℂ))) := by
    intro x
    rw [Complex.exp_sum, Finset.prod_mul_distrib]
  simp_rw [hL]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) =>
        (y : ℂ) ^ e i * Complex.exp (Complex.I * (c i : ℂ) * (y : ℂ))),
      integral_fintype_prod_eq_prod (f := fun i (y : ℝ) =>
        ((y : ℂ) + Complex.I * (v i : ℂ) * (c i : ℂ)) ^ e i)]
  simp_rw [integral_pow_mul_cexp_gaussianReal, Finset.prod_mul_distrib, ← Complex.exp_sum,
    Finset.sum_neg_distrib]

lemma integral_det_mul_cexp_goe (n : ℕ) (w z : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    ∫ x, (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
          Complex.exp (Complex.I * (z : ℂ) / 2 * ((symMat x * A).trace : ℂ))
      ∂OMA.S_mo_403309.entryLaw n =
    Complex.exp (-((z : ℂ) ^ 2 / 4 * ((A * A).trace : ℂ))) *
      ∫ x, (1 + ((w * z : ℝ) : ℂ) • A.map Complex.ofReal -
            (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det
        ∂OMA.S_mo_403309.entryLaw n := by
  let v : Fin n × Fin n → ℝ≥0 := fun p => if p.1 = p.2 then 2 else 1
  let c : Fin n × Fin n → ℝ := fun p =>
    if p.1 = p.2 then z / 2 * A p.1 p.1
    else if p.1 < p.2 then z * A p.1 p.2
    else 0
  have htr : ∀ x : (Fin n × Fin n) → ℝ,
      Complex.I * (z : ℂ) / 2 * ((symMat x * A).trace : ℂ) =
        ∑ p : Fin n × Fin n, Complex.I * (c p : ℂ) * (x p : ℂ) := by
    intro x
    have hreal : z / 2 * (symMat x * A).trace = ∑ p : Fin n × Fin n, c p * x p := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symMat, Matrix.of_apply]
      have hA_sym : ∀ i j : Fin n, A j i = A i j := fun i j => by
        have := congr_fun (congr_fun hA i) j
        simpa [Matrix.transpose_apply] using this
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, x (min i j, max i j) * A j i =
          ∑ i : Fin n, x (i, i) * A i i +
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then x (i, j) * A j i else 0) +
          ∑ i : Fin n, ∑ j : Fin n, (if j < i then x (j, i) * A j i else 0) := by
        have hterm : ∀ i j : Fin n, x (min i j, max i j) * A j i =
            (if i = j then x (i, i) * A i i else 0) +
            (if i < j then x (i, j) * A j i else 0) +
            (if j < i then x (j, i) * A j i else 0) := by
          intro i j
          rcases lt_trichotomy i j with h | rfl | h
          · simp [ne_of_lt h, h, not_lt_of_gt h, min_eq_left h.le, max_eq_right h.le]
          · simp
          · simp [ne_of_gt h, not_lt_of_gt h, h, min_eq_right h.le, max_eq_left h.le]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ => by simp
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then x (j, i) * A j i else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then x (i, j) * A i j else 0) := by
        rw [Finset.sum_comm]
      rw [hsplit, hswap]
      have hrhs : ∀ a b : Fin n, c (a, b) * x (a, b) =
          (if a = b then z / 2 * (x (a, a) * A a a) else 0) +
          (if a < b then z * (x (a, b) * A a b) else 0) := by
        intro a b
        simp only [c]
        rcases lt_trichotomy a b with h | rfl | h
        · simp [ne_of_lt h, h]; ring
        · simp; ring
        · simp [ne_of_gt h, not_lt_of_gt h]
      simp_rw [hrhs, Finset.sum_add_distrib]
      have hdiag : ∑ a : Fin n, ∑ b : Fin n, (if a = b then z / 2 * (x (a, a) * A a a) else 0) =
          z / 2 * ∑ a : Fin n, x (a, a) * A a a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [hdiag]
      have hoff : ∑ i : Fin n, ∑ j : Fin n, (if i < j then x (i, j) * A j i else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then x (i, j) * A i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          split_ifs <;> simp [hA_sym]
      rw [hoff]
      have hmul : ∑ a : Fin n, ∑ b : Fin n, (if a < b then z * (x (a, b) * A a b) else 0) =
          z * ∑ a : Fin n, ∑ b : Fin n, (if a < b then x (a, b) * A a b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hmul]
      ring
    have hcast := congr_arg (fun r : ℝ => Complex.I * (r : ℂ)) hreal
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_div_assoc, mul_assoc] using hcast
  have hexp_eq : -∑ p : Fin n × Fin n, (v p : ℂ) * (c p : ℂ) ^ 2 / 2 =
      -((z : ℂ) ^ 2 / 4 * ((A * A).trace : ℂ)) := by
    congr 1
    have hreal : ∑ p : Fin n × Fin n, (v p : ℝ) * (c p) ^ 2 / 2 =
        z ^ 2 / 4 * (A * A).trace := by
      rw [Fintype.sum_prod_type]
      have hA_sym : ∀ i j : Fin n, A j i = A i j := fun i j => by
        have := congr_fun (congr_fun hA i) j
        simpa [Matrix.transpose_apply] using this
      have htrA : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hA_sym i j, sq]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 =
          ∑ i : Fin n, (A i i) ^ 2 +
          2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then (A i j) ^ 2 else 0) := by
        have hterm : ∀ i j : Fin n, (A i j) ^ 2 =
            (if i = j then (A i i) ^ 2 else 0) +
            (if i < j then (A i j) ^ 2 else 0) +
            (if j < i then (A i j) ^ 2 else 0) := by
          intro i j
          rcases lt_trichotomy i j with h | rfl | h
          · simp [ne_of_lt h, h, not_lt_of_gt h]
          · simp
          · simp [ne_of_gt h, not_lt_of_gt h, h]
        have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then (A i j) ^ 2 else 0) =
            ∑ i : Fin n, ∑ j : Fin n, (if i < j then (A i j) ^ 2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [hA_sym]
          · rfl
        calc ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2
            = ∑ i : Fin n, ∑ j : Fin n,
                ((if i = j then (A i i) ^ 2 else 0) +
                 (if i < j then (A i j) ^ 2 else 0) +
                 (if j < i then (A i j) ^ 2 else 0)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
          _ = (∑ i : Fin n, ∑ j : Fin n, (if i = j then (A i i) ^ 2 else 0)) +
              (∑ i : Fin n, ∑ j : Fin n, (if i < j then (A i j) ^ 2 else 0)) +
              (∑ i : Fin n, ∑ j : Fin n, (if j < i then (A i j) ^ 2 else 0)) := by
              simp only [Finset.sum_add_distrib]
          _ = ∑ i : Fin n, (A i i) ^ 2 +
              2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then (A i j) ^ 2 else 0) := by
              rw [hswap]
              have hd : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (A i i) ^ 2 else 0) =
                  ∑ i : Fin n, (A i i) ^ 2 :=
                Finset.sum_congr rfl fun i _ => by simp
              rw [hd]; ring
      rw [htrA, hsplit]
      have hlhs : ∀ a b : Fin n, (v (a, b) : ℝ) * (c (a, b)) ^ 2 / 2 =
          (if a = b then z ^ 2 / 4 * (A a a) ^ 2 else 0) +
          (if a < b then z ^ 2 / 2 * (A a b) ^ 2 else 0) := by
        intro a b
        simp only [v, c]
        rcases lt_trichotomy a b with h | rfl | h
        · simp [ne_of_lt h, h]; ring
        · simp; ring
        · simp [ne_of_gt h, not_lt_of_gt h]
      simp_rw [hlhs, Finset.sum_add_distrib]
      have hd : ∑ a : Fin n, ∑ b : Fin n, (if a = b then z ^ 2 / 4 * (A a a) ^ 2 else 0) =
          z ^ 2 / 4 * ∑ a : Fin n, (A a a) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp
      have ho : ∑ a : Fin n, ∑ b : Fin n, (if a < b then z ^ 2 / 2 * (A a b) ^ 2 else 0) =
          z ^ 2 / 2 * ∑ a : Fin n, ∑ b : Fin n, (if a < b then (A a b) ^ 2 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hd, ho]
      ring
    exact_mod_cast hreal
  have hshift_entry : ∀ (x : (Fin n × Fin n) → ℝ) (i j : Fin n),
      (1 + ((w * z : ℝ) : ℂ) • A.map Complex.ofReal -
          (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal) i j =
      (if i = j then (1 : ℂ) else 0) +
        (-(Complex.I * (w : ℂ))) *
          ((x (min i j, max i j) : ℂ) +
            Complex.I * (v (min i j, max i j) : ℂ) * (c (min i j, max i j) : ℂ)) := by
    intro x i j
    have hvc : (v (min i j, max i j) : ℂ) * (c (min i j, max i j) : ℂ) = (z : ℂ) * (A i j : ℂ) := by
      have hA_sym : A j i = A i j := by
        have := congr_fun (congr_fun hA i) j
        simpa [Matrix.transpose_apply] using this
      simp only [v, c]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [min_eq_left h.le, max_eq_right h.le, ne_of_lt h, h]
      · simp; ring
      · simp [min_eq_right h.le, max_eq_left h.le, ne_of_lt h, h, hA_sym]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, symMat, Matrix.of_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have hmul : -(Complex.I * (w : ℂ)) * Complex.I * (v (min i j, max i j) : ℂ) *
        (c (min i j, max i j) : ℂ) = ((w * z : ℝ) : ℂ) * (A i j : ℂ) := by
      rw [mul_assoc (-(Complex.I * (w : ℂ)) * Complex.I), hvc]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(w : ℂ) * (z : ℂ) * (A i j : ℂ) * hI2
    rw [hmul]
    ring
  have hdet_expand : ∀ (u : (Fin n × Fin n) → ℂ),
      (Matrix.of fun i j : Fin n =>
        (-(Complex.I * (w : ℂ))) * u (min i j, max i j) + (if i = j then (1 : ℂ) else 0)).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
        ((Equiv.Perm.sign σ : ℂ) *
          (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
          (-(Complex.I * (w : ℂ))) ^ S.card) *
          ∏ p : Fin n × Fin n, (u p) ^ (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card := by
    intro u
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod_S : ∏ a ∈ S, (-(Complex.I * (w : ℂ))) * u (min (σ a) a, max (σ a) a) =
        (-(Complex.I * (w : ℂ))) ^ S.card *
          ∏ p : Fin n × Fin n, (u p) ^ (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun a => (min (σ a) a, max (σ a) a)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ => ?_
      calc ∏ a ∈ S.filter (fun a => (min (σ a) a, max (σ a) a) = p), u (min (σ a) a, max (σ a) a)
          = ∏ _a ∈ S.filter (fun a => (min (σ a) a, max (σ a) a) = p), u p := by
            refine Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = (u p) ^ (S.filter (fun a => (min (σ a) a, max (σ a) a) = p)).card := Finset.prod_const _
    rw [hprod_S]
    ring
  have hL_det : ∀ x : (Fin n × Fin n) → ℝ,
      (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
        ((Equiv.Perm.sign σ : ℂ) *
          (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
          (-(Complex.I * (w : ℂ))) ^ S.card) *
          ∏ p : Fin n × Fin n, (x p : ℂ) ^ (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card := by
    intro x
    rw [← hdet_expand (fun p => (x p : ℂ))]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      symMat, Matrix.of_apply, smul_eq_mul]
    ring
  have hR_det : ∀ x : (Fin n × Fin n) → ℝ,
      (1 + ((w * z : ℝ) : ℂ) • A.map Complex.ofReal -
          (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
        ((Equiv.Perm.sign σ : ℂ) *
          (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
          (-(Complex.I * (w : ℂ))) ^ S.card) *
          ∏ p : Fin n × Fin n,
            ((x p : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^
              (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card := by
    intro x
    rw [← hdet_expand (fun p => (x p : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ))]
    congr 1
    ext i j
    rw [hshift_entry x i j, Matrix.of_apply, add_comm]
  simp_rw [hL_det, hR_det, htr]
  have hint_prod_cexp : ∀ e : Fin n × Fin n → ℕ,
      Integrable (fun x : (Fin n × Fin n) → ℝ =>
        (∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ)))
        (OMA.S_mo_403309.entryLaw n) := by
    intro e
    refine (integrable_prod_abs_pow_pi v e).mono'
      (by fun_prop : Continuous fun x : (Fin n × Fin n) → ℝ =>
        (∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hnorm : ‖Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))‖ = 1 := by
      have : ∑ p, Complex.I * (c p : ℂ) * (x p : ℂ) = ((∑ p, c p * x p : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm, mul_one, norm_prod]
    exact le_of_eq (Finset.prod_congr rfl fun p _ => by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs])
  have hint_prod_shift : ∀ e : Fin n × Fin n → ℕ,
      Integrable (fun x : (Fin n × Fin n) → ℝ =>
        ∏ p, ((x p : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^ e p)
        (OMA.S_mo_403309.entryLaw n) := by
    intro e
    unfold OMA.S_mo_403309.entryLaw
    refine Integrable.fintype_prod
      (f := fun (p : Fin n × Fin n) (y : ℝ) => ((y : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^ e p)
      fun p => ?_
    have hexp : ∀ y : ℝ, ((y : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^ e p =
        ∑ j ∈ Finset.range (e p + 1),
          ((e p).choose j : ℂ) * (Complex.I * (v p : ℂ) * (c p : ℂ)) ^ j * (y : ℂ) ^ (e p - j) := by
      intro y; rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    exact integrable_finsetSum _ fun j _ => by
      simpa using ((integrable_pow_gaussianReal (v p) (e p - j)).ofReal (𝕜 := ℂ)).const_mul _
  have hint_L_S : ∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
      Integrable (fun x : (Fin n × Fin n) → ℝ =>
        ((Equiv.Perm.sign σ : ℂ) *
          (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
          (-(Complex.I * (w : ℂ))) ^ S.card) *
          (∏ p : Fin n × Fin n,
            (x p : ℂ) ^ (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card) *
          Complex.exp (∑ p : Fin n × Fin n, Complex.I * (c p : ℂ) * (x p : ℂ)))
        (OMA.S_mo_403309.entryLaw n) := by
    intro σ S
    have h := (hint_prod_cexp (fun p => (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card)).const_mul
      ((Equiv.Perm.sign σ : ℂ) * (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
        (-(Complex.I * (w : ℂ))) ^ S.card)
    exact h.congr (ae_of_all _ fun x => by ring)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun S _ => hint_L_S σ S,
      integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun S _ => (hint_prod_shift _).const_mul _,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun S _ => hint_L_S σ S,
      integral_finsetSum _ fun S _ => (hint_prod_shift _).const_mul _,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  set coef : ℂ := (Equiv.Perm.sign σ : ℂ) *
    (∏ a ∈ Finset.univ \ S, (if σ a = a then (1 : ℂ) else 0)) *
    (-(Complex.I * (w : ℂ))) ^ S.card
  set e : Fin n × Fin n → ℕ := fun p => (S.filter fun a => (min (σ a) a, max (σ a) a) = p).card
  have hmulL : (fun x : (Fin n × Fin n) → ℝ =>
      coef * (∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))) =
      fun x => coef * ((∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))) :=
    funext fun x => mul_assoc _ _ _
  change ∫ x, coef * (∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))
      ∂OMA.S_mo_403309.entryLaw n =
    Complex.exp (-((z : ℂ) ^ 2 / 4 * ((A * A).trace : ℂ))) *
      ∫ x, coef * ∏ p, ((x p : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^ e p
        ∂OMA.S_mo_403309.entryLaw n
  rw [hmulL, integral_const_mul, integral_const_mul]
  have hpi : ∫ x, (∏ p, (x p : ℂ) ^ e p) * Complex.exp (∑ p, Complex.I * (c p : ℂ) * (x p : ℂ))
      ∂OMA.S_mo_403309.entryLaw n =
      Complex.exp (-((z : ℂ) ^ 2 / 4 * ((A * A).trace : ℂ))) *
        ∫ x, ∏ p, ((x p : ℂ) + Complex.I * (v p : ℂ) * (c p : ℂ)) ^ e p
          ∂OMA.S_mo_403309.entryLaw n := by
    unfold OMA.S_mo_403309.entryLaw
    rw [integral_prod_pow_mul_cexp_pi v c e, hexp_eq]
  rw [hpi]
  ring

/-! ### Section 4: Step 2b — D_n(w), Involution Counting, and Rank-2 Expansion -/

noncomputable def Dpoly (n : ℕ) (w : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n / 2 + 1), Dcoeff n m * w ^ (2 * m)

lemma Dcoeff_zero (n : ℕ) : Dcoeff n 0 = 1 := by
  unfold Dcoeff
  simp [Nat.factorial_ne_zero]

lemma Dcoeff_eq_zero_of_lt {n m : ℕ} (h : n < 2 * m) : Dcoeff n m = 0 := by
  unfold Dcoeff
  rw [if_neg (not_le_of_gt h)]

lemma Dpoly_eq_sum_range {n N : ℕ} (hN : n / 2 + 1 ≤ N) (w : ℝ) :
    Dpoly n w = ∑ m ∈ Finset.range N, Dcoeff n m * w ^ (2 * m) := by
  unfold Dpoly
  exact Finset.sum_subset (f := fun m => Dcoeff n m * w ^ (2 * m)) (Finset.range_mono hN) fun m _ hm => by
    have hlt : n < 2 * m := by
      rw [Finset.mem_range] at hm
      omega
    rw [Dcoeff_eq_zero_of_lt hlt, zero_mul]

lemma Dpoly_zero (w : ℝ) : Dpoly 0 w = 1 := by
  simp [Dpoly, Dcoeff]

lemma Dpoly_one (w : ℝ) : Dpoly 1 w = 1 := by
  simp [Dpoly, Dcoeff]

lemma Dcoeff_succ_succ (n m : ℕ) :
    Dcoeff (n + 2) (m + 1) = Dcoeff (n + 1) (m + 1) + ((n + 1 : ℕ) : ℝ) * Dcoeff n m := by
  unfold Dcoeff
  by_cases h1 : 2 * (m + 1) ≤ n + 1
  · have h2 : 2 * (m + 1) ≤ n + 2 := by omega
    have h0 : 2 * m ≤ n := by omega
    rw [if_pos h2, if_pos h1, if_pos h0]
    set k := n + 1 - 2 * (m + 1)
    have hk1 : n + 2 - 2 * (m + 1) = k + 1 := by omega
    have hk0 : n - 2 * m = k + 1 := by omega
    rw [hk1, hk0]
    have hfac_n2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n + 1)
    have hfac_n1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hfac_k1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac_m1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hsum_nat : (k + 1 : ℕ) + 2 * (m + 1) = n + 2 := by omega
    have hsum_real : ((k + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have hpos_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpos_k1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpos_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpos_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpos_2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rw [hfac_n2, hfac_k1, hfac_m1, hpow, hfac_n1]
    field_simp
    rw [← hsum_real]
  · by_cases h2 : 2 * (m + 1) ≤ n + 2
    · have heq : 2 * (m + 1) = n + 2 := by omega
      have h0 : 2 * m = n := by omega
      rw [if_pos h2, if_neg h1, if_pos (le_of_eq h0), zero_add]
      have hsub2 : n + 2 - 2 * (m + 1) = 0 := by omega
      have hsub0 : n - 2 * m = 0 := by omega
      rw [hsub2, hsub0, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul]
      have hfac_n2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by
        have h := Nat.factorial_succ (n + 1)
        rw [Nat.factorial_succ n] at h
        exact_mod_cast h
      have hfac_m1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      have heq_real : 2 * ((m + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by exact_mod_cast heq
      have hpos_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpos_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hpos_2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      rw [hfac_n2, hfac_m1, hpow, ← heq_real]
      field_simp
    · have h0 : ¬(2 * m ≤ n) := by omega
      rw [if_neg h2, if_neg h1, if_neg h0]
      ring

lemma Dpoly_succ_succ (n : ℕ) (w : ℝ) :
    Dpoly (n + 2) w = Dpoly (n + 1) w + ((n + 1 : ℕ) : ℝ) * w ^ 2 * Dpoly n w := by
  rw [Dpoly_eq_sum_range (N := n + 3) (by omega),
      Dpoly_eq_sum_range (N := n + 3) (by omega),
      Dpoly_eq_sum_range (N := n + 2) (by omega)]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => arg 1; rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, mul_one, Dcoeff_zero, Dcoeff_succ_succ]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have htail : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℝ) * Dcoeff n k * w ^ (2 * (k + 1)) =
      ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℝ) * w ^ 2 * (Dcoeff n k * w ^ (2 * k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : w ^ (2 * (k + 1)) = w ^ 2 * w ^ (2 * k) := by rw [mul_add, pow_add]; ring
    rw [hpow]
    ring
  rw [htail]
  ring

lemma hasDerivAt_Dpoly (n : ℕ) (w : ℝ) :
    HasDerivAt (Dpoly n)
      (∑ m ∈ Finset.range (n / 2 + 1), Dcoeff n m * ((2 * m : ℕ) : ℝ) * w ^ (2 * m - 1)) w := by
  unfold Dpoly
  have h := HasDerivAt.fun_sum (u := Finset.range (n / 2 + 1)) fun m _ =>
    (hasDerivAt_pow (2 * m) w).const_mul (Dcoeff n m)
  exact h.congr_deriv (Finset.sum_congr rfl fun m _ => by ring)

lemma Dpoly_euler (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    (n : ℝ) * Dpoly n w - w * deriv (Dpoly n) w = (n : ℝ) * Dpoly (n - 1) w := by
  rw [(hasDerivAt_Dpoly n w).deriv]
  rw [Dpoly_eq_sum_range (n := n) (N := n / 2 + 1) le_rfl,
      Dpoly_eq_sum_range (n := n - 1) (N := n / 2 + 1) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hw : w * (Dcoeff n m * ((2 * m : ℕ) : ℝ) * w ^ (2 * m - 1)) =
      ((2 * m : ℕ) : ℝ) * Dcoeff n m * w ^ (2 * m) := by
    cases m with
    | zero => simp
    | succ k =>
      have hpow : w * w ^ (2 * (k + 1) - 1) = w ^ (2 * (k + 1)) := by
        have h1 : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
        conv_rhs => rw [h1, pow_succ']
      calc w * (Dcoeff n (k + 1) * ((2 * (k + 1) : ℕ) : ℝ) * w ^ (2 * (k + 1) - 1))
          = ((2 * (k + 1) : ℕ) : ℝ) * Dcoeff n (k + 1) * (w * w ^ (2 * (k + 1) - 1)) := by ring
        _ = ((2 * (k + 1) : ℕ) : ℝ) * Dcoeff n (k + 1) * w ^ (2 * (k + 1)) := by rw [hpow]
  rw [hw]
  have hcoeff : ((n : ℝ) - ((2 * m : ℕ) : ℝ)) * Dcoeff n m = (n : ℝ) * Dcoeff (n - 1) m := by
    unfold Dcoeff
    by_cases h1 : 2 * m ≤ n - 1
    · have h2 : 2 * m ≤ n := by omega
      rw [if_pos h2, if_pos h1]
      set k := n - 1 - 2 * m
      have hk : n - 2 * m = k + 1 := by omega
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hk]
      have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have h : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [hn_eq]
          rw [Nat.factorial_succ, ← hn_eq]
        exact_mod_cast h
      have hfac_k : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hdiff : (n : ℝ) - ((2 * m : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        have hnat : k + 1 + 2 * m = n := by omega
        have hreal : ((k + 1 : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hpos_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpos_k1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hpos_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpos_2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      rw [hdiff, hfac_n, hfac_k]
      field_simp
    · by_cases h2 : 2 * m ≤ n
      · have heq : 2 * m = n := by omega
        rw [if_pos h2, if_neg h1, mul_zero]
        have heq_r : ((2 * m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast heq
        rw [heq_r, sub_self, zero_mul]
      · rw [if_neg h2, if_neg h1, mul_zero, mul_zero]
  calc (n : ℝ) * (Dcoeff n m * w ^ (2 * m)) - ((2 * m : ℕ) : ℝ) * Dcoeff n m * w ^ (2 * m)
      = (((n : ℝ) - ((2 * m : ℕ) : ℝ)) * Dcoeff n m) * w ^ (2 * m) := by ring
    _ = ((n : ℝ) * Dcoeff (n - 1) m) * w ^ (2 * m) := by rw [hcoeff]
    _ = (n : ℝ) * (Dcoeff (n - 1) m * w ^ (2 * m)) := by ring

noncomputable def involSum (α : Type*) [Fintype α] [DecidableEq α] (w : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm α, if σ * σ = 1 then w ^ σ.support.card else 0

lemma involSum_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (w : ℝ) : involSum α w = involSum β w := by
  unfold involSum
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  have hmul : (Equiv.permCongr e σ) * (Equiv.permCongr e σ) = 1 ↔ σ * σ = 1 := by
    constructor
    · intro h
      refine Equiv.ext fun a => ?_
      have h1 := congr_arg (fun ρ : Equiv.Perm β => ρ (e a)) h
      exact e.injective (by simpa [Equiv.permCongr_apply] using h1)
    · intro h
      refine Equiv.ext fun b => ?_
      have h1 := congr_arg (fun ρ : Equiv.Perm α => ρ (e.symm b)) h
      simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.one_apply] at h1 ⊢
      rw [h1, e.apply_symm_apply]
  have hcard : (Equiv.permCongr e σ).support.card = σ.support.card := by
    refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
    · intro b hb
      rw [Equiv.Perm.mem_support] at hb ⊢
      intro h
      apply hb
      simp [Equiv.permCongr_apply, h]
    · intro b₁ _ b₂ _ h
      exact e.symm.injective h
    · intro a ha
      refine ⟨e a, ?_, e.symm_apply_apply a⟩
      rw [Equiv.Perm.mem_support] at ha ⊢
      intro h
      apply ha
      apply e.injective
      simpa [Equiv.permCongr_apply] using h
  simp only [hmul, hcard]

lemma involSum_fin (n : ℕ) (w : ℝ) : involSum (Fin n) w = Dpoly n w := by
  induction n using Nat.twoStepInduction with
  | zero =>
    unfold involSum
    rw [Fintype.sum_unique]
    simp [Dpoly_zero]
  | one =>
    unfold involSum
    rw [Fintype.sum_unique]
    simp [Dpoly_one]
  | more n ih0 ih1 =>
    rw [Dpoly_succ_succ, ← ih0, ← ih1]
    unfold involSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 2)) => σ 0)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Fin.sum_univ_succ]
    congr 1
    · let T := {i : Fin (n + 2) // i ≠ 0}
      have hcardT : Fintype.card T = n + 1 := by
        simp [T, Fintype.card_subtype_compl]
      change _ = involSum (Fin (n + 1)) w
      rw [← involSum_congr (Fintype.equivFinOfCardEq hcardT) w]
      unfold involSum
      let ext0 : Equiv.Perm T → Equiv.Perm (Fin (n + 2)) := fun τ =>
        { toFun := fun i => if h : i = 0 then 0 else (τ ⟨i, h⟩).val
          invFun := fun i => if h : i = 0 then 0 else (τ.symm ⟨i, h⟩).val
          left_inv := fun i => by
            by_cases h : i = 0
            · simp [h]
            · simp [h, (τ ⟨i, h⟩).property]
          right_inv := fun i => by
            by_cases h : i = 0
            · simp [h]
            · simp [h, (τ.symm ⟨i, h⟩).property] }
      symm
      refine Finset.sum_bij (fun τ _ => ext0 τ) ?_ ?_ ?_ ?_
      · intro τ _
        simp [ext0]
      · intro τ₁ _ τ₂ _ h
        refine Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_
        have hval := congr_arg (fun σ : Equiv.Perm (Fin (n + 2)) => σ i) h
        simpa [ext0, hi] using hval
      · intro σ hσ
        have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
        let τ : Equiv.Perm T :=
          { toFun := fun x => ⟨σ x.val, fun h => x.property (σ.injective (h.trans h0.symm))⟩
            invFun := fun x => ⟨σ.symm x.val, fun h => x.property (by
              have := congr_arg σ h; simpa [h0] using this)⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        refine Equiv.ext fun i => ?_
        by_cases h : i = 0
        · simp [ext0, h, h0]
        · simp [ext0, τ, h]
      · intro τ _
        have hmul : ext0 τ * ext0 τ = 1 ↔ τ * τ = 1 := by
          constructor
          · intro h
            refine Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_
            have hval := congr_arg (fun σ : Equiv.Perm (Fin (n + 2)) => σ i) h
            simpa [ext0, hi, (τ ⟨i, hi⟩).property] using hval
          · intro h
            refine Equiv.ext fun i => ?_
            by_cases hi : i = 0
            · simp [ext0, hi]
            · have hval := congr_arg (fun ρ : Equiv.Perm T => (ρ ⟨i, hi⟩).val) h
              simpa [ext0, hi, (τ ⟨i, hi⟩).property] using hval
        have hsupp : (ext0 τ).support.card = τ.support.card := by
          refine Finset.card_bij (fun i hi => ⟨i, fun h0 => by
              rw [Equiv.Perm.mem_support] at hi; simp [ext0, h0] at hi⟩) ?_ ?_ ?_
          · intro i hi
            rw [Equiv.Perm.mem_support] at hi ⊢
            intro h
            apply hi
            have hne0 : i ≠ 0 := fun h0 => hi (by simp [ext0, h0])
            have hval := congr_arg Subtype.val h
            simpa [ext0, hne0] using hval
          · intro i₁ _ i₂ _ h
            exact congr_arg Subtype.val h
          · intro ⟨i, hi⟩ hτ
            refine ⟨i, ?_, rfl⟩
            rw [Equiv.Perm.mem_support] at hτ ⊢
            intro h
            apply hτ
            refine Subtype.ext ?_
            simpa [ext0, hi] using h
        simp only [hmul, hsupp]
    · have hfiber : ∀ k : Fin (n + 1),
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ 0 = k.succ),
            if σ * σ = 1 then w ^ σ.support.card else 0) =
          w ^ 2 * ∑ τ : Equiv.Perm (Fin n), if τ * τ = 1 then w ^ τ.support.card else 0 := by
        intro k
        set j : Fin (n + 2) := k.succ
        have hj0 : j ≠ 0 := Fin.succ_ne_zero k
        let T := {i : Fin (n + 2) // i ≠ 0 ∧ i ≠ j}
        have hcardT : Fintype.card T = n := by
          have h1 : Fintype.card {i : Fin (n + 2) // i ∉ ({0, j} : Finset (Fin (n + 2)))} =
              n + 2 - ({0, j} : Finset (Fin (n + 2))).card := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          have h2 : ({0, j} : Finset (Fin (n + 2))).card = 2 := Finset.card_pair hj0.symm
          have h3 : Fintype.card T = Fintype.card {i : Fin (n + 2) // i ∉ ({0, j} : Finset (Fin (n + 2)))} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
          omega
        change _ = w ^ 2 * involSum (Fin n) w
        rw [← involSum_congr (Fintype.equivFinOfCardEq hcardT) w]
        unfold involSum
        rw [← Finset.sum_filter (p := fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1),
            ← Finset.sum_filter (p := fun τ : Equiv.Perm T => τ * τ = 1), Finset.mul_sum]
        let extJ : Equiv.Perm T → Equiv.Perm (Fin (n + 2)) := fun τ =>
          { toFun := fun i =>
              if h0 : i = 0 then j else if hj : i = j then 0 else (τ ⟨i, h0, hj⟩).val
            invFun := fun i =>
              if h0 : i = 0 then j else if hj : i = j then 0 else (τ.symm ⟨i, h0, hj⟩).val
            left_inv := fun i => by
              by_cases h0 : i = 0
              · simp [h0, hj0]
              · by_cases hj : i = j
                · simp [hj, hj0]
                · simp [h0, hj, (τ ⟨i, h0, hj⟩).property.1, (τ ⟨i, h0, hj⟩).property.2]
            right_inv := fun i => by
              by_cases h0 : i = 0
              · simp [h0, hj0]
              · by_cases hj : i = j
                · simp [hj, hj0]
                · simp [h0, hj, (τ.symm ⟨i, h0, hj⟩).property.1, (τ.symm ⟨i, h0, hj⟩).property.2] }
        symm
        refine Finset.sum_bij (fun τ _ => extJ τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          have hmul : τ * τ = 1 := (Finset.mem_filter.mp hτ).2
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, by simp [extJ]⟩, ?_⟩
          refine Equiv.ext fun i => ?_
          by_cases h0 : i = 0
          · simp [extJ, h0, hj0]
          · by_cases hj : i = j
            · simp [extJ, hj, hj0]
            · have hval := congr_arg (fun ρ : Equiv.Perm T => (ρ ⟨i, h0, hj⟩).val) hmul
              simpa [extJ, h0, hj, (τ ⟨i, h0, hj⟩).property.1, (τ ⟨i, h0, hj⟩).property.2] using hval
        · intro τ₁ _ τ₂ _ h
          refine Equiv.ext fun ⟨i, h0, hj⟩ => Subtype.ext ?_
          have hval := congr_arg (fun σ : Equiv.Perm (Fin (n + 2)) => σ i) h
          simpa [extJ, h0, hj] using hval
        · intro σ hσ
          rw [Finset.mem_filter, Finset.mem_filter] at hσ
          have hσ0 : σ 0 = j := hσ.1.2
          have hσmul : σ * σ = 1 := hσ.2
          have hσj : σ j = 0 := by
            have := congr_arg (fun ρ : Equiv.Perm (Fin (n + 2)) => ρ 0) hσmul
            simpa [hσ0] using this
          let τ : Equiv.Perm T :=
            { toFun := fun x => ⟨σ x.val,
                fun h => x.property.2 (σ.injective (h.trans hσj.symm)),
                fun h => x.property.1 (σ.injective (h.trans hσ0.symm))⟩
              invFun := fun x => ⟨σ.symm x.val,
                fun h => x.property.2 (by have := congr_arg σ h; simpa [hσ0] using this),
                fun h => x.property.1 (by have := congr_arg σ h; simpa [hσj] using this)⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
          refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine Equiv.ext fun ⟨i, h0, hj⟩ => Subtype.ext ?_
            have := congr_arg (fun ρ : Equiv.Perm (Fin (n + 2)) => ρ i) hσmul
            simpa [τ] using this
          · refine Equiv.ext fun i => ?_
            by_cases h0 : i = 0
            · simp [extJ, h0, hσ0]
            · by_cases hj : i = j
              · simp [extJ, hj, hj0, hσj]
              · simp [extJ, τ, h0, hj]
        · intro τ _
          have hsupp : (extJ τ).support.card = τ.support.card + 2 := by
            have hmem0 : (0 : Fin (n + 2)) ∈ (extJ τ).support := by
              rw [Equiv.Perm.mem_support]; simp [extJ, hj0]
            have hmemj : j ∈ (extJ τ).support := by
              rw [Equiv.Perm.mem_support]; simp [extJ, hj0, hj0.symm]
            have hsub : ({0, j} : Finset (Fin (n + 2))) ⊆ (extJ τ).support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hdiff : ((extJ τ).support \ {0, j}).card = τ.support.card := by
              refine Finset.card_bij (fun i hi =>
                ⟨i, by simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hi.2.1,
                    by simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hi.2.2⟩)
                ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                rw [Equiv.Perm.mem_support] at hi ⊢
                intro h
                apply hi.1
                have hval := congr_arg Subtype.val h
                simpa [extJ, hi.2.1, hi.2.2] using hval
              · intro i₁ _ i₂ _ h
                exact congr_arg Subtype.val h
              · intro ⟨i, h0, hj⟩ hτ
                refine ⟨i, ?_, rfl⟩
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨?_, h0, hj⟩
                rw [Equiv.Perm.mem_support] at hτ ⊢
                intro h
                apply hτ
                refine Subtype.ext ?_
                simpa [extJ, h0, hj] using h
            have hcard_pair : ({0, j} : Finset (Fin (n + 2))).card = 2 := Finset.card_pair hj0.symm
            have hcard_sdiff : ((extJ τ).support \ {0, j}).card = (extJ τ).support.card - ({0, j} : Finset (Fin (n + 2))).card :=
              Finset.card_sdiff_of_subset hsub
            have hcard_le : ({0, j} : Finset (Fin (n + 2))).card ≤ (extJ τ).support.card :=
              Finset.card_le_card hsub
            omega
          rw [hsupp, pow_add, mul_comm]
      simp_rw [hfiber]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

lemma involSum_fixing (n : ℕ) (S : Finset (Fin n)) (w : ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
      if σ * σ = 1 ∧ ∀ a ∈ S, σ a = a then w ^ σ.support.card else 0) =
    Dpoly (n - S.card) w := by
  let T := {i : Fin n // i ∉ S}
  have hcardT : Fintype.card T = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [← involSum_fin (n - S.card) w, ← involSum_congr (Fintype.equivFinOfCardEq hcardT) w]
  unfold involSum
  let extS : Equiv.Perm T → Equiv.Perm (Fin n) := fun τ =>
    { toFun := fun i => if h : i ∈ S then i else (τ ⟨i, h⟩).val
      invFun := fun i => if h : i ∈ S then i else (τ.symm ⟨i, h⟩).val
      left_inv := fun i => by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, (τ ⟨i, h⟩).property]
      right_inv := fun i => by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, (τ.symm ⟨i, h⟩).property] }
  rw [← Finset.sum_filter (p := fun σ : Equiv.Perm (Fin n) => σ * σ = 1 ∧ ∀ a ∈ S, σ a = a),
      ← Finset.sum_filter (p := fun τ : Equiv.Perm T => τ * τ = 1)]
  symm
  refine Finset.sum_bij (fun τ _ => extS τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    have hmul : τ * τ = 1 := (Finset.mem_filter.mp hτ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, fun a ha => by simp [extS, ha]⟩
    refine Equiv.ext fun i => ?_
    by_cases h : i ∈ S
    · simp [extS, h]
    · have hval := congr_arg (fun ρ : Equiv.Perm T => (ρ ⟨i, h⟩).val) hmul
      simpa [extS, h, (τ ⟨i, h⟩).property] using hval
  · intro τ₁ _ τ₂ _ h
    refine Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_
    have hval := congr_arg (fun σ : Equiv.Perm (Fin n) => σ i) h
    simpa [extS, hi] using hval
  · intro σ hσ
    obtain ⟨hσmul, hσfix⟩ := (Finset.mem_filter.mp hσ).2
    let τ : Equiv.Perm T :=
      { toFun := fun x => ⟨σ x.val, fun h => x.property (by
          have h1 := hσfix (σ x.val) h
          have h2 : σ (σ x.val) = x.val := by
            simpa using congr_arg (fun ρ : Equiv.Perm (Fin n) => ρ x.val) hσmul
          rw [h1] at h2
          rwa [h2] at h)⟩
        invFun := fun x => ⟨σ.symm x.val, fun h => x.property (by
          have h1 := hσfix (σ.symm x.val) h
          simp only [Equiv.apply_symm_apply] at h1
          rwa [← h1] at h)⟩
        left_inv := fun x => by ext; simp
        right_inv := fun x => by ext; simp }
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_
      have h1 := congr_arg (fun ρ : Equiv.Perm (Fin n) => ρ i) hσmul
      simpa [τ] using h1
    · refine Equiv.ext fun i => ?_
      by_cases h : i ∈ S
      · simp [extS, h, hσfix i h]
      · simp [extS, τ, h]
  · intro τ _
    congr 1
    symm
    refine Finset.card_bij (fun i hi => ⟨i, fun hS => by
        rw [Equiv.Perm.mem_support] at hi; simp [extS, hS] at hi⟩) ?_ ?_ ?_
    · intro i hi
      rw [Equiv.Perm.mem_support] at hi ⊢
      intro h
      apply hi
      have hnotS : i ∉ S := fun hS => hi (by simp [extS, hS])
      have hval := congr_arg Subtype.val h
      simpa [extS, hnotS] using hval
    · intro i₁ _ i₂ _ h
      exact congr_arg Subtype.val h
    · intro ⟨i, hi⟩ hτ
      refine ⟨i, ?_, rfl⟩
      rw [Equiv.Perm.mem_support] at hτ ⊢
      intro h
      apply hτ
      refine Subtype.ext ?_
      simpa [extS, hi] using h

lemma integral_det_diag_sub_goe (n : ℕ) (w : ℝ) (d : Fin n → ℂ) :
    ∫ x, (Matrix.diagonal (fun i => (1 : ℂ) + d i) -
          (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det
      ∂OMA.S_mo_403309.entryLaw n =
    ∑ S : Finset (Fin n), (∏ i ∈ S, d i) * (Dpoly (n - S.card) w : ℂ) := by
  let v : Fin n × Fin n → ℝ≥0 := fun p => if p.1 = p.2 then 2 else 1
  have hdet : ∀ x : (Fin n × Fin n) → ℝ,
      (Matrix.diagonal (fun i => (1 : ℂ) + d i) -
          (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∏ a : Fin n, ((if σ a = a then (1 : ℂ) + d a else 0) -
          Complex.I * (w : ℂ) * (x (min (σ a) a, max (σ a) a) : ℂ)) := by
    intro x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.map_apply,
      symMat, Matrix.of_apply, smul_eq_mul, mul_assoc]
    congr 1
    split_ifs with h
    · rw [h]
    · rfl
  simp_rw [hdet]
  have hint_perm : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun x : (Fin n × Fin n) → ℝ =>
        (Equiv.Perm.sign σ : ℂ) *
          ∏ a : Fin n, ((if σ a = a then (1 : ℂ) + d a else 0) -
            Complex.I * (w : ℂ) * (x (min (σ a) a, max (σ a) a) : ℂ)))
        (OMA.S_mo_403309.entryLaw n) := by
    intro σ
    refine Integrable.const_mul ?_ _
    have hfib : ∀ x : (Fin n × Fin n) → ℝ,
        (∏ a : Fin n, ((if σ a = a then (1 : ℂ) + d a else 0) -
          Complex.I * (w : ℂ) * (x (min (σ a) a, max (σ a) a) : ℂ))) =
        ∏ p : Fin n × Fin n,
          ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
            ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (x p : ℂ)) := by
      intro x
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun a : Fin n => (min (σ a) a, max (σ a) a))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    simp_rw [hfib]
    unfold OMA.S_mo_403309.entryLaw
    refine Integrable.fintype_prod
      (f := fun (p : Fin n × Fin n) (y : ℝ) =>
        ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
          ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ)))
      fun p => ?_
    let s := Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p)
    have hpoly : ∀ (t : Finset (Fin n)),
        Integrable (fun y : ℝ => ∏ a ∈ t, ((if σ a = a then (1 : ℂ) + d a else 0) -
          Complex.I * (w : ℂ) * (y : ℂ))) (gaussianReal 0 (v p)) := by
      intro t
      have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
          ‖∏ a ∈ t, ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ))‖ ≤
            C * (1 + |y|) ^ t.card := by
        let M : ℝ := 1 + |w| + ∑ a : Fin n, (1 + ‖d a‖)
        have hM : 0 ≤ M := by positivity
        refine ⟨M ^ t.card, pow_nonneg hM _, fun y => ?_⟩
        rw [norm_prod, ← mul_pow]
        calc ∏ a ∈ t, ‖(if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ)‖
            ≤ ∏ _a ∈ t, (M * (1 + |y|)) := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => ?_
              have h1 : ‖(if σ a = a then (1 : ℂ) + d a else 0)‖ ≤ 1 + ‖d a‖ := by
                split_ifs
                · exact (norm_add_le _ _).trans (by simp)
                · simp; positivity
              have h2 : ‖Complex.I * (w : ℂ) * (y : ℂ)‖ = |w| * |y| := by
                simp [Complex.norm_real, Real.norm_eq_abs]
              have h3 : 1 + ‖d a‖ ≤ ∑ b : Fin n, (1 + ‖d b‖) :=
                Finset.single_le_sum (f := fun b : Fin n => 1 + ‖d b‖)
                  (fun b _ => by positivity) (Finset.mem_univ a)
              have hle : 1 + ‖d a‖ + |w| * |y| ≤ M * (1 + |y|) := by
                nlinarith [abs_nonneg w, abs_nonneg y, norm_nonneg (d a)]
              exact (norm_sub_le _ _).trans (by rw [h2]; linarith)
          _ = (M * (1 + |y|)) ^ t.card := Finset.prod_const _
      obtain ⟨C, _, hC⟩ := hbound
      have hint_pow : Integrable (fun y : ℝ => C * (1 + |y|) ^ t.card) (gaussianReal 0 (v p)) := by
        have hexp : ∀ y : ℝ, (1 + |y|) ^ t.card =
            ∑ k ∈ Finset.range (t.card + 1), (t.card.choose k : ℝ) * |y| ^ k := by
          intro y; rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hexp]
        exact (integrable_finsetSum _ fun k _ =>
          (integrable_abs_pow_gaussianReal (v p) k).const_mul _).const_mul C
      exact hint_pow.mono' (by fun_prop : Continuous fun y : ℝ =>
        ∏ a ∈ t, ((if σ a = a then (1 : ℂ) + d a else 0) -
          Complex.I * (w : ℂ) * (y : ℂ))).aestronglyMeasurable (ae_of_all _ hC)
    exact hpoly s
  rw [integral_finsetSum _ fun σ _ => hint_perm σ]
  have hperm_eval : ∀ σ : Equiv.Perm (Fin n),
      (∫ x, (Equiv.Perm.sign σ : ℂ) *
          ∏ a : Fin n, ((if σ a = a then (1 : ℂ) + d a else 0) -
            Complex.I * (w : ℂ) * (x (min (σ a) a, max (σ a) a) : ℂ))
        ∂OMA.S_mo_403309.entryLaw n) =
      if σ * σ = 1 then
        (w : ℂ) ^ σ.support.card * ∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a)
      else 0 := by
    intro σ
    rw [integral_const_mul]
    have hfib : ∀ x : (Fin n × Fin n) → ℝ,
        (∏ a : Fin n, ((if σ a = a then (1 : ℂ) + d a else 0) -
          Complex.I * (w : ℂ) * (x (min (σ a) a, max (σ a) a) : ℂ))) =
        ∏ p : Fin n × Fin n,
          ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
            ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (x p : ℂ)) := by
      intro x
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun a : Fin n => (min (σ a) a, max (σ a) a))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    simp_rw [hfib]
    change (Equiv.Perm.sign σ : ℂ) *
      (∫ x, ∏ p : Fin n × Fin n,
        (∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
          ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (x p : ℂ)))
        ∂Measure.pi fun p => gaussianReal 0 (v p)) = _
    rw [integral_fintype_prod_eq_prod (f := fun (p : Fin n × Fin n) (y : ℝ) =>
      ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
        ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ)))]
    by_cases hinv : σ * σ = 1
    · rw [if_pos hinv]
      have hinv_app : ∀ a : Fin n, σ (σ a) = a := fun a => by
        have := congr_arg (fun ρ : Equiv.Perm (Fin n) => ρ a) hinv
        simpa using this
      have hpair_fib : ∀ p : Fin n × Fin n,
          (∫ y : ℝ,
            ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p),
              ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ))
            ∂gaussianReal 0 (v p)) =
          if p.1 = p.2 ∧ σ p.1 = p.1 then (1 : ℂ) + d p.1
          else if p.1 < p.2 ∧ σ p.1 = p.2 then -((w : ℂ) ^ 2)
          else 1 := by
        intro ⟨i, j⟩
        by_cases h1 : i = j ∧ σ i = i
        · rcases h1 with ⟨rfl, hσi⟩
          rw [if_pos ⟨rfl, hσi⟩]
          have hset : Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = (i, i)) = {i} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_singleton]
            constructor
            · intro ⟨hmin, hmax⟩
              exact le_antisymm (le_trans (le_max_right _ _) hmax.le) (le_trans hmin.ge (min_le_right _ _))
            · rintro rfl; simp [hσi]
          simp_rw [hset, Finset.prod_singleton, if_pos hσi]
          rw [integral_sub (integrable_const _) (((integrable_pow_gaussianReal (v (i, i)) 1).ofReal (𝕜 := ℂ) |>.congr (ae_of_all _ fun y => by simp)).const_mul _)]
          rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_complex_ofReal,
            integral_id_gaussianReal]
          simp
        · rw [if_neg h1]
          by_cases h2 : i < j ∧ σ i = j
          · rcases h2 with ⟨hij, hσi⟩
            have hσj : σ j = i := by rw [← hσi, hinv_app]
            rw [if_pos ⟨hij, hσi⟩]
            have hset : Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = (i, j)) = {i, j} := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ⟨hmin, hmax⟩
                rcases le_total (σ a) a with hle | hle
                · rw [max_eq_right hle] at hmax; exact Or.inr hmax
                · rw [min_eq_right hle] at hmin; exact Or.inl hmin
              · rintro (rfl | rfl)
                · simp [hσi, min_eq_right hij.le, max_eq_left hij.le]
                · simp [hσj, min_eq_left hij.le, max_eq_right hij.le]
            have hne_i : σ i ≠ i := by rw [hσi]; exact ne_of_gt hij
            have hne_j : σ j ≠ j := by rw [hσj]; exact ne_of_lt hij
            simp_rw [hset, Finset.prod_pair (ne_of_lt hij), if_neg hne_i, if_neg hne_j]
            have hvij : v (i, j) = 1 := by simp [v, ne_of_lt hij]
            rw [hvij]
            have hsq : ∀ y : ℝ, ((0 : ℂ) - Complex.I * (w : ℂ) * (y : ℂ)) *
                ((0 : ℂ) - Complex.I * (w : ℂ) * (y : ℂ)) = -((w : ℂ) ^ 2) * (y : ℂ) ^ 2 := by
              intro y
              have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
              linear_combination (w : ℂ) ^ 2 * (y : ℂ) ^ 2 * hI2
            simp_rw [hsq]
            rw [integral_const_mul]
            have hy2 : ∫ y : ℝ, (y : ℂ) ^ 2 ∂gaussianReal 0 1 = 1 := by
              have hr := integral_pow_succ_gaussianReal 1 1
              simp only [Nat.cast_one, NNReal.coe_one, Nat.sub_self, pow_zero,
                integral_const, probReal_univ, smul_eq_mul, mul_one] at hr
              have hcast := congr_arg Complex.ofReal hr
              simpa [← integral_complex_ofReal] using hcast
            rw [hy2, mul_one]
          · rw [if_neg h2]
            have hset : Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = (i, j)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro a _ h
              have ⟨hmin, hmax⟩ := Prod.mk.inj h
              rcases lt_trichotomy (σ a) a with hlt | heq | hgt
              · rw [min_eq_left hlt.le] at hmin
                rw [max_eq_right hlt.le] at hmax
                subst hmin; subst hmax
                exact h2 ⟨hlt, hinv_app a⟩
              · rw [heq, min_self] at hmin
                rw [heq, max_self] at hmax
                subst hmin; subst hmax
                exact h1 ⟨rfl, heq⟩
              · rw [min_eq_right hgt.le] at hmin
                rw [max_eq_left hgt.le] at hmax
                subst hmin; subst hmax
                exact h2 ⟨hgt, rfl⟩
            simp_rw [hset, Finset.prod_empty]
            rw [integral_const, probReal_univ, one_smul]
      simp_rw [hpair_fib]
      let P1 := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2 ∧ σ p.1 = p.1)
      let P2 := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 = p.2)
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact ne_of_lt (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1
      have hprod_split :
          (∏ p : Fin n × Fin n,
            if p.1 = p.2 ∧ σ p.1 = p.1 then (1 : ℂ) + d p.1
            else if p.1 < p.2 ∧ σ p.1 = p.2 then -((w : ℂ) ^ 2)
            else 1) =
          (∏ p ∈ P1, ((1 : ℂ) + d p.1)) * (∏ _p ∈ P2, -((w : ℂ) ^ 2)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (P1 ∪ P2)), Finset.prod_union hdisj]
        · congr 1
          · refine Finset.prod_congr rfl fun p hp => ?_
            rw [if_pos (Finset.mem_filter.mp hp).2]
          · refine Finset.prod_congr rfl fun p hp => ?_
            have hnot1 : ¬(p.1 = p.2 ∧ σ p.1 = p.1) := fun h =>
              ne_of_lt (Finset.mem_filter.mp hp).2.1 h.1
            rw [if_neg hnot1, if_pos (Finset.mem_filter.mp hp).2]
        · intro p _ hp
          simp only [Finset.mem_union, P1, P2, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
          rw [if_neg hp.1, if_neg hp.2]
      rw [hprod_split, Finset.prod_const]
      have hP1 : ∏ p ∈ P1, ((1 : ℂ) + d p.1) =
          ∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a) := by
        refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
        · intro p₁ hp₁ p₂ hp₂ h
          refine Prod.ext h ?_
          rw [← (Finset.mem_filter.mp hp₁).2.1, ← (Finset.mem_filter.mp hp₂).2.1, h]
        · intro a ha
          exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ha).2⟩, rfl⟩
        · intro _ _; rfl
      have hP2_card : 2 * P2.card = σ.support.card := by
        let Slt := σ.support.filter (fun a => a < σ a)
        let Sgt := σ.support.filter (fun a => σ a < a)
        have hP2_Slt : P2.card = Slt.card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hlt, hσp⟩ := (Finset.mem_filter.mp hp).2
            rw [Finset.mem_filter, Equiv.Perm.mem_support]
            exact ⟨by rw [hσp]; exact ne_of_gt hlt, by rwa [hσp]⟩
          · intro p₁ hp₁ p₂ hp₂ h
            refine Prod.ext h ?_
            rw [← (Finset.mem_filter.mp hp₁).2.2, ← (Finset.mem_filter.mp hp₂).2.2, h]
          · intro a ha
            have hlt : a < σ a := (Finset.mem_filter.mp ha).2
            exact ⟨(a, σ a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, rfl⟩, rfl⟩
        have hSlt_Sgt : Slt.card = Sgt.card := by
          refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
          · intro a ha
            have hlt : a < σ a := (Finset.mem_filter.mp ha).2
            rw [Finset.mem_filter, Equiv.Perm.mem_support]
            exact ⟨by rw [hinv_app]; exact ne_of_lt hlt, by rwa [hinv_app]⟩
          · intro a₁ _ a₂ _ h; exact σ.injective h
          · intro a ha
            have hgt : σ a < a := (Finset.mem_filter.mp ha).2
            refine ⟨σ a, ?_, hinv_app a⟩
            rw [Finset.mem_filter, Equiv.Perm.mem_support]
            exact ⟨by rw [hinv_app]; exact ne_of_gt hgt, by rwa [hinv_app]⟩
        have hunion : Slt ∪ Sgt = σ.support := by
          ext a
          simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Equiv.Perm.mem_support]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases lt_trichotomy a (σ a) with h1 | h1 | h1
            · exact Or.inl ⟨h, h1⟩
            · exact absurd h1.symm h
            · exact Or.inr ⟨h, h1⟩
        have hdisjS : Disjoint Slt Sgt := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          exact not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have := Finset.card_union_of_disjoint hdisjS
        rw [hunion] at this
        omega
      have hsign : (Equiv.Perm.sign σ : ℂ) = (-1 : ℂ) ^ P2.card := by
        have hsq : σ ^ 2 = 1 := by rw [pow_two]; exact hinv
        have hs := Equiv.Perm.sign_of_pow_two_eq_one hsq
        have hfix : Fintype.card (Fin n) - Fintype.card (Function.fixedPoints σ) = σ.support.card := by
          rw [σ.card_fixedPoints, σ.sum_cycleType]
          have hle : σ.support.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          omega
        rw [hfix, ← hP2_card, Nat.mul_div_right _ (by norm_num)] at hs
        have hcast : ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((((-1 : ℤˣ) ^ P2.card : ℤˣ) : ℤ) : ℂ) := by
          rw [hs]
        simpa using hcast
      rw [hP1, hsign, ← hP2_card]
      have hneg : (-((w : ℂ) ^ 2)) ^ P2.card = (-1 : ℂ) ^ P2.card * (w : ℂ) ^ (2 * P2.card) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      rw [hneg]
      have hsign_sq : (-1 : ℂ) ^ P2.card * (-1 : ℂ) ^ P2.card = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℂ) ^ P2.card *
            ((∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a)) *
              ((-1 : ℂ) ^ P2.card * (w : ℂ) ^ (2 * P2.card)))
          = ((-1 : ℂ) ^ P2.card * (-1 : ℂ) ^ P2.card) *
            ((w : ℂ) ^ (2 * P2.card) *
              ∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a)) := by ring
        _ = (w : ℂ) ^ (2 * P2.card) *
            ∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a) := by
            rw [hsign_sq, one_mul]
    · rw [if_neg hinv]
      have hex : ∃ a₀ : Fin n, σ (σ a₀) ≠ a₀ := by
        by_contra h
        push Not at h
        apply hinv
        refine Equiv.ext fun a => h a
      obtain ⟨a₀, ha₀⟩ := hex
      have hne : σ a₀ ≠ a₀ := fun h => ha₀ (by rw [h, h])
      let p₀ : Fin n × Fin n := (min (σ a₀) a₀, max (σ a₀) a₀)
      have hfib0 : Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p₀) = {a₀} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₀, Prod.mk.injEq, Finset.mem_singleton]
        constructor
        · intro ⟨hmin, hmax⟩
          have hmem : a = σ a₀ ∨ a = a₀ := by
            rcases le_total (σ a) a with hle | hle
            · rw [max_eq_right hle] at hmax
              rcases le_total (σ a₀) a₀ with hle0 | hle0
              · rw [max_eq_right hle0] at hmax; exact Or.inr hmax
              · rw [max_eq_left hle0] at hmax; exact Or.inl hmax
            · rw [min_eq_right hle] at hmin
              rcases le_total (σ a₀) a₀ with hle0 | hle0
              · rw [min_eq_left hle0] at hmin; exact Or.inl hmin
              · rw [min_eq_right hle0] at hmin; exact Or.inr hmin
          rcases hmem with rfl | rfl
          · exfalso
            have hσmem : σ (σ a₀) = σ a₀ ∨ σ (σ a₀) = a₀ := by
              rcases le_total (σ (σ a₀)) (σ a₀) with hle | hle
              · rw [min_eq_left hle] at hmin
                rcases le_total (σ a₀) a₀ with hle0 | hle0
                · rw [min_eq_left hle0] at hmin; exact Or.inl hmin
                · rw [min_eq_right hle0] at hmin; exact Or.inr hmin
              · rw [max_eq_left hle] at hmax
                rcases le_total (σ a₀) a₀ with hle0 | hle0
                · rw [max_eq_right hle0] at hmax; exact Or.inr hmax
                · rw [max_eq_left hle0] at hmax; exact Or.inl hmax
            rcases hσmem with h1 | h1
            · exact hne (σ.injective h1)
            · exact ha₀ h1
          · rfl
        · rintro rfl; exact ⟨rfl, rfl⟩
      have hzero_fac :
          (∫ y : ℝ,
            ∏ a ∈ Finset.univ.filter (fun a : Fin n => (min (σ a) a, max (σ a) a) = p₀),
              ((if σ a = a then (1 : ℂ) + d a else 0) - Complex.I * (w : ℂ) * (y : ℂ))
            ∂gaussianReal 0 (v p₀)) = 0 := by
        simp_rw [hfib0, Finset.prod_singleton, if_neg hne]
        have hrew : ∀ y : ℝ, (0 : ℂ) - Complex.I * (w : ℂ) * (y : ℂ) =
            -(Complex.I * (w : ℂ)) * (y : ℂ) := fun y => by ring
        simp_rw [hrew]
        rw [integral_const_mul, integral_complex_ofReal, integral_id_gaussianReal]
        simp
      rw [Finset.prod_eq_zero (Finset.mem_univ p₀) hzero_fac, mul_zero]
  simp_rw [hperm_eval]
  have hexp_fix : ∀ σ : Equiv.Perm (Fin n),
      (if σ * σ = 1 then
        (w : ℂ) ^ σ.support.card * ∏ a ∈ Finset.univ.filter (fun a : Fin n => σ a = a), ((1 : ℂ) + d a)
      else 0) =
      ∑ S : Finset (Fin n),
        (∏ i ∈ S, d i) *
          (if σ * σ = 1 ∧ ∀ a ∈ S, σ a = a then (w : ℂ) ^ σ.support.card else 0) := by
    intro σ
    by_cases hinv : σ * σ = 1
    · rw [if_pos hinv, Finset.prod_one_add, Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun a : Fin n => σ a = a)).powerset)]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hfix : ∀ a ∈ S, σ a = a := fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hS ha)).2
        rw [if_pos ⟨hinv, hfix⟩, mul_comm]
      · intro S _ hS
        have hnot : ¬(∀ a ∈ S, σ a = a) := by
          intro h
          apply hS
          rw [Finset.mem_powerset]
          intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h a ha⟩
        simp [hnot]
    · simp [hinv]
  simp_rw [hexp_fix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hreal := involSum_fixing n S w
  have hcast := congr_arg Complex.ofReal hreal
  simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_pow,
    Complex.ofReal_zero] using hcast

lemma rank_matY_mul_transpose_le_two {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    (matY Y * (matY Y)ᵀ).rank ≤ 2 := by
  calc (matY Y * (matY Y)ᵀ).rank
      ≤ (matY Y).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := (matY Y).rank_le_card_width
    _ = 2 := Fintype.card_fin 2

lemma sum_eigs_matY {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    ∑ i : Fin n, (isHermitian_matY_mul_transpose Y).eigenvalues i = trW Y := by
  have h := (isHermitian_matY_mul_transpose Y).trace_eq_sum_eigenvalues
  rw [trace_matY_mul_transpose] at h
  simpa using h.symm

lemma sum_sq_eigs_matY {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    ∑ i : Fin n, ((isHermitian_matY_mul_transpose Y).eigenvalues i) ^ 2 = trW2 Y := by
  let hA := isHermitian_matY_mul_transpose Y
  obtain ⟨hQ1, _, hspec⟩ := spectral_theorem_real hA
  set Q : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hsq : (matY Y * (matY Y)ᵀ) * (matY Y * (matY Y)ᵀ) =
      Q * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * Qᵀ := by
    calc (matY Y * (matY Y)ᵀ) * (matY Y * (matY Y)ᵀ)
        = (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) * (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) := by
          conv_lhs => rw [hspec]
      _ = Q * Matrix.diagonal hA.eigenvalues * (Qᵀ * Q) * Matrix.diagonal hA.eigenvalues * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * Qᵀ := by
          rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i; ring
  rw [← trace_sq_matY_mul_transpose Y, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1,
    Matrix.one_mul, Matrix.trace_diagonal]

lemma sum_card_two_eigs_matY {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      ∏ i ∈ S, (isHermitian_matY_mul_transpose Y).eigenvalues i) = detW Y := by
  set a := (isHermitian_matY_mul_transpose Y).eigenvalues
  have hsum2 : 2 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2), ∏ i ∈ S, a i) =
      (∑ i : Fin n, a i) ^ 2 - ∑ i : Fin n, (a i) ^ 2 := by
    have hpair : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2), ∏ i ∈ S, a i =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
        have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        ext <;> rcases hmem1 with e1 | e1 <;> rcases hmem2 with e2 | e2 <;>
          first | exact e1 | exact e2 | omega
      · intro S hS
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.prod_pair (ne_of_lt hlt)]
    rw [hpair]
    have hexp : (∑ i : Fin n, a i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, a i * a j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, a i * a j =
        ∑ i : Fin n, (a i) ^ 2 +
        2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 := by
      have hterm : ∀ i j : Fin n, a i * a j =
          (if i = j then (a i) ^ 2 else 0) +
          (if i < j then a i * a j else 0) +
          (if j < i then a i * a j else 0) := by
        intro i j
        rcases lt_trichotomy i j with h | rfl | h
        · simp [ne_of_lt h, h, not_lt_of_gt h]
        · simp [sq]
        · simp [ne_of_gt h, not_lt_of_gt h, h]
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then a i * a j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then a i * a j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          split_ifs <;> ring
      calc ∑ i : Fin n, ∑ j : Fin n, a i * a j
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if i = j then (a i) ^ 2 else 0) +
               (if i < j then a i * a j else 0) +
               (if j < i then a i * a j else 0)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then (a i) ^ 2 else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if j < i then a i * a j else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = ∑ i : Fin n, (a i) ^ 2 +
            2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 := by
            rw [hswap]
            have hd : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (a i) ^ 2 else 0) =
                ∑ i : Fin n, (a i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
            rw [hd]; ring
    rw [hexp, hsplit]
    ring
  have h1 : ∑ i : Fin n, a i = trW Y := sum_eigs_matY Y
  have h2 : ∑ i : Fin n, (a i) ^ 2 = trW2 Y := sum_sq_eigs_matY Y
  rw [h1, h2] at hsum2
  unfold trW trW2 at hsum2
  unfold detW
  linarith

lemma prod_eigs_matY_eq_zero_of_card_ge_three {n : ℕ} (Y : (Fin n × Fin 2) → ℝ)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    ∏ i ∈ S, (isHermitian_matY_mul_transpose Y).eigenvalues i = 0 := by
  by_contra hne
  change _ ≠ 0 at hne
  rw [Finset.prod_ne_zero_iff] at hne
  let hA := isHermitian_matY_mul_transpose Y
  have hcard_le : S.card ≤ Fintype.card {i : Fin n // hA.eigenvalues i ≠ 0} := by
    have hcard_S : S.card = Fintype.card S := (Fintype.card_coe S).symm
    rw [hcard_S]
    exact Fintype.card_le_of_injective
      (fun x : S => (⟨x.val, hne x.val x.property⟩ : {i : Fin n // hA.eigenvalues i ≠ 0}))
      (fun x y h => Subtype.ext (Subtype.mk.inj h))
  have hrank : Fintype.card {i : Fin n // hA.eigenvalues i ≠ 0} ≤ 2 := by
    rw [← hA.rank_eq_card_non_zero_eigs]
    exact rank_matY_mul_transpose_le_two Y
  omega

lemma integral_det_add_rank2_goe (n : ℕ) (hn : 1 ≤ n) (w z : ℝ) (Y : (Fin n × Fin 2) → ℝ) :
    ∫ x, (1 + ((w * z : ℝ) : ℂ) • (matY Y * (matY Y)ᵀ).map Complex.ofReal -
          (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det
      ∂OMA.S_mo_403309.entryLaw n =
    ((Dpoly n w + w * z * trW Y * Dpoly (n - 1) w +
      (if 2 ≤ n then (w * z) ^ 2 * detW Y * Dpoly (n - 2) w else 0) : ℝ) : ℂ) := by
  let hA := isHermitian_matY_mul_transpose Y
  obtain ⟨hQ1, hQ2, hspec⟩ := spectral_theorem_real hA
  set Q : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hQC2 : QC * QCᵀ = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hQ2
    rw [hmap_mul, Matrix.transpose_map, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one] at h
    exact h
  have hAC : (matY Y * (matY Y)ᵀ).map Complex.ofReal =
      QC * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * QCᵀ := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hspec
    rw [hmap_mul, hmap_mul, Matrix.transpose_map, Matrix.diagonal_map Complex.ofReal_zero] at h
    exact h
  have hconj : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (1 + ((w * z : ℝ) : ℂ) • (matY Y * (matY Y)ᵀ).map Complex.ofReal -
          (Complex.I * (w : ℂ)) • X.map Complex.ofReal).det =
      (Matrix.diagonal (fun i => (1 : ℂ) + ((w * z : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) -
          (Complex.I * (w : ℂ)) • (Qᵀ * X * Q).map Complex.ofReal).det := by
    intro X
    have hQXC : (Qᵀ * X * Q).map Complex.ofReal = QCᵀ * X.map Complex.ofReal * QC := by
      rw [hmap_mul, hmap_mul, Matrix.transpose_map]
    have hQC1 : QCᵀ * QC = 1 := mul_eq_one_comm.mp hQC2
    have hmat : (1 : Matrix (Fin n) (Fin n) ℂ) +
          ((w * z : ℝ) : ℂ) • (matY Y * (matY Y)ᵀ).map Complex.ofReal -
          (Complex.I * (w : ℂ)) • X.map Complex.ofReal =
        QC * (Matrix.diagonal (fun i => (1 : ℂ) + ((w * z : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) -
          (Complex.I * (w : ℂ)) • (Qᵀ * X * Q).map Complex.ofReal) * QCᵀ := by
      rw [hAC, hQXC]
      have hdiag : Matrix.diagonal (fun i => (1 : ℂ) + ((w * z : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) =
          (1 : Matrix (Fin n) (Fin n) ℂ) +
            ((w * z : ℝ) : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQC2]
      have hsmul1 : QC * (((w * z : ℝ) : ℂ) • Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)) * QCᵀ =
          ((w * z : ℝ) : ℂ) • (QC * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * QCᵀ) := by
        rw [mul_smul_comm, smul_mul_assoc]
      have hsmul2 : QC * ((Complex.I * (w : ℂ)) • (QCᵀ * X.map Complex.ofReal * QC)) * QCᵀ =
          (Complex.I * (w : ℂ)) • X.map Complex.ofReal := by
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        calc QC * (QCᵀ * X.map Complex.ofReal * QC) * QCᵀ
            = (QC * QCᵀ) * X.map Complex.ofReal * (QC * QCᵀ) := by simp only [Matrix.mul_assoc]
          _ = X.map Complex.ofReal := by rw [hQC2, Matrix.one_mul, Matrix.mul_one]
      rw [hsmul1, hsmul2]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQC2, Matrix.det_one, one_mul]
  simp_rw [hconj]
  have hcont : Continuous fun M : (Fin n × Fin n) → ℝ =>
      (Matrix.diagonal (fun i => (1 : ℂ) + ((w * z : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) -
        (Complex.I * (w : ℂ)) • (Matrix.of fun i j => M (i, j)).map Complex.ofReal).det := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul]
    fun_prop
  rw [integral_goe_conj Q hQ1 (fun X =>
    (Matrix.diagonal (fun i => (1 : ℂ) + ((w * z : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) -
      (Complex.I * (w : ℂ)) • X.map Complex.ofReal).det) hcont]
  rw [integral_det_diag_sub_goe]
  let a := hA.eigenvalues
  have hsum_split :
      (∑ S : Finset (Fin n),
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0),
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) := by
    have hge3 : ∀ S : Finset (Fin n), 3 ≤ S.card →
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ) = 0 := by
      intro S hS
      have ha0 : ∏ i ∈ S, (a i : ℂ) = 0 := by
        rw [← Complex.ofReal_prod]
        exact_mod_cast prod_eigs_matY_eq_zero_of_card_ge_three Y hS
      rw [Finset.prod_mul_distrib, ha0, mul_zero, zero_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))]
    have hext : (∑ k ∈ Finset.range (n + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) =
        ∑ k ∈ Finset.range 3,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ) := by
      by_cases h3 : 3 ≤ n + 1
      · symm
        refine Finset.sum_subset (Finset.range_mono h3) fun k _ hk => ?_
        have hk3 : 3 ≤ k := by rw [Finset.mem_range] at hk; omega
        refine Finset.sum_eq_zero fun S hS => hge3 S (by rw [(Finset.mem_filter.mp hS).2]; exact hk3)
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        have hkn : n < k := by rw [Finset.mem_range] at hk; omega
        refine Finset.sum_eq_zero fun S hS => ?_
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        have heq := (Finset.mem_filter.mp hS).2
        omega
    rw [hext, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum_split]
  have h0 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0),
      (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) = (Dpoly n w : ℂ) := by
    have hset : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hset, Finset.sum_singleton]; simp
  have h1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
      (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) =
      ((w * z * trW Y * Dpoly (n - 1) w : ℝ) : ℂ) := by
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
        (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) =
        ∑ i : Fin n, ((w * z : ℝ) : ℂ) * (a i : ℂ) * (Dpoly (n - 1) w : ℂ) := by
      symm
      refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩
      · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
      · intro S hS
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro i _; simp
    rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_eigs_matY Y]
    push_cast; ring
  have h2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ)) =
      ((if 2 ≤ n then (w * z) ^ 2 * detW Y * Dpoly (n - 2) w else 0 : ℝ) : ℂ) := by
    by_cases h2n : 2 ≤ n
    · rw [if_pos h2n]
      have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          (∏ i ∈ S, ((w * z : ℝ) : ℂ) * (a i : ℂ)) * (Dpoly (n - S.card) w : ℂ) =
          (((w * z : ℝ) : ℂ) ^ 2 * (Dpoly (n - 2) w : ℂ)) * (∏ i ∈ S, (a i : ℂ)) := by
        intro S hS
        have hSc : S.card = 2 := (Finset.mem_filter.mp hS).2
        rw [Finset.prod_mul_distrib, Finset.prod_const, hSc]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hcast : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          ∏ i ∈ S, (a i : ℂ)) = (detW Y : ℂ) := by
        simp_rw [← Complex.ofReal_prod]
        rw [← Complex.ofReal_sum, sum_card_two_eigs_matY Y]
      rw [hcast]
      push_cast; ring
    · rw [if_neg h2n, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S.card = 2 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
  rw [h0, h1, h2]
  push_cast; ring

/-! ### Section 5: Step 2c — Exact F_N(w, z) and Pointwise G_N(z) Identity -/

noncomputable def I0 (n : ℕ) (z : ℝ) : ℝ :=
  ∫ Y, Real.exp (-(z ^ 2 / 4 * trW2 Y)) ∂stdGaussN2 n

noncomputable def I1 (n : ℕ) (z : ℝ) : ℝ :=
  ∫ Y, trW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)) ∂stdGaussN2 n

noncomputable def I2 (n : ℕ) (z : ℝ) : ℝ :=
  ∫ Y, detW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)) ∂stdGaussN2 n

noncomputable def F_ratio (n : ℕ) (w z : ℝ) : ℂ :=
  ∫ x, (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
        ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det)⁻¹
    ∂OMA.S_mo_403309.entryLaw n

lemma trW_le_one_add_sum_sq {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    trW Y ≤ 1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2 := by
  have hsum : ∑ p : Fin n × Fin 2, (Y p) ^ 2 = trW Y := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib]
    rfl
  linarith

lemma abs_detW_le {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    |detW Y| ≤ (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 2 := by
  have hw00 : 0 ≤ w00 Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw11 : 0 ≤ w11 Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (w01 Y) ^ 2 ≤ w00 Y * w11 Y := by
    simpa [w01, w00, w11] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => Y (i, 0)) (fun i : Fin n => Y (i, 1))
  have hdet_nn : 0 ≤ detW Y := sub_nonneg.mpr hcs
  have hdet_le : detW Y ≤ (trW Y) ^ 2 := by
    unfold detW trW
    nlinarith [sq_nonneg (w01 Y)]
  rw [abs_of_nonneg hdet_nn]
  have htr_nn : 0 ≤ trW Y := add_nonneg hw00 hw11
  exact hdet_le.trans (pow_le_pow_left₀ htr_nn (trW_le_one_add_sum_sq Y) 2)

lemma trW2_le {n : ℕ} (Y : (Fin n × Fin 2) → ℝ) :
    trW2 Y ≤ (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 2 := by
  have hw00 : 0 ≤ w00 Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw11 : 0 ≤ w11 Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (w01 Y) ^ 2 ≤ w00 Y * w11 Y := by
    simpa [w01, w00, w11] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => Y (i, 0)) (fun i : Fin n => Y (i, 1))
  have hle : trW2 Y ≤ (trW Y) ^ 2 := by
    unfold trW2 trW
    nlinarith
  have htr_nn : 0 ≤ trW Y := add_nonneg hw00 hw11
  exact hle.trans (pow_le_pow_left₀ htr_nn (trW_le_one_add_sum_sq Y) 2)

lemma integrable_det_one_sub_goe (n : ℕ) (w : ℝ) :
    Integrable (fun x : (Fin n × Fin n) → ℝ =>
      ‖(1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det‖)
      (OMA.S_mo_403309.entryLaw n) := by
  let v : Fin n × Fin n → ℝ≥0 := fun p => if p.1 = p.2 then 2 else 1
  have hcont : Continuous fun x : (Fin n × Fin n) → ℝ =>
      ‖(1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det‖ := by
    refine Continuous.norm ?_
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      symMat, Matrix.of_apply, smul_eq_mul]
    fun_prop
  have hbound : ∀ x : (Fin n × Fin n) → ℝ,
      ‖(1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det‖ ≤
        (n.factorial : ℝ) * (1 + |w|) ^ n * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ n := by
    intro x
    rw [Matrix.det_apply]
    have hsum_le : ‖∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i : Fin n, (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal) (σ i) i‖ ≤
        ∑ σ : Equiv.Perm (Fin n),
          (1 + |w|) ^ n * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      simp only [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
      have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, ← mul_pow]
      calc ∏ i : Fin n, ‖(1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal) (σ i) i‖
          ≤ ∏ _i : Fin n, ((1 + |w|) * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2)) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
            simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              symMat, Matrix.of_apply, smul_eq_mul]
            have h1 : ‖(if σ i = i then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
            have h2 : ‖Complex.I * (w : ℂ) * (x (min (σ i) i, max (σ i) i) : ℂ)‖ =
                |w| * |x (min (σ i) i, max (σ i) i)| := by
              simp [Complex.norm_real, Real.norm_eq_abs]
            have hx_le : |x (min (σ i) i, max (σ i) i)| ≤ 1 + ∑ p : Fin n × Fin n, (x p) ^ 2 := by
              have hsq_le : (x (min (σ i) i, max (σ i) i)) ^ 2 ≤ ∑ p : Fin n × Fin n, (x p) ^ 2 :=
                Finset.single_le_sum (f := fun p : Fin n × Fin n => (x p) ^ 2)
                  (fun p _ => sq_nonneg _) (Finset.mem_univ _)
              have habs : |x (min (σ i) i, max (σ i) i)| ≤ 1 + (x (min (σ i) i, max (σ i) i)) ^ 2 := by
                nlinarith [sq_abs (x (min (σ i) i, max (σ i) i)), sq_nonneg (|x (min (σ i) i, max (σ i) i)| - 1)]
              linarith
            have hsum_nn : 0 ≤ ∑ p : Fin n × Fin n, (x p) ^ 2 :=
              Finset.sum_nonneg fun p _ => sq_nonneg _
            exact (norm_sub_le _ _).trans (by
              rw [h2]; nlinarith [abs_nonneg w])
        _ = ((1 + |w|) * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2)) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hint := ((integrable_one_add_sum_sq_pow v n).const_mul ((n.factorial : ℝ) * (1 + |w|) ^ n))
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbound x

theorem F_ratio_eq (n : ℕ) (hn : 1 ≤ n) (w z : ℝ) :
    F_ratio n w z =
      ((Dpoly n w * I0 n z +
        w * z * Dpoly (n - 1) w * I1 n z +
        (if 2 ≤ n then (w * z) ^ 2 * Dpoly (n - 2) w * I2 n z else 0) : ℝ) : ℂ) := by
  unfold F_ratio
  have hstep1 : ∀ x : (Fin n × Fin n) → ℝ,
      (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
        ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det)⁻¹ =
      ∫ Y, (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
        Complex.exp (Complex.I * (z : ℂ) / 2 *
          ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ)) ∂stdGaussN2 n := by
    intro x
    rw [inv_det_eq_integral_stdGaussN2 (isHermitian_symMat x) z, ← integral_const_mul]
  simp_rw [hstep1]
  have hint_prod : Integrable (Function.uncurry fun (x : (Fin n × Fin n) → ℝ) (Y : (Fin n × Fin 2) → ℝ) =>
      (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
        Complex.exp (Complex.I * (z : ℂ) / 2 *
          ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ)))
      ((OMA.S_mo_403309.entryLaw n).prod (stdGaussN2 n)) := by
    have hcont : Continuous (Function.uncurry fun (x : (Fin n × Fin n) → ℝ) (Y : (Fin n × Fin 2) → ℝ) =>
        (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
          Complex.exp (Complex.I * (z : ℂ) / 2 *
            ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ))) := by
      refine Continuous.mul ?_ ?_
      · have hdet : Continuous fun x : (Fin n × Fin n) → ℝ =>
            (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det := by
          simp only [Matrix.det_apply]
          refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
          refine continuous_finsetProd _ fun i _ => ?_
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
            symMat, Matrix.of_apply, smul_eq_mul]
          fun_prop
        exact hdet.comp continuous_fst
      · have htr : Continuous fun p : ((Fin n × Fin n) → ℝ) × ((Fin n × Fin 2) → ℝ) =>
            (symMat p.1 * (matY p.2 * (matY p.2)ᵀ)).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symMat, matY, Matrix.of_apply,
            Matrix.transpose_apply]
          fun_prop
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp htr))
    have hdom : Integrable (fun p : ((Fin n × Fin n) → ℝ) × ((Fin n × Fin 2) → ℝ) =>
        ‖(1 - (Complex.I * (w : ℂ)) • (symMat p.1).map Complex.ofReal).det‖ * (1 : ℝ))
        ((OMA.S_mo_403309.entryLaw n).prod (stdGaussN2 n)) :=
      (integrable_det_one_sub_goe n w).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨x, Y⟩ => ?_)
    simp only [Function.uncurry_apply_pair, mul_one, norm_mul]
    have hnorm : ‖Complex.exp (Complex.I * (z : ℂ) / 2 *
        ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ))‖ = 1 := by
      have : Complex.I * (z : ℂ) / 2 * ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ) =
          ((z / 2 * (symMat x * (matY Y * (matY Y)ᵀ)).trace : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ Y : (Fin n × Fin 2) → ℝ,
      (∫ x, (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
          Complex.exp (Complex.I * (z : ℂ) / 2 *
            ((symMat x * (matY Y * (matY Y)ᵀ)).trace : ℂ))
        ∂OMA.S_mo_403309.entryLaw n) =
      (((Dpoly n w * Real.exp (-(z ^ 2 / 4 * trW2 Y)) +
        w * z * Dpoly (n - 1) w * (trW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y))) +
        (if 2 ≤ n then (w * z) ^ 2 * Dpoly (n - 2) w * (detW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y))) else 0) : ℝ) : ℂ)) := by
    intro Y
    rw [integral_det_mul_cexp_goe n w z (matY Y * (matY Y)ᵀ) (isSymm_matY_mul_transpose Y)]
    rw [trace_sq_matY_mul_transpose Y, integral_det_add_rank2_goe n hn w z Y]
    have hexp : Complex.exp (-((z : ℂ) ^ 2 / 4 * (trW2 Y : ℂ))) =
        (Real.exp (-(z ^ 2 / 4 * trW2 Y)) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hexp, ← Complex.ofReal_mul]
    congr 1
    split_ifs <;> ring
  simp_rw [hinner]
  rw [integral_complex_ofReal]
  congr 1
  have hexp_le_one : ∀ Y : (Fin n × Fin 2) → ℝ, Real.exp (-(z ^ 2 / 4 * trW2 Y)) ≤ 1 := by
    intro Y
    rw [Real.exp_le_one_iff]
    have := trW2_nonneg Y
    nlinarith [sq_nonneg z]
  have hint0 : Integrable (fun Y : (Fin n × Fin 2) → ℝ => Real.exp (-(z ^ 2 / 4 * trW2 Y)))
      (stdGaussN2 n) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun Y => ?_)
    · have hcont : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y := by
        unfold trW2 w00 w11 w01; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul hcont).neg).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_le_one Y
  have hint1 : Integrable (fun Y : (Fin n × Fin 2) → ℝ => trW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)))
      (stdGaussN2 n) := by
    refine (integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) 1).mono' ?_
      (ae_of_all _ fun Y => ?_)
    · have hcont1 : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW Y := by
        unfold trW w00 w11; fun_prop
      have hcont2 : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y := by
        unfold trW2 w00 w11 w01; fun_prop
      exact (hcont1.mul (Real.continuous_exp.comp (continuous_const.mul hcont2).neg)).aestronglyMeasurable
    · have htr_nn : 0 ≤ trW Y := add_nonneg
        (Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg htr_nn (Real.exp_pos _).le), pow_one]
      calc trW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y))
          ≤ trW Y * 1 := mul_le_mul_of_nonneg_left (hexp_le_one Y) htr_nn
        _ ≤ 1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2 := by rw [mul_one]; exact trW_le_one_add_sum_sq Y
  have hint2 : Integrable (fun Y : (Fin n × Fin 2) → ℝ => detW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)))
      (stdGaussN2 n) := by
    refine (integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) 2).mono' ?_
      (ae_of_all _ fun Y => ?_)
    · have hcont1 : Continuous fun Y : (Fin n × Fin 2) → ℝ => detW Y := by
        unfold detW w00 w11 w01; fun_prop
      have hcont2 : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y := by
        unfold trW2 w00 w11 w01; fun_prop
      exact (hcont1.mul (Real.continuous_exp.comp (continuous_const.mul hcont2).neg)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |detW Y| * Real.exp (-(z ^ 2 / 4 * trW2 Y))
          ≤ |detW Y| * 1 := mul_le_mul_of_nonneg_left (hexp_le_one Y) (abs_nonneg _)
        _ ≤ (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 2 := by rw [mul_one]; exact abs_detW_le Y
  by_cases h2n : 2 ≤ n
  · simp only [h2n, ↓reduceIte]
    have hint01 : Integrable (fun Y : (Fin n × Fin 2) → ℝ =>
        Dpoly n w * Real.exp (-(z ^ 2 / 4 * trW2 Y)) +
          w * z * Dpoly (n - 1) w * (trW Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)))) (stdGaussN2 n) :=
      (hint0.const_mul _).add (hint1.const_mul _)
    rw [integral_add hint01 (hint2.const_mul _),
        integral_add (hint0.const_mul _) (hint1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  · simp only [h2n, ↓reduceIte, add_zero]
    rw [integral_add (hint0.const_mul _) (hint1.const_mul _),
        integral_const_mul, integral_const_mul]
    rfl

lemma trace_inv_one_sub_eq_sum_eigs {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (z : ℝ) (m : ℕ) :
    (((Complex.I • X.map Complex.ofReal) ^ m) *
      ((1 - (Complex.I * (z : ℂ)) • X.map Complex.ofReal)⁻¹) ^ (m + 1)).trace =
    ∑ j : Fin n, (Complex.I * (hX.eigenvalues j : ℂ)) ^ m *
      (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues j : ℂ)) ^ (m + 1))⁻¹ := by
  obtain ⟨hQ1, hQ2, hspec⟩ := spectral_theorem_real hX
  set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
  have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hQC2 : QC * QCᵀ = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hQ2
    rw [hmap_mul, Matrix.transpose_map, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one] at h
    exact h
  have hQC1 : QCᵀ * QC = 1 := mul_eq_one_comm.mp hQC2
  have hXC : X.map Complex.ofReal =
      QC * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * QCᵀ := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hspec
    rw [hmap_mul, hmap_mul, Matrix.transpose_map, Matrix.diagonal_map Complex.ofReal_zero] at h
    exact h
  have hconj_pow : ∀ (d : Fin n → ℂ) (k : ℕ),
      (QC * Matrix.diagonal d * QCᵀ) ^ k = QC * Matrix.diagonal (fun i => (d i) ^ k) * QCᵀ := by
    intro d k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h1 : Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [h1, Matrix.mul_one, hQC2]
    | succ k ih =>
      rw [pow_succ, ih]
      calc QC * Matrix.diagonal (fun i => d i ^ k) * QCᵀ * (QC * Matrix.diagonal d * QCᵀ)
          = QC * Matrix.diagonal (fun i => d i ^ k) * (QCᵀ * QC) * Matrix.diagonal d * QCᵀ := by
            simp only [Matrix.mul_assoc]
        _ = QC * (Matrix.diagonal (fun i => d i ^ k) * Matrix.diagonal d) * QCᵀ := by
            rw [hQC1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = QC * Matrix.diagonal (fun i => d i ^ (k + 1)) * QCᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [← pow_succ]
  have hIX : Complex.I • X.map Complex.ofReal =
      QC * Matrix.diagonal (fun i => Complex.I * (hX.eigenvalues i : ℂ)) * QCᵀ := by
    rw [hXC, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  have hM : (1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • X.map Complex.ofReal =
      QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ := by
    rw [hXC]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = QC * (1 : Matrix (Fin n) (Fin n) ℂ) * QCᵀ := by
      rw [Matrix.mul_one, hQC2]
    conv_lhs => rw [h1]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  have hMinv : ((1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • X.map Complex.ofReal)⁻¹ =
      QC * Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ := by
    have hmul_one :
        ((1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • X.map Complex.ofReal) *
        (QC * Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ) = 1 := by
      rw [hM]
      calc QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ *
            (QC * Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ)
          = QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) *
            (QCᵀ * QC) *
            Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ := by
            simp only [Matrix.mul_assoc]
        _ = QC * (Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹)) * QCᵀ := by
            rw [hQC1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = QC * 1 * QCᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i : Fin n =>
                ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) *
                  ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]
              congr 1; ext i
              have hne : (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ) ≠ 0 := by
                have := one_sub_I_mul_ne_zero (z * hX.eigenvalues i)
                simpa [Complex.ofReal_mul, mul_assoc] using this
              exact mul_inv_cancel₀ hne
            rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hQC2]
    exact Matrix.inv_eq_right_inv hmul_one
  rw [hIX, hMinv, hconj_pow, hconj_pow]
  calc (QC * Matrix.diagonal (fun i => (Complex.I * (hX.eigenvalues i : ℂ)) ^ m) * QCᵀ *
        (QC * Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1)) * QCᵀ)).trace
      = (QC * (Matrix.diagonal (fun i => (Complex.I * (hX.eigenvalues i : ℂ)) ^ m) *
          Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1))) * QCᵀ).trace := by
        simp only [Matrix.mul_assoc]
        have h : QCᵀ * (QC * (Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1)) * QCᵀ)) =
            Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1)) * QCᵀ := by
          rw [← Matrix.mul_assoc, hQC1, Matrix.one_mul]
        rw [h]
    _ = (QCᵀ * (QC * (Matrix.diagonal (fun i => (Complex.I * (hX.eigenvalues i : ℂ)) ^ m) *
          Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1))))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (Matrix.diagonal (fun i => (Complex.I * (hX.eigenvalues i : ℂ)) ^ m) *
          Matrix.diagonal (fun i => (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) ^ (m + 1))).trace := by
        rw [← Matrix.mul_assoc, hQC1, Matrix.one_mul]
    _ = ∑ j : Fin n, (Complex.I * (hX.eigenvalues j : ℂ)) ^ m *
          (((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues j : ℂ)) ^ (m + 1))⁻¹ := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun j _ => by rw [inv_pow]

noncomputable def G_lhs (n : ℕ) (z : ℝ) : ℂ :=
  ∫ x, ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹).trace
    ∂OMA.S_mo_403309.entryLaw n

lemma sum_sq_eigs_symMat_le {n : ℕ} (x : (Fin n × Fin n) → ℝ) :
    ∑ j : Fin n, ((isHermitian_symMat x).eigenvalues j) ^ 2 ≤
      2 * ∑ p : Fin n × Fin n, (x p) ^ 2 := by
  let hX := isHermitian_symMat x
  obtain ⟨hQ1, _, hspec⟩ := spectral_theorem_real hX
  set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have htr : ∑ j : Fin n, (hX.eigenvalues j) ^ 2 = (symMat x * symMat x).trace := by
    have hsq : symMat x * symMat x = Q * Matrix.diagonal (fun i => (hX.eigenvalues i) ^ 2) * Qᵀ := by
      calc symMat x * symMat x
          = (Q * Matrix.diagonal hX.eigenvalues * Qᵀ) * (Q * Matrix.diagonal hX.eigenvalues * Qᵀ) := by
            conv_lhs => rw [hspec]
        _ = Q * (Matrix.diagonal hX.eigenvalues * Matrix.diagonal hX.eigenvalues) * Qᵀ := by
            simp only [Matrix.mul_assoc]
            have : Qᵀ * (Q * (Matrix.diagonal hX.eigenvalues * Qᵀ)) = Matrix.diagonal hX.eigenvalues * Qᵀ := by
              rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
            rw [this]
        _ = Q * Matrix.diagonal (fun i => (hX.eigenvalues i) ^ 2) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symMat, Matrix.of_apply]
  have hterm : ∀ i j : Fin n, x (min i j, max i j) * x (min j i, max j i) =
      (if i = j then (x (i, i)) ^ 2 else 0) +
      (if i < j then (x (i, j)) ^ 2 else 0) +
      (if j < i then (x (j, i)) ^ 2 else 0) := by
    intro i j
    rw [min_comm j i, max_comm j i, ← sq]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [ne_of_lt h, h, not_lt_of_gt h, min_eq_left h.le, max_eq_right h.le]
    · simp
    · simp [ne_of_gt h, not_lt_of_gt h, h, min_eq_right h.le, max_eq_left h.le]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, x (min i j, max i j) * x (min j i, max j i) =
      ∑ i : Fin n, (x (i, i)) ^ 2 +
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then (x (i, j)) ^ 2 else 0 := by
    calc ∑ i : Fin n, ∑ j : Fin n, x (min i j, max i j) * x (min j i, max j i)
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then (x (i, i)) ^ 2 else 0) +
             (if i < j then (x (i, j)) ^ 2 else 0) +
             (if j < i then (x (j, i)) ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then (x (i, i)) ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then (x (i, j)) ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then (x (j, i)) ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = _ := by
          have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then (x (j, i)) ^ 2 else 0) =
              ∑ i : Fin n, ∑ j : Fin n, (if i < j then (x (i, j)) ^ 2 else 0) := by
            rw [Finset.sum_comm]
          have hd : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (x (i, i)) ^ 2 else 0) =
              ∑ i : Fin n, (x (i, i)) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
          rw [hswap, hd]; ring
  rw [hsum, Fintype.sum_prod_type]
  have h1 : ∑ i : Fin n, (x (i, i)) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (x (i, j)) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j : Fin n => (x (i, j)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then (x (i, j)) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (x (i, j)) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact le_rfl
      · positivity
  have h3 : ∑ i : Fin n, (x (i, i)) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then (x (i, j)) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (x (i, j)) ^ 2 := by
    have hcomb : ∀ i : Fin n, (x (i, i)) ^ 2 +
        ∑ j : Fin n, (if i < j then (x (i, j)) ^ 2 else 0) ≤
        ∑ j : Fin n, (x (i, j)) ^ 2 := by
      intro i
      have heq : (x (i, i)) ^ 2 = ∑ j : Fin n, if j = i then (x (i, j)) ^ 2 else 0 := by simp
      rw [heq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [ne_of_gt h, h]
      · simp
      · simp [ne_of_lt h, not_lt_of_gt h]; positivity
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hcomb i
  linarith

lemma abs_eig_symMat_le {n : ℕ} (x : (Fin n × Fin n) → ℝ) (j : Fin n) :
    |(isHermitian_symMat x).eigenvalues j| ≤ 2 * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) := by
  have hsq : ((isHermitian_symMat x).eigenvalues j) ^ 2 ≤
      ∑ k : Fin n, ((isHermitian_symMat x).eigenvalues k) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin n => ((isHermitian_symMat x).eigenvalues k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hle := hsq.trans (sum_sq_eigs_symMat_le x)
  have habs : |(isHermitian_symMat x).eigenvalues j| ≤
      1 + ((isHermitian_symMat x).eigenvalues j) ^ 2 := by
    nlinarith [sq_abs ((isHermitian_symMat x).eigenvalues j),
      sq_nonneg (|(isHermitian_symMat x).eigenvalues j| - 1)]
  linarith

lemma continuous_det_one_sub_goe (n : ℕ) (w : ℝ) :
    Continuous fun x : (Fin n × Fin n) → ℝ =>
      (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det := by
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    symMat, Matrix.of_apply, smul_eq_mul]
  fun_prop

lemma continuous_inv_one_sub_goe (n : ℕ) (z : ℝ) :
    Continuous fun x : (Fin n × Fin n) → ℝ =>
      ((1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹ := by
  apply continuous_matrix
  intro i j
  have hinv_entry : ∀ x : (Fin n × Fin n) → ℝ,
      (((1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹) i j =
      ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det)⁻¹ *
        ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).adjugate i j) := by
    intro x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp_rw [hinv_entry]
  refine ((continuous_det_one_sub_goe n z).inv₀ fun x =>
    det_one_sub_smul_ofReal_ne_zero (isHermitian_symMat x) z).mul ?_
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun k _ => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact continuous_const
  · simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      symMat, Matrix.of_apply, smul_eq_mul]
    fun_prop

theorem G_eq (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    G_lhs n z =
      (((n : ℝ) * Dpoly (n - 1) z * I0 n z +
        (if 2 ≤ n then ((n - 1 : ℕ) : ℝ) * z ^ 2 * Dpoly (n - 2) z * I1 n z else 0) +
        (if 3 ≤ n then ((n - 2 : ℕ) : ℝ) * z ^ 4 * Dpoly (n - 3) z * I2 n z else 0) : ℝ) : ℂ) := by
  let v : Fin n × Fin n → ℝ≥0 := fun p => if p.1 = p.2 then 2 else 1
  have hF_zz : F_ratio n z z = 1 := by
    unfold F_ratio
    have h1 : ∀ x : (Fin n × Fin n) → ℝ,
        (1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det *
          ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det)⁻¹ = 1 := fun x =>
      mul_inv_cancel₀ (det_one_sub_smul_ofReal_ne_zero (isHermitian_symMat x) z)
    simp_rw [h1]
    simp
  let ratio : ℝ → ((Fin n × Fin n) → ℝ) → ℂ := fun w x =>
    (1 - (Complex.I * (w : ℂ)) • (symMat x).map Complex.ofReal).det *
      ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal).det)⁻¹
  let ratioDeriv : ℝ → ((Fin n × Fin n) → ℝ) → ℂ := fun w x =>
    ∑ j : Fin n,
      ((-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
        ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) *
      ∏ k ∈ Finset.univ.erase j,
        (((1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹)
  have hratio_eq : ∀ w x, ratio w x =
      ∏ j : Fin n,
        (((1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) := by
    intro w x
    simp only [ratio, det_one_sub_smul_ofReal_eq_prod (isHermitian_symMat x),
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hratio_deriv : ∀ x w, HasDerivAt (fun t : ℝ => ratio t x) (ratioDeriv w x) w := by
    intro x w
    have hfun : (fun t : ℝ => ratio t x) = fun t : ℝ =>
        ∏ j : Fin n,
          (((1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) :=
      funext fun t => hratio_eq t x
    rw [hfun]
    have hfac : ∀ j : Fin n, HasDerivAt
        (fun t : ℝ =>
          ((1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹)
        ((-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) w := by
      intro j
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 w := by
        simpa using (hasDerivAt_id w).ofReal_comp
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))
          (-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) w := by
        have h := ((hid.const_mul Complex.I).mul_const ((isHermitian_symMat x).eigenvalues j : ℂ)).const_sub 1
        exact h.congr_deriv (by ring)
      exact h1.mul_const _
    have hprod := HasDerivAt.finsetProd (u := Finset.univ) fun j _ => hfac j
    have hfun_prod : (∏ j : Fin n, fun t : ℝ =>
        ((1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) =
        fun t : ℝ => ∏ j : Fin n,
          (((1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) :=
      funext fun t => Finset.prod_apply t _ _
    rw [← hfun_prod]
    exact hprod.congr_deriv (Finset.sum_congr rfl fun j _ => by simp only [smul_eq_mul]; ring)
  have hratioDeriv_z : ∀ x, ratioDeriv z x =
      -((Complex.I • (symMat x).map Complex.ofReal) *
        (1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹).trace := by
    intro x
    have hprod1 : ∀ j : Fin n,
        ∏ k ∈ Finset.univ.erase j,
          (((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹) = 1 := by
      intro j
      refine Finset.prod_eq_one fun k _ => mul_inv_cancel₀ ?_
      have := one_sub_I_mul_ne_zero (z * (isHermitian_symMat x).eigenvalues k)
      simpa [Complex.ofReal_mul, mul_assoc] using this
    have hsum : ratioDeriv z x =
        -∑ j : Fin n, (Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹ := by
      simp only [ratioDeriv, hprod1, mul_one, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    congr 1
    let hX := isHermitian_symMat x
    obtain ⟨hQ1, hQ2, hspec⟩ := spectral_theorem_real hX
    set Q : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
    have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
      intro A B; ext i j
      simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have hQC2 : QC * QCᵀ = 1 := by
      have h := congr_arg (Matrix.map · Complex.ofReal) hQ2
      rw [hmap_mul, Matrix.transpose_map, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one] at h
      exact h
    have hQC1 : QCᵀ * QC = 1 := mul_eq_one_comm.mp hQC2
    have hXC : (symMat x).map Complex.ofReal =
        QC * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * QCᵀ := by
      have h := congr_arg (Matrix.map · Complex.ofReal) hspec
      rw [hmap_mul, hmap_mul, Matrix.transpose_map, Matrix.diagonal_map Complex.ofReal_zero] at h
      exact h
    have hIX : Complex.I • (symMat x).map Complex.ofReal =
        QC * Matrix.diagonal (fun i => Complex.I * (hX.eigenvalues i : ℂ)) * QCᵀ := by
      rw [hXC, ← smul_mul_assoc, ← mul_smul_comm]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    have hM : (1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal =
        QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ := by
      rw [hXC]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = QC * (1 : Matrix (Fin n) (Fin n) ℂ) * QCᵀ := by
        rw [Matrix.mul_one, hQC2]
      conv_lhs => rw [h1]
      rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    have hMinv : ((1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹ =
        QC * Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ := by
      apply Matrix.inv_eq_right_inv
      rw [hM]
      calc QC * Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) * QCᵀ *
            (QC * Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ)
          = QC * (Matrix.diagonal (fun i => (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹)) * QCᵀ := by
            simp only [Matrix.mul_assoc]
            have : QCᵀ * (QC * (Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ)) =
                Matrix.diagonal (fun i => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) * QCᵀ := by
              rw [← Matrix.mul_assoc, hQC1, Matrix.one_mul]
            rw [this]
        _ = QC * 1 * QCᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i : Fin n =>
                ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ)) *
                  ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]
              congr 1; ext i
              have hne : (1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ) ≠ 0 := by
                have := one_sub_I_mul_ne_zero (z * hX.eigenvalues i)
                simpa [Complex.ofReal_mul, mul_assoc] using this
              exact mul_inv_cancel₀ hne
            rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hQC2]
    rw [hIX, hMinv]
    symm
    let D1 := Matrix.diagonal (fun i : Fin n => Complex.I * (hX.eigenvalues i : ℂ))
    let D2 := Matrix.diagonal (fun i : Fin n => ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues i : ℂ))⁻¹)
    calc (QC * D1 * QCᵀ * (QC * D2 * QCᵀ)).trace
        = (QC * (D1 * D2) * QCᵀ).trace := by
          simp only [Matrix.mul_assoc]
          have : QCᵀ * (QC * (D2 * QCᵀ)) = D2 * QCᵀ := by rw [← Matrix.mul_assoc, hQC1, Matrix.one_mul]
          rw [this]
      _ = (QCᵀ * (QC * (D1 * D2))).trace := Matrix.trace_mul_comm _ _
      _ = (D1 * D2).trace := by rw [← Matrix.mul_assoc, hQC1, Matrix.one_mul]
      _ = ∑ j : Fin n, (Complex.I * (hX.eigenvalues j : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * (hX.eigenvalues j : ℂ))⁻¹ := by
          simp only [D1, D2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hcont_ratio : ∀ w : ℝ, Continuous fun x : (Fin n × Fin n) → ℝ => ratio w x := fun w =>
    (continuous_det_one_sub_goe n w).mul
      ((continuous_det_one_sub_goe n z).inv₀ fun x => det_one_sub_smul_ofReal_ne_zero (isHermitian_symMat x) z)
  have hcont_inv_mat := continuous_inv_one_sub_goe n z
  have hcont_deriv_z : Continuous fun x : (Fin n × Fin n) → ℝ => ratioDeriv z x := by
    simp_rw [hratioDeriv_z]
    refine Continuous.neg ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    refine Continuous.mul ?_ ?_
    · simp only [Matrix.smul_apply, Matrix.map_apply, symMat, Matrix.of_apply, smul_eq_mul]
      fun_prop
    · exact (continuous_apply i).comp ((continuous_apply k).comp hcont_inv_mat)
  have hbound_deriv : ∀ x : (Fin n × Fin n) → ℝ, ∀ w ∈ Metric.ball z 1,
      ‖ratioDeriv w x‖ ≤
        (n : ℝ) * (2 * (1 + |z| + 1)) ^ n * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ n := by
    intro x w hw
    have hw_abs : |w| ≤ |z| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hw
      linarith [(abs_sub_abs_le_abs_sub w z).trans hw.le]
    let S : ℝ := 1 + ∑ p : Fin n × Fin n, (x p) ^ 2
    have hS_ge : 1 ≤ S := by
      have : 0 ≤ ∑ p : Fin n × Fin n, (x p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
      linarith
    have hC_ge : 1 ≤ 2 * (1 + |z| + 1) := by linarith [abs_nonneg z]
    have hfac_le : ∀ k : Fin n,
        ‖((1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹‖ ≤
        2 * (1 + |z| + 1) * S := by
      intro k
      rw [norm_mul, norm_inv]
      have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)‖ := by
        have := one_le_norm_one_sub_I_mul (z * (isHermitian_symMat x).eigenvalues k)
        simpa [Complex.ofReal_mul, mul_assoc] using this
      have hinv_le : (‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hden
      have hnum : ‖(1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)‖ ≤
          2 * (1 + |z| + 1) * S := by
        have h1 : ‖(1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)‖ ≤
            1 + |w| * |(isHermitian_symMat x).eigenvalues k| := by
          refine (norm_sub_le _ _).trans ?_
          simp [Complex.norm_real, Real.norm_eq_abs]
        have heig := abs_eig_symMat_le x k
        have h2 : |w| * |(isHermitian_symMat x).eigenvalues k| ≤ (|z| + 1) * (2 * S) :=
          mul_le_mul hw_abs heig (abs_nonneg _) (by positivity)
        nlinarith [abs_nonneg z]
      exact (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)).trans (by rw [mul_one]; exact hnum)
    have hder_le : ∀ j : Fin n,
        ‖(-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
          ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹‖ ≤
        2 * (1 + |z| + 1) * S := by
      intro j
      rw [norm_mul, norm_inv]
      have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ := by
        have := one_le_norm_one_sub_I_mul (z * (isHermitian_symMat x).eigenvalues j)
        simpa [Complex.ofReal_mul, mul_assoc] using this
      have hinv_le : (‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hden
      have hnum : ‖-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ ≤ 2 * (1 + |z| + 1) * S := by
        have h1 : ‖-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ =
            |(isHermitian_symMat x).eigenvalues j| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
        rw [h1]
        have heig := abs_eig_symMat_le x j
        nlinarith [abs_nonneg z]
      exact (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)).trans (by rw [mul_one]; exact hnum)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin n,
          ‖((-Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ))⁻¹) *
            ∏ k ∈ Finset.univ.erase j,
              (((1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
                ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹)‖
        ≤ ∑ _j : Fin n, (2 * (1 + |z| + 1) * S) ^ n := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_prod]
          have hprod_le : ∏ k ∈ Finset.univ.erase j,
              ‖((1 : ℂ) - Complex.I * (w : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
                ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹‖ ≤
              (2 * (1 + |z| + 1) * S) ^ (n - 1) := by
            calc ∏ k ∈ Finset.univ.erase j, _
                ≤ ∏ _k ∈ Finset.univ.erase j, (2 * (1 + |z| + 1) * S) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hfac_le k
              _ = (2 * (1 + |z| + 1) * S) ^ (Finset.univ.erase j).card := Finset.prod_const _
              _ = (2 * (1 + |z| + 1) * S) ^ (n - 1) := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have hpow : (2 * (1 + |z| + 1) * S) * (2 * (1 + |z| + 1) * S) ^ (n - 1) =
              (2 * (1 + |z| + 1) * S) ^ n := by
            have hn_eq : n = (n - 1) + 1 := by omega
            conv_rhs => rw [hn_eq, pow_succ']
          rw [← hpow]
          exact mul_le_mul (hder_le j) hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (n : ℝ) * (2 * (1 + |z| + 1)) ^ n * S ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_assoc]
  have hL_deriv : HasDerivAt (fun w : ℝ => F_ratio n w z)
      (∫ x, ratioDeriv z x ∂OMA.S_mo_403309.entryLaw n) z := by
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := OMA.S_mo_403309.entryLaw n)
      (F := ratio) (F' := ratioDeriv)
      (bound := fun x => (n : ℝ) * (2 * (1 + |z| + 1)) ^ n * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ n)
      (s := Metric.ball z 1) (x₀ := z) (Metric.ball_mem_nhds z one_pos)
      (Filter.Eventually.of_forall fun w => (hcont_ratio w).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).mono' (hcont_ratio z).aestronglyMeasurable (ae_of_all _ fun x => by
        have h1 : ratio z x = 1 :=
          mul_inv_cancel₀ (det_one_sub_smul_ofReal_ne_zero (isHermitian_symMat x) z)
        rw [h1, norm_one]))
      hcont_deriv_z.aestronglyMeasurable
      (ae_of_all _ hbound_deriv)
      ((integrable_one_add_sum_sq_pow v n).const_mul _)
      (ae_of_all _ fun x w _ => hratio_deriv x w)
    exact hdom.2
  have hR_deriv_real : HasDerivAt
      (fun w : ℝ => Dpoly n w * I0 n z + w * z * Dpoly (n - 1) w * I1 n z +
        (if 2 ≤ n then (w * z) ^ 2 * Dpoly (n - 2) w * I2 n z else 0))
      (deriv (Dpoly n) z * I0 n z +
        (z * Dpoly (n - 1) z + z ^ 2 * deriv (Dpoly (n - 1)) z) * I1 n z +
        (if 2 ≤ n then (2 * z ^ 3 * Dpoly (n - 2) z + z ^ 4 * deriv (Dpoly (n - 2)) z) * I2 n z else 0)) z := by
    have hD0 : HasDerivAt (Dpoly n) (deriv (Dpoly n) z) z := by
      have h := hasDerivAt_Dpoly n z
      rw [h.deriv]; exact h
    have hD1 : HasDerivAt (Dpoly (n - 1)) (deriv (Dpoly (n - 1)) z) z := by
      have h := hasDerivAt_Dpoly (n - 1) z
      rw [h.deriv]; exact h
    have hD2 : HasDerivAt (Dpoly (n - 2)) (deriv (Dpoly (n - 2)) z) z := by
      have h := hasDerivAt_Dpoly (n - 2) z
      rw [h.deriv]; exact h
    have ht0 : HasDerivAt (fun w : ℝ => Dpoly n w * I0 n z) (deriv (Dpoly n) z * I0 n z) z :=
      hD0.mul_const (I0 n z)
    have ht1 : HasDerivAt (fun w : ℝ => w * z * Dpoly (n - 1) w * I1 n z)
        ((z * Dpoly (n - 1) z + z ^ 2 * deriv (Dpoly (n - 1)) z) * I1 n z) z := by
      have hwz : HasDerivAt (fun w : ℝ => w * z) z z := by
        simpa using (hasDerivAt_id z).mul_const z
      have h := ((hwz.fun_mul hD1).mul_const (I1 n z))
      exact h.congr_deriv (by ring)
    have ht2 : HasDerivAt (fun w : ℝ => if 2 ≤ n then (w * z) ^ 2 * Dpoly (n - 2) w * I2 n z else 0)
        (if 2 ≤ n then (2 * z ^ 3 * Dpoly (n - 2) z + z ^ 4 * deriv (Dpoly (n - 2)) z) * I2 n z else 0) z := by
      by_cases h2n : 2 ≤ n
      · simp only [h2n, ↓reduceIte]
        have hwz2 : HasDerivAt (fun w : ℝ => (w * z) ^ 2) (2 * z ^ 3) z := by
          have hwz : HasDerivAt (fun w : ℝ => w * z) z z := by
            simpa using (hasDerivAt_id z).mul_const z
          have h := hwz.fun_mul hwz
          simpa [pow_two] using h.congr_deriv (by ring)
        have h := (hwz2.fun_mul hD2).mul_const (I2 n z)
        exact h.congr_deriv (by ring)
      · simp only [h2n, ↓reduceIte]
        exact hasDerivAt_const z 0
    exact (ht0.add ht1).add ht2
  have hR_deriv : HasDerivAt (fun w : ℝ => F_ratio n w z)
      (((deriv (Dpoly n) z * I0 n z +
        (z * Dpoly (n - 1) z + z ^ 2 * deriv (Dpoly (n - 1)) z) * I1 n z +
        (if 2 ≤ n then (2 * z ^ 3 * Dpoly (n - 2) z + z ^ 4 * deriv (Dpoly (n - 2)) z) * I2 n z else 0) : ℝ) : ℂ)) z := by
    have hfun : (fun w : ℝ => F_ratio n w z) =
        fun w : ℝ => ((Dpoly n w * I0 n z + w * z * Dpoly (n - 1) w * I1 n z +
          (if 2 ≤ n then (w * z) ^ 2 * Dpoly (n - 2) w * I2 n z else 0) : ℝ) : ℂ) :=
      funext fun w => F_ratio_eq n hn w z
    rw [hfun]
    exact hR_deriv_real.ofReal_comp
  have hderiv_eq : (∫ x, ratioDeriv z x ∂OMA.S_mo_403309.entryLaw n) =
      (((deriv (Dpoly n) z * I0 n z +
        (z * Dpoly (n - 1) z + z ^ 2 * deriv (Dpoly (n - 1)) z) * I1 n z +
        (if 2 ≤ n then (2 * z ^ 3 * Dpoly (n - 2) z + z ^ 4 * deriv (Dpoly (n - 2)) z) * I2 n z else 0) : ℝ) : ℂ)) :=
    hL_deriv.unique hR_deriv
  have hint_deriv : Integrable (ratioDeriv z) (OMA.S_mo_403309.entryLaw n) :=
    ((integrable_one_add_sum_sq_pow v n).const_mul _).mono' hcont_deriv_z.aestronglyMeasurable
      (ae_of_all _ fun x => hbound_deriv x z (Metric.mem_ball_self one_pos))
  have hG_from_F : G_lhs n z = (n : ℂ) * F_ratio n z z - (z : ℂ) * ∫ x, ratioDeriv z x ∂OMA.S_mo_403309.entryLaw n := by
    rw [hF_zz, mul_one, ← integral_const_mul]
    have hconst : (n : ℂ) = ∫ _x : (Fin n × Fin n) → ℝ, (n : ℂ) ∂OMA.S_mo_403309.entryLaw n := by
      simp
    conv_rhs => rw [hconst]
    rw [← integral_sub (integrable_const (n : ℂ)) (hint_deriv.const_mul (z : ℂ))]
    unfold G_lhs
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have htr0 := trace_inv_one_sub_eq_sum_eigs (isHermitian_symMat x) z 0
    simp only [zero_add, pow_zero, one_mul, pow_one] at htr0
    dsimp only
    rw [htr0]
    have hprod1 : ∀ j : Fin n,
        ∏ k ∈ Finset.univ.erase j,
          (((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ)) *
            ((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues k : ℂ))⁻¹) = 1 := by
      intro j
      refine Finset.prod_eq_one fun k _ => mul_inv_cancel₀ ?_
      have := one_sub_I_mul_ne_zero (z * (isHermitian_symMat x).eigenvalues k)
      simpa [Complex.ofReal_mul, mul_assoc] using this
    simp only [ratioDeriv, hprod1, mul_one]
    have hn_sum : (n : ℂ) = ∑ _j : Fin n, (1 : ℂ) := by simp
    rw [hn_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ) ≠ 0 := by
      have := one_sub_I_mul_ne_zero (z * (isHermitian_symMat x).eigenvalues j)
      simpa [Complex.ofReal_mul, mul_assoc] using this
    field_simp
    ring
  rw [hG_from_F, F_ratio_eq n hn z z, hderiv_eq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have hE0 := Dpoly_euler n hn z
  by_cases h2n : 2 ≤ n
  · have hE1 := Dpoly_euler (n - 1) (by omega) z
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n - 1 + 1 = n := by omega
      have h : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    by_cases h3n : 3 ≤ n
    · have hE2 := Dpoly_euler (n - 2) (by omega) z
      have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        have : n - 2 + 2 = n := by omega
        have h : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast this
        linarith
      simp only [h2n, h3n, ↓reduceIte]
      have hsub1 : n - 1 - 1 = n - 2 := by omega
      have hsub2 : n - 2 - 1 = n - 3 := by omega
      rw [hsub1] at hE1
      rw [hsub2] at hE2
      rw [hcast1] at hE1 ⊢
      rw [hcast2] at hE2 ⊢
      linear_combination I0 n z * hE0 + (z ^ 2 * I1 n z) * hE1 + (z ^ 4 * I2 n z) * hE2
    · have hn2 : n = 2 := by omega
      subst hn2
      simp only [Nat.reduceLeDiff, ↓reduceIte, show ¬(3 ≤ 2) by omega]
      have hD0_val : Dpoly 0 z = 1 := Dpoly_zero z
      have hD0_der : deriv (Dpoly 0) z = 0 := by
        have h : Dpoly 0 = fun _ => 1 := funext Dpoly_zero
        rw [h, deriv_const]
      rw [hD0_val, hD0_der]
      have hsub1 : (2 : ℕ) - 1 - 1 = 0 := rfl
      rw [hsub1, Dpoly_zero] at hE1
      simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one] at hE0 hE1 ⊢
      linear_combination I0 2 z * hE0 + (z ^ 2 * I1 2 z) * hE1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [show ¬(2 ≤ 1) by omega, show ¬(3 ≤ 1) by omega, ↓reduceIte, add_zero, Nat.sub_self,
      Nat.cast_one, one_mul, Dpoly_zero]
    have hD1_val : Dpoly 1 z = 1 := Dpoly_one z
    have hD1_der : deriv (Dpoly 1) z = 0 := by
      have h : Dpoly 1 = fun _ => 1 := funext Dpoly_one
      rw [h, deriv_const]
    have hD0_der : deriv (Dpoly 0) z = 0 := by
      have h : Dpoly 0 = fun _ => 1 := funext Dpoly_zero
      rw [h, deriv_const]
    rw [hD1_val, hD1_der, hD0_der]
    ring

/-! ### Section 6: Step 3 — Dominated Iterated Derivatives at 0 and Master Bridge Theorem -/

noncomputable def G_deriv_integrand (n m : ℕ) (z : ℝ) (x : (Fin n × Fin n) → ℝ) : ℂ :=
  (m.factorial : ℂ) *
    (((Complex.I • (symMat x).map Complex.ofReal) ^ m) *
      ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹) ^ (m + 1)).trace

lemma continuous_G_deriv_integrand (n m : ℕ) (z : ℝ) :
    Continuous (G_deriv_integrand n m z) := by
  unfold G_deriv_integrand
  have h1 : Continuous fun x : (Fin n × Fin n) → ℝ =>
      Complex.I • (symMat x).map Complex.ofReal := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.smul_apply, Matrix.map_apply, symMat, Matrix.of_apply, smul_eq_mul]
    fun_prop
  have h2 : Continuous fun x : (Fin n × Fin n) → ℝ =>
      ((Complex.I • (symMat x).map Complex.ofReal) ^ m) *
        ((1 - (Complex.I * (z : ℂ)) • (symMat x).map Complex.ofReal)⁻¹) ^ (m + 1) :=
    (h1.pow m).mul ((continuous_inv_one_sub_goe n z).pow (m + 1))
  refine continuous_const.mul ?_
  simp only [Matrix.trace, Matrix.diag]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp h2)

lemma G_deriv_integrand_eq_sum_eigs (n m : ℕ) (z : ℝ) (x : (Fin n × Fin n) → ℝ) :
    G_deriv_integrand n m z x =
      ∑ j : Fin n, (m.factorial : ℂ) *
        (Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ m *
          (((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ (m + 1))⁻¹ := by
  unfold G_deriv_integrand
  rw [trace_inv_one_sub_eq_sum_eigs (isHermitian_symMat x) z m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma norm_G_deriv_integrand_le (n m : ℕ) (z : ℝ) (x : (Fin n × Fin n) → ℝ) :
    ‖G_deriv_integrand n m z x‖ ≤
      (m.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ m * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ m := by
  rw [G_deriv_integrand_eq_sum_eigs]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin n,
        ‖(m.factorial : ℂ) *
          (Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ m *
            (((1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ (m + 1))⁻¹‖
      ≤ ∑ _j : Fin n,
        (m.factorial : ℝ) * (2 * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2)) ^ m := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ := by
          have := one_le_norm_one_sub_I_mul (z * (isHermitian_symMat x).eigenvalues j)
          simpa [Complex.ofReal_mul, mul_assoc] using this
        have hinv : (‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ ^ (m + 1))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hden)
        have heig : |(isHermitian_symMat x).eigenvalues j| ^ m ≤
            (2 * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2)) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_eig_symMat_le x j) m
        calc (m.factorial : ℝ) * |(isHermitian_symMat x).eigenvalues j| ^ m *
              (‖(1 : ℂ) - Complex.I * (z : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)‖ ^ (m + 1))⁻¹
            ≤ (m.factorial : ℝ) * |(isHermitian_symMat x).eigenvalues j| ^ m * 1 :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ ≤ (m.factorial : ℝ) * (2 * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2)) ^ m := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left heig (by positivity)
    _ = (m.factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ m * (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
        ring

lemma hasDerivAt_G_deriv_integrand (n m : ℕ) (x : (Fin n × Fin n) → ℝ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => G_deriv_integrand n m t x) (G_deriv_integrand n (m + 1) z x) z := by
  have hfun : (fun t : ℝ => G_deriv_integrand n m t x) =
      fun t : ℝ => ∑ j : Fin n, (m.factorial : ℂ) *
        (Complex.I * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ m *
          (((1 : ℂ) - Complex.I * (t : ℂ) * ((isHermitian_symMat x).eigenvalues j : ℂ)) ^ (m + 1))⁻¹ :=
    funext fun t => G_deriv_integrand_eq_sum_eigs n m t x
  rw [hfun, G_deriv_integrand_eq_sum_eigs]
  refine HasDerivAt.fun_sum fun j _ => ?_
  set lam : ℝ := (isHermitian_symMat x).eigenvalues j
  set u : ℂ := (1 : ℂ) - Complex.I * (z : ℂ) * (lam : ℂ)
  have hu_ne : u ≠ 0 := by
    have := one_sub_I_mul_ne_zero (z * lam)
    simpa [u, Complex.ofReal_mul, mul_assoc] using this
  have hu : HasDerivAt (fun t : ℝ => (1 : ℂ) - Complex.I * (t : ℂ) * (lam : ℂ))
      (-Complex.I * (lam : ℂ)) z := by
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 z := by simpa using (hasDerivAt_id z).ofReal_comp
    have h := ((hid.const_mul Complex.I).mul_const (lam : ℂ)).const_sub 1
    exact h.congr_deriv (by ring)
  have hpow : HasDerivAt (fun t : ℝ => ((1 : ℂ) - Complex.I * (t : ℂ) * (lam : ℂ)) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * u ^ m * (-Complex.I * (lam : ℂ))) z := by
    have h := hu.fun_pow (m + 1)
    simpa only [Nat.add_sub_cancel, u] using h
  have hinv := (hpow.fun_inv (pow_ne_zero (m + 1) hu_ne)).const_mul
    ((m.factorial : ℂ) * (Complex.I * (lam : ℂ)) ^ m)
  refine hinv.congr_deriv ?_
  have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ m
  have hpow_eq : (u ^ (m + 1)) ^ 2 = u ^ m * u ^ (m + 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hum : u ^ m ≠ 0 := pow_ne_zero m hu_ne
  have hum2 : u ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hu_ne
  change (m.factorial : ℂ) * (Complex.I * (lam : ℂ)) ^ m *
      (-(((m + 1 : ℕ) : ℂ) * u ^ m * (-Complex.I * (lam : ℂ))) / (u ^ (m + 1)) ^ 2) =
    ((m + 1).factorial : ℂ) * (Complex.I * (lam : ℂ)) ^ (m + 1) * (u ^ (m + 2))⁻¹
  rw [hfac, hpow_eq]
  field_simp
  ring

lemma iteratedDeriv_G_lhs (n m : ℕ) :
    ∀ z : ℝ, iteratedDeriv m (G_lhs n) z =
      ∫ x, G_deriv_integrand n m z x ∂OMA.S_mo_403309.entryLaw n := by
  let v : Fin n × Fin n → ℝ≥0 := fun p => if p.1 = p.2 then 2 else 1
  induction m with
  | zero =>
    intro z
    simp only [iteratedDeriv_zero, G_lhs, G_deriv_integrand, Nat.factorial_zero, Nat.cast_one,
      one_mul, pow_zero, zero_add, pow_one]
  | succ m ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (G_lhs n) = fun t : ℝ =>
        ∫ x, G_deriv_integrand n m t x ∂OMA.S_mo_403309.entryLaw n := funext ih
    rw [hfun]
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := OMA.S_mo_403309.entryLaw n)
      (F := G_deriv_integrand n m) (F' := G_deriv_integrand n (m + 1))
      (bound := fun x =>
        ((m + 1).factorial : ℝ) * (n : ℝ) * (2 : ℝ) ^ (m + 1) *
          (1 + ∑ p : Fin n × Fin n, (x p) ^ 2) ^ (m + 1))
      (s := Set.univ) (x₀ := z) Filter.univ_mem
      (Filter.Eventually.of_forall fun t => (continuous_G_deriv_integrand n m t).aestronglyMeasurable)
      (((integrable_one_add_sum_sq_pow v m).const_mul _).mono'
        (continuous_G_deriv_integrand n m z).aestronglyMeasurable
        (ae_of_all _ fun x => norm_G_deriv_integrand_le n m z x))
      (continuous_G_deriv_integrand n (m + 1) z).aestronglyMeasurable
      (ae_of_all _ fun x t _ => norm_G_deriv_integrand_le n (m + 1) t x)
      ((integrable_one_add_sum_sq_pow v (m + 1)).const_mul _)
      (ae_of_all _ fun x t _ => hasDerivAt_G_deriv_integrand n m x t)
    exact hdom.2.deriv

lemma iteratedDeriv_G_lhs_zero (n r : ℕ) :
    iteratedDeriv (2 * r) (G_lhs n) 0 =
      ((((2 * r).factorial : ℝ) * (-1 : ℝ) ^ r * OMA.S_mo_403309.moment n r : ℝ) : ℂ) := by
  rw [iteratedDeriv_G_lhs]
  have hval : ∀ x : (Fin n × Fin n) → ℝ,
      G_deriv_integrand n (2 * r) 0 x =
        (((2 * r).factorial : ℝ) * (-1 : ℝ) ^ r : ℂ) *
          (((symMat x ^ (2 * r)).trace : ℝ) : ℂ) := by
    intro x
    unfold G_deriv_integrand
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, inv_one, one_pow, Matrix.mul_one]
    have hsmul : (Complex.I • (symMat x).map Complex.ofReal) ^ (2 * r) =
        ((-1 : ℂ) ^ r) • ((symMat x).map Complex.ofReal) ^ (2 * r) := by
      rw [smul_pow, pow_mul, Complex.I_sq]
    have hpow_map : ∀ k : ℕ, ((symMat x).map Complex.ofReal) ^ k = (symMat x ^ k).map Complex.ofReal := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero]
        exact (Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one).symm
      | succ k ihk =>
        rw [pow_succ, pow_succ, ihk]
        ext i j
        simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hsmul, hpow_map, Matrix.trace_smul, smul_eq_mul]
    have htr_map : ((symMat x ^ (2 * r)).map Complex.ofReal).trace = (((symMat x ^ (2 * r)).trace : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Complex.ofReal_sum]
    rw [htr_map]
    push_cast
    ring
  simp_rw [hval]
  rw [integral_const_mul, integral_complex_ofReal]
  unfold OMA.S_mo_403309.moment symMat
  push_cast
  ring

lemma iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (hf : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f))
    (m : ℕ) : ∀ z : ℝ, iteratedDeriv m (fun t : ℝ => (f t : ℂ)) z = ((iteratedDeriv m f z : ℝ) : ℂ) := by
  induction m with
  | zero => intro z; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro z
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℝ => (f t : ℂ)) = fun t : ℝ => ((iteratedDeriv m f t : ℝ) : ℂ) :=
      funext ih
    rw [hfun]
    exact ((hf m z).hasDerivAt.ofReal_comp).deriv

def qCoeff : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | m + 1, i, j =>
      ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) -
        if 1 ≤ i ∧ 1 ≤ j then 2 * qCoeff m (i - 1) (j - 1) else 0

lemma qCoeff_eq_zero_of_gt : ∀ m i j : ℕ, m < i ∨ m < j → qCoeff m i j = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j h
    unfold qCoeff
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    rw [if_neg hne]
  | succ m ih =>
    intro i j h
    unfold qCoeff
    have h1 : qCoeff m i (j + 1) = 0 := ih i (j + 1) (by omega)
    rw [h1, mul_zero, zero_sub]
    split_ifs with hge
    · have h2 : qCoeff m (i - 1) (j - 1) = 0 := ih (i - 1) (j - 1) (by omega)
      rw [h2, mul_zero, neg_zero]
    · rw [neg_zero]

def Qpoly (m : ℕ) (c z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), qCoeff m i j * c ^ i * z ^ j

lemma Qpoly_zero (c z : ℝ) : Qpoly 0 c z = 1 := by
  simp [Qpoly, qCoeff]

lemma hasDerivAt_Qpoly_mul_exp (m : ℕ) (c z : ℝ) :
    HasDerivAt (fun t : ℝ => Qpoly m c t * Real.exp (-c * t ^ 2))
      (Qpoly (m + 1) c z * Real.exp (-c * z ^ 2)) z := by
  have hQ_deriv : HasDerivAt (fun t : ℝ => Qpoly m c t)
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        qCoeff m i j * c ^ i * ((j : ℝ) * z ^ (j - 1))) z := by
    unfold Qpoly
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_pow j z).const_mul (qCoeff m i j * c ^ i)
  have hexp_deriv : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
      ((-2 * c * z) * Real.exp (-c * z ^ 2)) z := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      have h := (hasDerivAt_id z).fun_mul (hasDerivAt_id z)
      simpa [pow_two, two_mul] using h
    have h1 := (hsq.const_mul (-c)).congr_deriv (by ring : -c * (2 * z) = -2 * c * z)
    have h2 := h1.exp
    rw [mul_comm] at h2
    exact h2
  have hmul := hQ_deriv.fun_mul hexp_deriv
  refine hmul.congr_deriv ?_
  have hstep : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      qCoeff m i j * c ^ i * ((j : ℝ) * z ^ (j - 1))) - 2 * c * z * Qpoly m c z = Qpoly (m + 1) c z := by
    have hpart1 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        qCoeff m i j * c ^ i * ((j : ℝ) * z ^ (j - 1))) =
        ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2),
          ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) * c ^ i * z ^ j := by
      have hinner : ∀ i : ℕ,
          (∑ j ∈ Finset.range (m + 1), qCoeff m i j * c ^ i * ((j : ℝ) * z ^ (j - 1))) =
          ∑ j ∈ Finset.range (m + 2), ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) * c ^ i * z ^ j := by
        intro i
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        calc ∑ x ∈ Finset.range m, qCoeff m i (x + 1) * c ^ i * (((x + 1 : ℕ) : ℝ) * z ^ x)
            = ∑ x ∈ Finset.range m, ((x + 1 : ℕ) : ℝ) * qCoeff m i (x + 1) * c ^ i * z ^ x :=
              Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ j ∈ Finset.range (m + 2), ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) * c ^ i * z ^ j :=
              Finset.sum_subset
                (f := fun j => ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) * c ^ i * z ^ j)
                (Finset.range_mono (by omega : m ≤ m + 2)) fun j _ hj => by
                  have hlt : m < j + 1 := by rw [Finset.mem_range] at hj; omega
                  rw [qCoeff_eq_zero_of_gt m i (j + 1) (Or.inr hlt), mul_zero, zero_mul, zero_mul]
      simp_rw [hinner]
      exact Finset.sum_subset
        (f := fun i => ∑ j ∈ Finset.range (m + 2), ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) * c ^ i * z ^ j)
        (Finset.range_mono (by omega : m + 1 ≤ m + 2)) fun i _ hi => by
        have hlt : m < i := by rw [Finset.mem_range] at hi; omega
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [qCoeff_eq_zero_of_gt m i (j + 1) (Or.inl hlt), mul_zero, zero_mul, zero_mul]
    have hpart2 : 2 * c * z * Qpoly m c z =
        ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2),
          (if 1 ≤ i ∧ 1 ≤ j then 2 * qCoeff m (i - 1) (j - 1) else 0) * c ^ i * z ^ j := by
      unfold Qpoly
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, and_false, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ, pow_succ]
      ring
    rw [hpart1, hpart2, ← Finset.sum_sub_distrib]
    unfold Qpoly
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq : qCoeff (m + 1) i j = ((j + 1 : ℕ) : ℝ) * qCoeff m i (j + 1) -
        if 1 ≤ i ∧ 1 ≤ j then 2 * qCoeff m (i - 1) (j - 1) else 0 := rfl
    rw [hq]
    ring
  linear_combination Real.exp (-c * z ^ 2) * hstep

lemma iteratedDeriv_exp_neg_mul_sq_eq_Qpoly (m : ℕ) (c : ℝ) :
    ∀ z : ℝ, iteratedDeriv m (fun t : ℝ => Real.exp (-c * t ^ 2)) z =
      Qpoly m c z * Real.exp (-c * z ^ 2) := by
  induction m with
  | zero => intro z; simp [iteratedDeriv_zero, Qpoly_zero]
  | succ m ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℝ => Real.exp (-c * t ^ 2)) =
        fun t : ℝ => Qpoly m c t * Real.exp (-c * t ^ 2) := funext ih
    rw [hfun]
    exact (hasDerivAt_Qpoly_mul_exp m c z).deriv

lemma iteratedDeriv_exp_neg_mul_sq_zero_recurrence (c : ℝ) (m : ℕ) :
    iteratedDeriv (m + 2) (fun t : ℝ => Real.exp (-c * t ^ 2)) 0 =
      ((m + 1 : ℕ) : ℝ) * (-2 * c) * iteratedDeriv m (fun t : ℝ => Real.exp (-c * t ^ 2)) 0 := by
  have hderiv : deriv (fun t : ℝ => Real.exp (-c * t ^ 2)) =
      fun t : ℝ => ((-2 * c) * t) * Real.exp (-c * t ^ 2) := by
    ext t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
      simpa [pow_two, two_mul] using h
    have h1 := (hsq.const_mul (-c)).congr_deriv (by ring : -c * (2 * t) = (-2 * c) * t)
    have h2 := h1.exp
    rw [mul_comm] at h2
    exact h2.deriv
  have hs1 : ContDiffAt ℝ (m + 1) (fun t : ℝ => (-2 * c) * t) 0 := by fun_prop
  have hs2 : ContDiffAt ℝ (m + 1) (fun t : ℝ => Real.exp (-c * t ^ 2)) 0 := by fun_prop
  rw [iteratedDeriv_succ', hderiv]
  change iteratedDeriv (m + 1)
    ((fun t : ℝ => (-2 * c) * t) * (fun t : ℝ => Real.exp (-c * t ^ 2))) 0 = _
  rw [iteratedDeriv_mul hs1 hs2]
  have hlin : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => (-2 * c) * t) 0 =
      if j = 1 then -2 * c else 0 := by
    intro j
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    split_ifs <;> ring
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, hlin, ↓reduceIte, Nat.add_sub_cancel]
  · intro j _ hj1
    rw [hlin j, if_neg hj1, mul_zero, zero_mul]
  · intro h1; exact absurd (Finset.mem_range.mpr (Nat.lt_add_of_pos_left (Nat.succ_pos m))) h1

lemma iteratedDeriv_exp_neg_mul_sq_zero_even (c : ℝ) (k : ℕ) :
    iteratedDeriv (2 * k) (fun t : ℝ => Real.exp (-c * t ^ 2)) 0 =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) * (c ^ k / (k.factorial : ℝ)) := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, iteratedDeriv_exp_neg_mul_sq_zero_recurrence c (2 * k), ih]
    have hfac2 : ((2 * k + 2).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) := by
      have h := Nat.factorial_succ (2 * k + 1)
      rw [Nat.factorial_succ (2 * k)] at h
      exact_mod_cast h
    have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac2, hfac1]
    push_cast
    field_simp
    ring

lemma iteratedDeriv_exp_neg_mul_sq_zero_odd (c : ℝ) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (fun t : ℝ => Real.exp (-c * t ^ 2)) 0 = 0 := by
  induction k with
  | zero =>
    have h1 := iteratedDeriv_exp_neg_mul_sq_eq_Qpoly 1 c 0
    simp only [Nat.mul_zero, zero_add]
    rw [h1]
    have hQ1 : Qpoly 1 c 0 = 0 := by
      unfold Qpoly
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Finset.sum_range_succ, qCoeff]
    rw [hQ1, zero_mul]
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2, iteratedDeriv_exp_neg_mul_sq_zero_recurrence c (2 * k + 1), ih, mul_zero]

noncomputable def wishartLaplace (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ) (z : ℝ) : ℝ :=
  ∫ Y, φ Y * Real.exp (-(z ^ 2 / 4 * trW2 Y)) ∂stdGaussN2 n

lemma Qpoly_abs_bound (m : ℕ) (c t : ℝ) (hc : 0 ≤ c) (R : ℝ) (hR : 1 ≤ R) (ht : |t| ≤ R) :
    |Qpoly m c t| ≤
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
        (1 + c) ^ m * R ^ m := by
  unfold Qpoly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), |∑ j ∈ Finset.range (m + 1), qCoeff m i j * c ^ i * t ^ j|
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          |qCoeff m i j| * ((1 + c) ^ m * R ^ m) := by
        refine Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j hj => ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hc]
        have hc_le : c ^ i ≤ (1 + c) ^ m := by
          calc c ^ i ≤ (1 + c) ^ i := pow_le_pow_left₀ hc (by linarith) i
            _ ≤ (1 + c) ^ m := pow_le_pow_right₀ (by linarith) hi_le
        have ht_le : |t| ^ j ≤ R ^ m := by
          calc |t| ^ j ≤ R ^ j := pow_le_pow_left₀ (abs_nonneg _) ht j
            _ ≤ R ^ m := pow_le_pow_right₀ hR hj_le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc_le ht_le (pow_nonneg (abs_nonneg _) _) (by positivity))
          (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
          (1 + c) ^ m * R ^ m := by
        simp_rw [← Finset.sum_mul, mul_assoc]

lemma iteratedDeriv_wishartLaplace (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d) :
    ∀ m : ℕ, ∀ z : ℝ,
      iteratedDeriv m (wishartLaplace n φ) z =
        ∫ Y, φ Y * (Qpoly m (trW2 Y / 4) z * Real.exp (-(trW2 Y / 4) * z ^ 2)) ∂stdGaussN2 n := by
  have htrW2_cont : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y / 4 := by
    have h : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y := by unfold trW2 w00 w11 w01; fun_prop
    exact h.div_const 4
  have hQ_cont : ∀ m : ℕ, ∀ t : ℝ, Continuous fun Y : (Fin n × Fin 2) → ℝ =>
      φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)) := by
    intro m t
    refine hφ_cont.mul (Continuous.mul ?_ ?_)
    · unfold Qpoly
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_const.mul (htrW2_cont.pow i)).mul continuous_const)
    · exact Real.continuous_exp.comp (htrW2_cont.neg.mul continuous_const)
  have hdom_bd : ∀ (m : ℕ) (z : ℝ),
      let R : ℝ := 1 + |z| + 1
      let K : ℝ := Cφ * (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
        (2 : ℝ) ^ m * R ^ m
      ∀ Y : (Fin n × Fin 2) → ℝ, ∀ t ∈ Metric.ball z 1,
        ‖φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2))‖ ≤
          K * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ (d + 2 * m) := by
    intro m z R K Y t ht
    have hR : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg z]
    have ht_le : |t| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      dsimp only [R]
      linarith [(abs_sub_abs_le_abs_sub t z).trans ht.le]
    have hc_nn : 0 ≤ trW2 Y / 4 := div_nonneg (trW2_nonneg Y) (by norm_num)
    have hexp_le : Real.exp (-(trW2 Y / 4) * t ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    let S : ℝ := 1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2
    have hS_ge : 1 ≤ S := by
      have : 0 ≤ ∑ p : Fin n × Fin 2, (Y p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
      linarith
    have hc_le : 1 + trW2 Y / 4 ≤ 2 * S ^ 2 := by
      have h1 : trW2 Y ≤ S ^ 2 := trW2_le Y
      have h2 : 1 ≤ S ^ 2 := one_le_pow₀ hS_ge
      linarith
    have hQ_le := Qpoly_abs_bound m (trW2 Y / 4) t hc_nn R hR ht_le
    have hpow_le : (1 + trW2 Y / 4) ^ m ≤ (2 * S ^ 2) ^ m :=
      pow_le_pow_left₀ (by linarith) hc_le m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Qpoly m (trW2 Y / 4) t| * Real.exp (-(trW2 Y / 4) * t ^ 2) ≤
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
          (2 : ℝ) ^ m * R ^ m * S ^ (2 * m) := by
      calc |Qpoly m (trW2 Y / 4) t| * Real.exp (-(trW2 Y / 4) * t ^ 2)
          ≤ |Qpoly m (trW2 Y / 4) t| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ ≤ (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
              (1 + trW2 Y / 4) ^ m * R ^ m := by rw [mul_one]; exact hQ_le
        _ ≤ (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
              (2 * S ^ 2) ^ m * R ^ m := by
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j| :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hsum_nn) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |qCoeff m i j|) *
              (2 : ℝ) ^ m * R ^ m * S ^ (2 * m) := by
            rw [mul_pow, ← pow_mul]; ring
    have hmul := mul_le_mul (hφ_bd Y) h1 (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [K, S]
    rw [pow_add]
    ring
  intro m
  induction m with
  | zero =>
    intro z
    simp only [iteratedDeriv_zero, wishartLaplace, Qpoly_zero, one_mul]
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    dsimp only
    rw [show -(z ^ 2 / 4 * trW2 Y) = -(trW2 Y / 4) * z ^ 2 by ring]
  | succ m ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (wishartLaplace n φ) = fun t : ℝ =>
        ∫ Y, φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)) ∂stdGaussN2 n :=
      funext ih
    rw [hfun]
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := stdGaussN2 n)
      (F := fun t Y => φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)))
      (F' := fun t Y => φ Y * (Qpoly (m + 1) (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)))
      (bound := fun Y =>
        (Cφ * (∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2), |qCoeff (m + 1) i j|) *
          (2 : ℝ) ^ (m + 1) * (1 + |z| + 1) ^ (m + 1)) *
          (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ (d + 2 * (m + 1)))
      (s := Metric.ball z 1) (x₀ := z) (Metric.ball_mem_nhds z one_pos)
      (Filter.Eventually.of_forall fun t => (hQ_cont m t).aestronglyMeasurable)
      (((integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) (d + 2 * m)).const_mul _).mono'
        (hQ_cont m z).aestronglyMeasurable
        (ae_of_all _ fun Y => hdom_bd m z Y z (Metric.mem_ball_self one_pos)))
      (hQ_cont (m + 1) z).aestronglyMeasurable
      (ae_of_all _ fun Y t ht => hdom_bd (m + 1) z Y t ht)
      ((integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) (d + 2 * (m + 1))).const_mul _)
      (ae_of_all _ fun Y t _ => (hasDerivAt_Qpoly_mul_exp m (trW2 Y / 4) t).const_mul (φ Y))
    exact hdom.2.deriv

lemma differentiable_iteratedDeriv_wishartLaplace (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d)
    (m : ℕ) :
    Differentiable ℝ (iteratedDeriv m (wishartLaplace n φ)) := by
  intro z
  have hfun : iteratedDeriv m (wishartLaplace n φ) = fun t : ℝ =>
      ∫ Y, φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)) ∂stdGaussN2 n :=
    funext (iteratedDeriv_wishartLaplace n φ hφ_cont d Cφ hCφ hφ_bd m)
  rw [hfun]
  have htrW2_cont : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y / 4 := by
    have h : Continuous fun Y : (Fin n × Fin 2) → ℝ => trW2 Y := by unfold trW2 w00 w11 w01; fun_prop
    exact h.div_const 4
  have hQ_cont : ∀ k : ℕ, ∀ t : ℝ, Continuous fun Y : (Fin n × Fin 2) → ℝ =>
      φ Y * (Qpoly k (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)) := by
    intro k t
    refine hφ_cont.mul (Continuous.mul ?_ ?_)
    · unfold Qpoly
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_const.mul (htrW2_cont.pow i)).mul continuous_const)
    · exact Real.continuous_exp.comp (htrW2_cont.neg.mul continuous_const)
  have hdom_bd : ∀ (k : ℕ) (Y : (Fin n × Fin 2) → ℝ) (t : ℝ), t ∈ Metric.ball z 1 →
      ‖φ Y * (Qpoly k (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2))‖ ≤
        (Cφ * (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j|) *
          (2 : ℝ) ^ k * (1 + |z| + 1) ^ k) *
          (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ (d + 2 * k) := by
    intro k Y t ht
    have hR : 1 ≤ 1 + |z| + 1 := by linarith [abs_nonneg z]
    have ht_le : |t| ≤ 1 + |z| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [(abs_sub_abs_le_abs_sub t z).trans ht.le]
    have hc_nn : 0 ≤ trW2 Y / 4 := div_nonneg (trW2_nonneg Y) (by norm_num)
    have hexp_le : Real.exp (-(trW2 Y / 4) * t ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    let S : ℝ := 1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2
    have hS_ge : 1 ≤ S := by
      have : 0 ≤ ∑ p : Fin n × Fin 2, (Y p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
      linarith
    have hc_le : 1 + trW2 Y / 4 ≤ 2 * S ^ 2 := by
      have h1 : trW2 Y ≤ S ^ 2 := trW2_le Y
      have h2 : 1 ≤ S ^ 2 := one_le_pow₀ hS_ge
      linarith
    have hQ_le := Qpoly_abs_bound k (trW2 Y / 4) t hc_nn (1 + |z| + 1) hR ht_le
    have hpow_le : (1 + trW2 Y / 4) ^ k ≤ (2 * S ^ 2) ^ k :=
      pow_le_pow_left₀ (by linarith) hc_le k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Qpoly k (trW2 Y / 4) t| * Real.exp (-(trW2 Y / 4) * t ^ 2) ≤
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j|) *
          (2 : ℝ) ^ k * (1 + |z| + 1) ^ k * S ^ (2 * k) := by
      calc |Qpoly k (trW2 Y / 4) t| * Real.exp (-(trW2 Y / 4) * t ^ 2)
          ≤ |Qpoly k (trW2 Y / 4) t| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ ≤ (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j|) *
              (1 + trW2 Y / 4) ^ k * (1 + |z| + 1) ^ k := by rw [mul_one]; exact hQ_le
        _ ≤ (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j|) *
              (2 * S ^ 2) ^ k * (1 + |z| + 1) ^ k := by
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j| :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hsum_nn) (by positivity)
        _ = (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), |qCoeff k i j|) *
              (2 : ℝ) ^ k * (1 + |z| + 1) ^ k * S ^ (2 * k) := by
            rw [mul_pow, ← pow_mul]; ring
    have hmul := mul_le_mul (hφ_bd Y) h1 (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [S]
    rw [pow_add]
    ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussN2 n)
    (F := fun t Y => φ Y * (Qpoly m (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)))
    (F' := fun t Y => φ Y * (Qpoly (m + 1) (trW2 Y / 4) t * Real.exp (-(trW2 Y / 4) * t ^ 2)))
    (bound := fun Y =>
      (Cφ * (∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2), |qCoeff (m + 1) i j|) *
        (2 : ℝ) ^ (m + 1) * (1 + |z| + 1) ^ (m + 1)) *
        (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ (d + 2 * (m + 1)))
    (s := Metric.ball z 1) (x₀ := z) (Metric.ball_mem_nhds z one_pos)
    (Filter.Eventually.of_forall fun t => (hQ_cont m t).aestronglyMeasurable)
    (((integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) (d + 2 * m)).const_mul _).mono'
      (hQ_cont m z).aestronglyMeasurable
      (ae_of_all _ fun Y => hdom_bd m Y z (Metric.mem_ball_self one_pos)))
    (hQ_cont (m + 1) z).aestronglyMeasurable
    (ae_of_all _ fun Y t ht => hdom_bd (m + 1) Y t ht)
    ((integrable_one_add_sum_sq_pow (fun _ : Fin n × Fin 2 => (1 : ℝ≥0)) (d + 2 * (m + 1))).const_mul _)
    (ae_of_all _ fun Y t _ => (hasDerivAt_Qpoly_mul_exp m (trW2 Y / 4) t).const_mul (φ Y))
  exact hdom.2.differentiableAt

lemma contDiff_wishartLaplace (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d) :
    ContDiff ℝ (⊤ : ℕ∞) (wishartLaplace n φ) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ =>
    differentiable_iteratedDeriv_wishartLaplace n φ hφ_cont d Cφ hCφ hφ_bd m

lemma iteratedDeriv_wishartLaplace_zero_even (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d)
    (k : ℕ) :
    iteratedDeriv (2 * k) (wishartLaplace n φ) 0 =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) *
        ∫ Y, φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n := by
  rw [iteratedDeriv_wishartLaplace n φ hφ_cont d Cφ hCφ hφ_bd (2 * k) 0]
  have hval : ∀ Y : (Fin n × Fin 2) → ℝ,
      φ Y * (Qpoly (2 * k) (trW2 Y / 4) 0 * Real.exp (-(trW2 Y / 4) * 0 ^ 2)) =
      ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ)) *
        (φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)))) := by
    intro Y
    rw [← iteratedDeriv_exp_neg_mul_sq_eq_Qpoly (2 * k) (trW2 Y / 4) 0,
        iteratedDeriv_exp_neg_mul_sq_zero_even (trW2 Y / 4) k, div_pow, div_div]
    ring
  simp_rw [hval]
  exact integral_const_mul _ _

lemma iteratedDeriv_wishartLaplace_zero_odd (n : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d)
    (k : ℕ) :
    iteratedDeriv (2 * k + 1) (wishartLaplace n φ) 0 = 0 := by
  rw [iteratedDeriv_wishartLaplace n φ hφ_cont d Cφ hCφ hφ_bd (2 * k + 1) 0]
  have hval : ∀ Y : (Fin n × Fin 2) → ℝ,
      φ Y * (Qpoly (2 * k + 1) (trW2 Y / 4) 0 * Real.exp (-(trW2 Y / 4) * 0 ^ 2)) = 0 := by
    intro Y
    rw [← iteratedDeriv_exp_neg_mul_sq_eq_Qpoly (2 * k + 1) (trW2 Y / 4) 0,
        iteratedDeriv_exp_neg_mul_sq_zero_odd (trW2 Y / 4) k, mul_zero]
  simp_rw [hval]
  simp

lemma contDiff_pow_mul_Dpoly (a s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => z ^ (2 * s) * Dpoly a z) := by
  unfold Dpoly
  refine ContDiff.mul (contDiff_id.pow _) ?_
  refine ContDiff.sum fun m _ => ContDiff.mul contDiff_const (contDiff_id.pow _)

lemma iteratedDeriv_pow_mul_Dpoly_zero (a s j : ℕ) :
    iteratedDeriv j (fun z : ℝ => z ^ (2 * s) * Dpoly a z) 0 =
      if Even j ∧ 2 * s ≤ j then (j.factorial : ℝ) * Dcoeff a (j / 2 - s) else 0 := by
  have hrew : (fun z : ℝ => z ^ (2 * s) * Dpoly a z) =
      fun z : ℝ => ∑ m ∈ Finset.range (a / 2 + 1), Dcoeff a m * z ^ (2 * (m + s)) := by
    ext z
    unfold Dpoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_add, pow_add]
    ring
  rw [hrew]
  have hsum : iteratedDeriv j (fun z : ℝ => ∑ m ∈ Finset.range (a / 2 + 1), Dcoeff a m * z ^ (2 * (m + s))) 0 =
      ∑ m ∈ Finset.range (a / 2 + 1),
        Dcoeff a m * iteratedDeriv j (fun z : ℝ => z ^ (2 * (m + s))) 0 := by
    have h := iteratedDeriv_fun_sum (I := Finset.range (a / 2 + 1)) (n := j) (x := (0 : ℝ))
      (f := fun m (z : ℝ) => Dcoeff a m * z ^ (2 * (m + s)))
      (fun m _ => (ContDiff.mul contDiff_const (contDiff_id.pow _)).contDiffAt)
    rw [h]
    refine Finset.sum_congr rfl fun m _ => iteratedDeriv_const_mul_field (Dcoeff a m) _
  rw [hsum]
  simp_rw [iteratedDeriv_fun_pow_zero]
  split_ifs with hcond
  · obtain ⟨⟨l, hl⟩, hge⟩ := hcond
    have hj2 : j = 2 * l := by omega
    have hjs : s ≤ l := by omega
    have hjdiv : j / 2 = l := by omega
    rw [hjdiv]
    by_cases hmem : l - s ∈ Finset.range (a / 2 + 1)
    · rw [Finset.sum_eq_single (l - s)]
      · have heq : 2 * (l - s + s) = j := by omega
        rw [if_pos heq.symm, heq, mul_comm]
      · intro m _ hm
        have hne : j ≠ 2 * (m + s) := by omega
        rw [if_neg hne, Nat.cast_zero, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · have hlt : a < 2 * (l - s) := by rw [Finset.mem_range] at hmem; omega
      rw [Dcoeff_eq_zero_of_lt hlt, mul_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : j ≠ 2 * (m + s) := by rw [Finset.mem_range] at hm; omega
      rw [if_neg hne, Nat.cast_zero, mul_zero]
  · refine Finset.sum_eq_zero fun m _ => ?_
    have hne : j ≠ 2 * (m + s) := by
      intro heq
      apply hcond
      exact ⟨⟨m + s, by omega⟩, by omega⟩
    rw [if_neg hne, Nat.cast_zero, mul_zero]

lemma iteratedDeriv_mul_Dpoly_wishartLaplace (n a s r : ℕ) (φ : ((Fin n × Fin 2) → ℝ) → ℝ)
    (hφ_cont : Continuous φ) (d : ℕ) (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hφ_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |φ Y| ≤ Cφ * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ d) :
    iteratedDeriv (2 * r) (fun z : ℝ => z ^ (2 * s) * Dpoly a z * wishartLaplace n φ z) 0 =
      ((2 * r).factorial : ℝ) *
        if s ≤ r then
          ∑ k ∈ Finset.range (r + 1 - s),
            Dcoeff a (r - s - k) *
              ((-1 : ℝ) ^ k * ∫ Y, φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        else 0 := by
  have hle_top : ((2 * r : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hP : ContDiffAt ℝ ((2 * r : ℕ) : WithTop ℕ∞) (fun z : ℝ => z ^ (2 * s) * Dpoly a z) 0 :=
    ((contDiff_pow_mul_Dpoly a s).of_le hle_top).contDiffAt
  have hI : ContDiffAt ℝ ((2 * r : ℕ) : WithTop ℕ∞) (wishartLaplace n φ) 0 :=
    ((contDiff_wishartLaplace n φ hφ_cont d Cφ hCφ hφ_bd).of_le hle_top).contDiffAt
  change iteratedDeriv (2 * r) ((fun z : ℝ => z ^ (2 * s) * Dpoly a z) * wishartLaplace n φ) 0 = _
  rw [iteratedDeriv_mul (by simpa using hP) (by simpa using hI)]
  simp_rw [iteratedDeriv_pow_mul_Dpoly_zero]
  by_cases hsr : s ≤ r
  · rw [if_pos hsr, Finset.mul_sum]
    have hfilter :
        (∑ j ∈ Finset.range (2 * r + 1),
          ((2 * r).choose j : ℝ) *
            (if Even j ∧ 2 * s ≤ j then (j.factorial : ℝ) * Dcoeff a (j / 2 - s) else 0) *
            iteratedDeriv (2 * r - j) (wishartLaplace n φ) 0) =
        ∑ j ∈ (Finset.range (2 * r + 1)).filter (fun j => Even j ∧ 2 * s ≤ j),
          ((2 * r).choose j : ℝ) * ((j.factorial : ℝ) * Dcoeff a (j / 2 - s)) *
            iteratedDeriv (2 * r - j) (wishartLaplace n φ) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun k _ => 2 * (r - k)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨r - k, by omega⟩, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_range] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjr, ⟨l, hl⟩, h2s⟩ := hj
      refine ⟨r - l, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hsub1 : 2 * r - 2 * (r - k) = 2 * k := by omega
      have hdiv : (2 * (r - k)) / 2 - s = r - s - k := by omega
      rw [hsub1, hdiv, iteratedDeriv_wishartLaplace_zero_even n φ hφ_cont d Cφ hCφ hφ_bd k]
      have hch : ((2 * r).choose (2 * (r - k)) : ℝ) *
          (((2 * (r - k)).factorial : ℝ) * ((2 * k).factorial : ℝ)) = ((2 * r).factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * (r - k) ≤ 2 * r)
        rw [hsub1] at hnat
        have hcast : ((2 * r).choose (2 * (r - k)) : ℝ) * ((2 * (r - k)).factorial : ℝ) *
            ((2 * k).factorial : ℝ) = ((2 * r).factorial : ℝ) := by exact_mod_cast hnat
        linarith
      calc ((2 * r).factorial : ℝ) *
            (Dcoeff a (r - s - k) *
              ((-1 : ℝ) ^ k * ∫ Y, φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n))
          = (((2 * r).choose (2 * (r - k)) : ℝ) *
              (((2 * (r - k)).factorial : ℝ) * ((2 * k).factorial : ℝ))) *
            (Dcoeff a (r - s - k) *
              ((-1 : ℝ) ^ k * ∫ Y, φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)) := by
            rw [hch]
        _ = ((2 * r).choose (2 * (r - k)) : ℝ) *
            (((2 * (r - k)).factorial : ℝ) * Dcoeff a (r - s - k)) *
            ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) *
              ∫ Y, φ Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n) := by ring
  · rw [if_neg hsr, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hnot : ¬(Even j ∧ 2 * s ≤ j) := fun h => by omega
    rw [if_neg hnot, mul_zero, zero_mul]

theorem moment_eq_wishartSum (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    OMA.S_mo_403309.moment n r =
      wishartSum n r
        (fun k => ∫ Y, (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ∂stdGaussN2 n)
        (fun k => ∫ Y, trW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        (fun k => ∫ Y, detW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n) := by
  have hI0_eq : I0 n = wishartLaplace n (fun _ => 1) := by
    ext z; simp [I0, wishartLaplace]
  have hI1_eq : I1 n = wishartLaplace n trW := by
    ext z; simp [I1, wishartLaplace]
  have hI2_eq : I2 n = wishartLaplace n detW := by
    ext z; simp [I2, wishartLaplace]
  have hφ0_cont : Continuous (fun _ : (Fin n × Fin 2) → ℝ => (1 : ℝ)) := continuous_const
  have hφ0_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |(1 : ℝ)| ≤ 1 * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 0 := by
    intro Y; simp
  have hφ1_cont : Continuous (fun Y : (Fin n × Fin 2) → ℝ => trW Y) := by
    unfold trW w00 w11; fun_prop
  have hφ1_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |trW Y| ≤ 1 * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 1 := by
    intro Y
    have hnn : 0 ≤ trW Y := add_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [abs_of_nonneg hnn, one_mul, pow_one]
    exact trW_le_one_add_sum_sq Y
  have hφ2_cont : Continuous (fun Y : (Fin n × Fin 2) → ℝ => detW Y) := by
    unfold detW w00 w11 w01; fun_prop
  have hφ2_bd : ∀ Y : (Fin n × Fin 2) → ℝ, |detW Y| ≤ 1 * (1 + ∑ p : Fin n × Fin 2, (Y p) ^ 2) ^ 2 := by
    intro Y; rw [one_mul]; exact abs_detW_le Y
  have hcd0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => (n : ℝ) * (z ^ (2 * 0) * Dpoly (n - 1) z * wishartLaplace n (fun _ => 1) z)) :=
    contDiff_const.mul ((contDiff_pow_mul_Dpoly (n - 1) 0).mul
      (contDiff_wishartLaplace n _ hφ0_cont 0 1 zero_le_one hφ0_bd))
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ =>
      if 2 ≤ n then ((n - 1 : ℕ) : ℝ) * (z ^ (2 * 1) * Dpoly (n - 2) z * wishartLaplace n trW z) else 0) := by
    by_cases h2n : 2 ≤ n
    · simp only [h2n, ↓reduceIte]
      exact contDiff_const.mul ((contDiff_pow_mul_Dpoly (n - 2) 1).mul
        (contDiff_wishartLaplace n trW hφ1_cont 1 1 zero_le_one hφ1_bd))
    · simp only [h2n, ↓reduceIte]; exact contDiff_const
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ =>
      if 3 ≤ n then ((n - 2 : ℕ) : ℝ) * (z ^ (2 * 2) * Dpoly (n - 3) z * wishartLaplace n detW z) else 0) := by
    by_cases h3n : 3 ≤ n
    · simp only [h3n, ↓reduceIte]
      exact contDiff_const.mul ((contDiff_pow_mul_Dpoly (n - 3) 2).mul
        (contDiff_wishartLaplace n detW hφ2_cont 2 1 zero_le_one hφ2_bd))
    · simp only [h3n, ↓reduceIte]; exact contDiff_const
  let Grhs : ℝ → ℝ := fun z =>
    (n : ℝ) * (z ^ (2 * 0) * Dpoly (n - 1) z * wishartLaplace n (fun _ => 1) z) +
    (if 2 ≤ n then ((n - 1 : ℕ) : ℝ) * (z ^ (2 * 1) * Dpoly (n - 2) z * wishartLaplace n trW z) else 0) +
    (if 3 ≤ n then ((n - 2 : ℕ) : ℝ) * (z ^ (2 * 2) * Dpoly (n - 3) z * wishartLaplace n detW z) else 0)
  have hGrhs_cd : ContDiff ℝ (⊤ : ℕ∞) Grhs := (hcd0.add hcd1).add hcd2
  have hG_fun : G_lhs n = fun z : ℝ => (Grhs z : ℂ) := by
    ext z
    rw [G_eq n hn z, hI0_eq, hI1_eq, hI2_eq]
    congr 1
    dsimp only [Grhs]
    simp only [Nat.mul_zero, pow_zero, one_mul, Nat.mul_one, Nat.reduceMul]
    split_ifs <;> ring
  have hderiv_eq : iteratedDeriv (2 * r) (G_lhs n) 0 = ((iteratedDeriv (2 * r) Grhs 0 : ℝ) : ℂ) := by
    rw [hG_fun]
    refine iteratedDeriv_ofReal_comp (fun k => hGrhs_cd.differentiable_iteratedDeriv k ?_) (2 * r) 0
    exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  rw [iteratedDeriv_G_lhs_zero n r] at hderiv_eq
  have hreal_eq : ((2 * r).factorial : ℝ) * (-1 : ℝ) ^ r * OMA.S_mo_403309.moment n r =
      iteratedDeriv (2 * r) Grhs 0 := Complex.ofReal_inj.mp hderiv_eq
  have hGrhs_eval : iteratedDeriv (2 * r) Grhs 0 =
      ((2 * r).factorial : ℝ) * (
        (n : ℝ) * ∑ k ∈ Finset.range (r + 1),
          Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k *
            ∫ Y, (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ∂stdGaussN2 n) +
        (if 2 ≤ n ∧ 1 ≤ r then
          ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
            Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k *
              ∫ Y, trW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        else 0) +
        (if 3 ≤ n ∧ 2 ≤ r then
          ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
            Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k *
              ∫ Y, detW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        else 0)) := by
    have hle_top : (2 : WithTop ℕ∞) * (r : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      have h : (2 : WithTop ℕ∞) * (r : WithTop ℕ∞) = ((2 * r : ℕ) : WithTop ℕ∞) := by norm_cast
      rw [h]
      exact WithTop.coe_le_coe.mpr le_top
    have hadd1 := iteratedDeriv_fun_add (n := 2 * r) (x := (0 : ℝ))
      (((hcd0.add hcd1).of_le hle_top).contDiffAt) ((hcd2.of_le hle_top).contDiffAt)
    have hadd0 := iteratedDeriv_fun_add (n := 2 * r) (x := (0 : ℝ))
      ((hcd0.of_le hle_top).contDiffAt) ((hcd1.of_le hle_top).contDiffAt)
    change iteratedDeriv (2 * r) (fun z => _ + _) 0 = _
    rw [hadd1, hadd0]
    have ht0 : iteratedDeriv (2 * r)
        (fun z : ℝ => (n : ℝ) * (z ^ (2 * 0) * Dpoly (n - 1) z * wishartLaplace n (fun _ => 1) z)) 0 =
        ((2 * r).factorial : ℝ) * ((n : ℝ) * ∑ k ∈ Finset.range (r + 1),
          Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k *
            ∫ Y, (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ∂stdGaussN2 n)) := by
      rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_mul_Dpoly_wishartLaplace n (n - 1) 0 r _ hφ0_cont 0 1 zero_le_one hφ0_bd]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul]
      ring
    have ht1 : iteratedDeriv (2 * r)
        (fun z : ℝ => if 2 ≤ n then ((n - 1 : ℕ) : ℝ) * (z ^ (2 * 1) * Dpoly (n - 2) z * wishartLaplace n trW z) else 0) 0 =
        ((2 * r).factorial : ℝ) * (if 2 ≤ n ∧ 1 ≤ r then
          ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
            Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k *
              ∫ Y, trW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        else 0) := by
      by_cases h2n : 2 ≤ n
      · simp only [h2n, true_and, ↓reduceIte]
        rw [iteratedDeriv_const_mul_field,
            iteratedDeriv_mul_Dpoly_wishartLaplace n (n - 2) 1 r trW hφ1_cont 1 1 zero_le_one hφ1_bd]
        simp only [Nat.add_sub_cancel]
        split_ifs <;> ring
      · simp only [h2n, false_and, ↓reduceIte, mul_zero]
        rw [iteratedDeriv_const]
        split_ifs <;> rfl
    have ht2 : iteratedDeriv (2 * r)
        (fun z : ℝ => if 3 ≤ n then ((n - 2 : ℕ) : ℝ) * (z ^ (2 * 2) * Dpoly (n - 3) z * wishartLaplace n detW z) else 0) 0 =
        ((2 * r).factorial : ℝ) * (if 3 ≤ n ∧ 2 ≤ r then
          ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
            Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k *
              ∫ Y, detW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
        else 0) := by
      by_cases h3n : 3 ≤ n
      · simp only [h3n, true_and, ↓reduceIte]
        rw [iteratedDeriv_const_mul_field,
            iteratedDeriv_mul_Dpoly_wishartLaplace n (n - 3) 2 r detW hφ2_cont 2 1 zero_le_one hφ2_bd]
        have hsub : r + 1 - 2 = r - 1 := by omega
        rw [hsub]
        split_ifs <;> ring
      · simp only [h3n, false_and, ↓reduceIte, mul_zero]
        rw [iteratedDeriv_const]
        split_ifs <;> rfl
    rw [ht0, ht1, ht2]
    ring
  rw [hGrhs_eval] at hreal_eq
  have hfac_ne : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r))
  have hcancel : (-1 : ℝ) ^ r * OMA.S_mo_403309.moment n r =
      (n : ℝ) * ∑ k ∈ Finset.range (r + 1),
        Dcoeff (n - 1) (r - k) * ((-1 : ℝ) ^ k *
          ∫ Y, (trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ∂stdGaussN2 n) +
      (if 2 ≤ n ∧ 1 ≤ r then
        ((n - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range r,
          Dcoeff (n - 2) (r - 1 - k) * ((-1 : ℝ) ^ k *
            ∫ Y, trW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
      else 0) +
      (if 3 ≤ n ∧ 2 ≤ r then
        ((n - 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r - 1),
          Dcoeff (n - 3) (r - 2 - k) * ((-1 : ℝ) ^ k *
            ∫ Y, detW Y * ((trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))) ∂stdGaussN2 n)
      else 0) := by
    apply mul_left_cancel₀ hfac_ne
    linarith
  unfold wishartSum
  rw [← hcancel, ← mul_assoc, ← mul_pow]
  norm_num

end MO403309.Duality

theorem OMA.solution : type_of% @OMA.S_mo_403309.main := by
  intro n hn
  refine MO403309.PS.ledoux_of_momentFormula n hn (OMA.S_mo_403309.moment n) ?_
  intro r
  rw [MO403309.Duality.moment_eq_wishartSum n hn r]
  unfold MO403309.Duality.wishartSum MO403309.PS.momentFormula MO403309.PS.wishartSum
  have hI0 : ∀ k : ℕ,
      (∫ Y, (MO403309.Duality.trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ))
        ∂MO403309.Duality.stdGaussN2 n) =
      ((n - 1 + 2 * k).factorial : ℝ) * MO403309.PS.gCoeff n k :=
    fun k => MO403309.Wishart.wishart_I0_moment n hn k
  have hI1 : ∀ k : ℕ,
      (∫ Y, MO403309.Duality.trW Y *
          ((MO403309.Duality.trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)))
        ∂MO403309.Duality.stdGaussN2 n) =
      2 * ((n + 2 * k : ℕ) : ℝ) * ((n - 1 + 2 * k).factorial : ℝ) * MO403309.PS.gCoeff n k :=
    fun k => MO403309.Wishart.wishart_I1_moment n hn k
  have hI2 : 2 ≤ n → ∀ k : ℕ,
      (∫ Y, MO403309.Duality.detW Y *
          ((MO403309.Duality.trW2 Y) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)))
        ∂MO403309.Duality.stdGaussN2 n) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n + 1 + 2 * k).factorial : ℝ) *
        MO403309.PS.gCoeff (n + 2) k :=
    fun hn2 k => MO403309.Wishart.wishart_I2_moment n hn2 k
  simp only [hI0, hI1]
  congr 1
  congr 1
  split_ifs with h3
  · have hn2 : 2 ≤ n := by omega
    simp only [hI2 hn2]
    rfl
  · rfl
