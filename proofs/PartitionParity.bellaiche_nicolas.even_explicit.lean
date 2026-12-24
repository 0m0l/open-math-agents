import FormalConjectures.Paper.PartitionParity
import Mathlib

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.

/-!
# An explicit lower bound on the number of even partition values
Adapted from the following Apache-2.0 files at lefttosolve2/open-math-agents
commit 3a0ec2ff13a68b84da8b449e80c37321eb8cb3c3. Original credits are scoped to
their respective contributions. No proof imports other solutions as theorems.

Credit for the new bridge: @AlexZander-666 with AI assistance.
This formalizes a known bound of Bellaïche and Nicolas. It combines the
merged components credited below, with declarations renamed or made
accessible where needed. We use the Hecke
annihilation bound on arbitrary odd primes and the odd-valuation descent.
The small and intermediate ranges use fixed discriminant powers 1 and 5.
For the latter we retain Rankin's exact factor for h = 1.
-/
-- reductions/PartitionParity.bellaiche_nicolas.even_explicit.R1.lean
-- Git blob de46dea2afb4f09e926a613e5ed26e37c1e713df
-- Credit: @justusklocke-cloud, PR #16764 (small x and the tail only).

/-
# An explicit lower bound for even partition numbers

In the original reduction the inputs were Nicolas's earlier lower bound, quoted as (1.13) in Bellaïche
and Nicolas, *Parité des coefficients de formes modulaires*, and the
discriminant-support and convolution inequalities (6.6)–(6.10) in their
proof of Theorem 5. The proof below verifies the numerical comparisons and
the range below 3.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1

open Real

theorem small_x {x : ℝ} (hx : 1 < x) (hx₃ : x < 3) :
    0.069 * sqrt x * log (log x) ≤
      ({n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  have hlog : 0 < log x := log_pos hx
  by_cases hx₂ : x < 2
  · have hlog₁ : log x ≤ 1 := by linarith [log_le_sub_one_of_pos (by linarith : 0 < x)]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos hlog.le hlog₁)).trans
      (Nat.cast_nonneg _)
  · have hloglog : log (log x) ≤ 1 := by
      linarith [log_le_sub_one_of_pos hlog, log_le_sub_one_of_pos (by linarith : 0 < x)]
    have hsqrt : sqrt x ≤ 2 := (sqrt_le_left (by norm_num)).2 (by linarith)
    have hlhs : 0.069 * sqrt x * log (log x) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hloglog (show 0 ≤ 0.069 * sqrt x by positivity)
      linarith
    have hfinite : {n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.Finite := by
      apply (Set.finite_Iic ⌊x⌋₊).subset
      intro n hn
      exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 hn.1
    have hnonempty : {n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.Nonempty := by
      exact ⟨2, by exact_mod_cast le_of_not_gt hx₂, by rw [Nat.partitionNumber_two]; decide⟩
    have hcount : 1 ≤ ({n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
      exact_mod_cast hnonempty.ncard_pos hfinite
    exact hlhs.trans hcount

/-- A rational Taylor lower bound suffices for the exponent appearing in (6.10). -/
private theorem log_coeff :
    (0.2965 : ℝ) ≤ 1 - 0.335 + 0.335 * log 0.335 := by
  have hexp : 1 / (0.335 : ℝ) ≤ exp (1.1 : ℝ) := calc
    _ ≤ ∑ i ∈ Finset.range 5, (1.1 : ℝ)^i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    _ ≤ _ := sum_le_exp_of_nonneg (by norm_num) _
  have hinv : exp (-1.1 : ℝ) ≤ 0.335 := by
    rw [exp_neg]
    calc
      _ ≤ (1 / (0.335 : ℝ))⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/0.335) hexp
      _ = _ := by norm_num
  have hlog : (-1.1 : ℝ) ≤ log 0.335 := (le_log_iff_exp_le (by norm_num)).2 hinv
  linarith

private theorem exp_lower : (125 : ℝ) ≤ exp (4.8626 : ℝ) := calc
  _ ≤ ∑ i ∈ Finset.range 11, (4.8626 : ℝ)^i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  _ ≤ _ := sum_le_exp_of_nonneg (by norm_num) _

private theorem pow_log_lower {x : ℝ} (hx : 3 ≤ x) (hloglog : 16.4 ≤ log (log x)) :
    (125 : ℝ) ≤ (log (8*x)) ^ (1 - 0.335 + 0.335 * log 0.335 : ℝ) := by
  have hlogx : 0 < log x := log_pos (by linarith)
  have hle : log x ≤ log (8*x) := log_le_log (by linarith) (by linarith)
  have hlog : 0 < log (8*x) := hlogx.trans_le hle
  have hbase : (16.4 : ℝ) ≤ log (log (8*x)) := hloglog.trans (log_le_log hlogx hle)
  rw [rpow_def_of_pos hlog]
  refine exp_lower.trans (exp_le_exp.mpr ?_)
  calc
    (4.8626 : ℝ) = 16.4 * 0.2965 := by norm_num
    _ ≤ _ := mul_le_mul hbase log_coeff (by norm_num) (by linarith)

theorem tail_x {x b β W : ℝ} (hx : 3 ≤ x) (hβ₀ : 0 ≤ β)
    (hloglog : 16.4 ≤ log (log x)) (hlead : 0.335 * log (log x) ≤ sqrt b)
    (hβ : β ≤ 0.001)
    (hW : W ≤ (3.29 * (8 + 0.001) * x) /
      ((1 - 0.335) * (log (8*x)) ^ (1 - 0.335 + 0.335 * log 0.335 : ℝ))) :
    0.069 * sqrt x * log (log x) ≤
      sqrt (3*b/8) * sqrt x * ((1 - 2*β)/(1+β)) * (2/3 - W/(x*(1-2*β))) := by
  let L := (log (8*x)) ^ (1 - 0.335 + 0.335 * log 0.335 : ℝ)
  have hL : (125 : ℝ) ≤ L := pow_log_lower hx hloglog
  have hfactor : (0.998 : ℝ) ≤ 1-2*β := by linarith
  have hβden : 0 < 1+β := by linarith
  have hWden : 0 < x*(1-2*β) := mul_pos (by linarith) (by linarith)
  have hWupper : W / (x*(1-2*β)) ≤ 8/25 := by
    refine (div_le_iff₀ hWden).2 (hW.trans ?_)
    have hdiv : 0 < (1 - 0.335) * L := mul_pos (by norm_num) (by linarith)
    apply (div_le_iff₀ hdiv).2
    have hscale : (3.29 : ℝ) * (8 + 0.001) ≤ ((8/25) * (1-2*β))*((1 - 0.335) * L) := calc
      _ ≤ ((8/25) * 0.998) * ((1 - 0.335) * 125) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hfactor (by norm_num))
        (mul_le_mul_of_nonneg_left hL (by norm_num)) (by norm_num) (by linarith)
    convert mul_le_mul_of_nonneg_right hscale (show 0 ≤ x by linarith) using 1
    ring
  have hbracket : (26/75 : ℝ) ≤ 2/3 - W/(x*(1-2*β)) := by linarith
  have hratio : (0.997 : ℝ) ≤ (1-2*β)/(1+β) := (le_div_iff₀ hβden).2 (by linarith)
  have hradical : 0.61 * (0.335 * log (log x)) ≤ sqrt (3*b/8) := calc
    _ ≤ 0.61 * sqrt b := mul_le_mul_of_nonneg_left hlead (by norm_num)
    _ ≤ sqrt (3/8) * sqrt b := mul_le_mul_of_nonneg_right
      ((le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)) (sqrt_nonneg b)
    _ = _ := by rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3/8)]; congr 1; ring
  have hlog_nonneg : 0 ≤ log (log x) := by linarith
  calc
    0.069 * sqrt x * log (log x) ≤ (0.61 * (0.335 * log (log x)) * sqrt x) *
        0.997 * (26/75) := by
      have hnum : (0.069 : ℝ) ≤ 0.61 * 0.335 * 0.997 * (26/75) := by norm_num
      calc
        _ = 0.069 * (sqrt x * log (log x)) := by ring
        _ ≤ (0.61 * 0.335 * 0.997 * (26/75)) * (sqrt x * log (log x)) :=
          mul_le_mul_of_nonneg_right hnum (mul_nonneg (sqrt_nonneg x) hlog_nonneg)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hradical (sqrt_nonneg x))
      hratio (by norm_num) (by positivity)) hbracket (by norm_num)
      (mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 0.997).trans hratio))


end OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1
-- reductions/PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.lean
-- Git blob 46ed4eb693d22e045bd3333cb62119c8fc06964b

-- Reduction PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1 of step PartitionParity.bellaiche_nicolas.even_explicit.R1.H2
-- Credit: @zepedroc

/-
# The support bound (6.10) from Hecke nilpotence and a count of integers with few prime factors

Bellaïche and Nicolas, *Parité des coefficients de formes modulaires*, Ramanujan J. 40 (2016),
proof of Theorem 5, take `b = 4 ^ m`, `k = (b - 1) / 3` with `m` minimal such that
`0.335 * log (log x) ≤ 2 ^ m`. Modulo 2, `Δ = q * T(q ^ 8)` where `T` is the series of the
triangular numbers, `T = E ^ 3` (Jacobi) and `E` is the Euler product, so that the coefficient
of `q ^ (8 * n + k)` in `Δ ^ k` is the parity of `∑ p (n - b * ω)` over the generalized
pentagonal numbers `ω` with `b * ω ≤ n`.

This file proves, with the exact constants of the step:

* the convolution inequality (6.9): the integers `n ≤ x` for which the number of such `ω` is odd
  form the intervals `[b ω_{-j}, b ω_{j+1})`; they number at least
  `(2 / 3) x - sqrt (8 b x / 3)`, each one with a vanishing coefficient yields an even value of
  `p`, and at most `sqrt (8 x / (3 b)) + 2` of them yield the same value;
* the choice of `m`, the inequality `β ≤ 0.001`, and the passage from `8 x + k` to `8.001 x`.

The two inputs of (6.10) are discharged below:

* `H1`: a non-zero coefficient of `Δ ^ ((4 ^ m - 1) / 3)` at `n` forces `n` to have fewer than
  `2 ^ (m - 1)` primes with odd exponent. This is the Nicolas and Serre theorem (C. R. Acad.
  Sci. Paris 350 (2012)) that the order of nilpotence of `Δ ^ k` under the Hecke operators
  `T_p`, `p` odd, is `n_3(k) + n_5(k) + 1`, which is `2 ^ (m - 1)` here, together with
  `a_n(f) = a_{n / p}(T_p f) + a_{n / p ^ 2}(f)`.
* `H2`: an explicit bound for the number of odd `n ≤ y` with at most `h` primes with odd
  exponent, when `h + 1 ≤ 0.335 * log (log y)`. It is elementary: Rankin's trick with
  `z = 0.335` on the squarefree part, the Chebyshev bound `θ(x) ≤ x log 4` and an upper bound
  of Mertens type for the sum of `1 / p`.

The algebraic identities (finite Jacobi triple product, Euler, Jacobi, Frobenius) are those of
the proof of `PartitionParity.bellaiche_nicolas.even.R2.H1`, by its authors.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1

open Finset Filter Real PowerSeries
open scoped Classical PowerSeries.WithPiTopology

/- ### Section 1: Finite Jacobi triple product over `ℤ[q][z]` -/

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def sigma : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : QPoly) : sigma (Polynomial.C a) = Polynomial.C a := by
  simp [sigma]

private lemma sigma_zVar : sigma zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma, zVar]

private lemma sigma_coeff (f : ZPoly) (r : ℕ) :
    (sigma f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, sigma_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  induction N with
  | zero =>
    simp [P]
    ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P
      rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, sigma_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]
      ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma P_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  induction N with
  | zero =>
    intro r hr
    simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]
      rw [hsq, map_add, map_one, map_mul]
      ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]
          congr 1
          change (P N * Polynomial.X).coeff m = _
          rcases m with _ | m
          · simp
          · simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]
        congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have hle : r - 2 ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) hle]
      · exact P_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [P_coeff_of_gt N (r - 1) (by omega), P_coeff_of_gt N _ (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
      · exact (P_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (P_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma P_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_coeff (P N) (N + m),
      show (zVar * sigma (P N)).coeff (N + m) = (sigma (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_coeff (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma P_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := P_coeff_recurrence N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    have hq_ne : qVar ^ (2 * (N - t) - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

/-- Sharp coefficient matching for `(P N).coeff (N + k) * ∏_{j=1}^N (1 - q^{2j})`:
holds whenever either `m < k^2` or `m < 2 * (N - k + 1)`. -/
private lemma P_coeff_mul_even_prod_coeff (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, P_coeff_product N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]

private lemma P_coeff_mul_even_prod_coeff_any (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have hkr : r = N + k := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond
  · set k := N - r
    have hkr : r = 2 * N - (N + k) := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr, P_coeff_symm N (N + k) (by omega)]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond

/- ### Section 2: Euler's pentagonal theorem and Jacobi's cube identity mod 2 -/

private def pentNat (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

private lemma two_mul_pentNat_even (j : ℕ) : 2 * pentNat (2 * j) = j * (3 * j + 1) := by
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold pentNat
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

private lemma two_mul_pentNat_odd (j : ℕ) : 2 * pentNat (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold pentNat
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

private lemma pentNat_step_even (j : ℕ) : pentNat (2 * j + 1) = pentNat (2 * j) + (2 * j + 1) := by
  have h1 := two_mul_pentNat_even j
  have h2 := two_mul_pentNat_odd j
  nlinarith

private lemma pentNat_step_odd (j : ℕ) : pentNat (2 * j + 2) = pentNat (2 * j + 1) + (j + 1) := by
  have h1 := two_mul_pentNat_odd j
  have h2 := two_mul_pentNat_even (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

private lemma pentNat_strictMono : StrictMono pentNat := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, pentNat_step_even]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, pentNat_step_odd]; omega

private lemma le_pentNat (i : ℕ) : i ≤ pentNat i :=
  pentNat_strictMono.id_le i

private lemma pentNat_zero : pentNat 0 = 0 := by
  have h := two_mul_pentNat_even 0
  simpa using h

private lemma pentNat_iff_int (d : ℕ) :
    (∃ i : ℕ, pentNat i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := two_mul_pentNat_even j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (pentNat (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := two_mul_pentNat_even k
      have hk' : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : (2 * pentNat (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have : (2 * pentNat (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

private noncomputable def eulerPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ i : ℕ, pentNat i = n then 1 else 0

private noncomputable def triPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then 1 else 0

private noncomputable def partPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)

private lemma coeff_map_int_zmod2 (f : QPoly) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  simp

private lemma coeff_coe_poly_ps {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  simp

private lemma P_eq_sum (N : ℕ) :
    P N = ∑ r ∈ Finset.range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [Finset.sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [P_coeff_of_gt N r (by omega)]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := Finset.mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

/-- Finite Euler pentagonal theorem over `ℤ[q]`: for `d : ℕ` and `N = 4 * d + 3`,
the coefficient of `q^d` in `∏_{m=1}^{3N} (1 - q^m)` matches the signed pentagonal indicator. -/
private lemma euler_pentagonal_fin_int (d : ℕ) :
    let N := 4 * d + 3
    ((∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d : ZMod 2) =
      if ∃ i : ℕ, pentNat i = d then 1 else 0 := by
  intro N
  set φ : ZPoly →+* QPoly :=
    Polynomial.eval₂RingHom (Polynomial.expand ℤ 3) (-qVar)
  have hφ_C (a : QPoly) : φ (Polynomial.C a) = Polynomial.expand ℤ 3 a := by
    simp [φ]
  have hφ_z : φ zVar = -qVar := by
    simp [φ, zVar]
  have hφ_P : φ (P N) = (-qVar) ^ N *
      ∏ k ∈ Finset.range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))) := by
    unfold P
    rw [map_prod, show (-qVar : QPoly) ^ N = ∏ _k ∈ Finset.range N, (-qVar) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 3 (qVar ^ (2 * k + 1)) = qVar ^ (6 * k + 3) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]
      congr 1; ring
    rw [hexp]
    have h1 : qVar ^ (6 * k + 4) = qVar ^ (6 * k + 3) * qVar := by rw [← pow_succ]
    have h2 : qVar ^ (6 * k + 3) = qVar * qVar ^ (6 * k + 2) := by rw [← pow_succ']
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 3 evenProd =
      ∏ j ∈ Finset.range N, (1 - qVar ^ (6 * j + 6)) := by
    dsimp only [evenProd]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    congr 2; ring
  have hLHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) := by
    rw [hexp_even, hφ_P]
    have hmerge : (∏ j ∈ Finset.range N, (1 - qVar ^ (6 * j + 6))) *
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
        ∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      have h3 : ∀ M : ℕ,
          (∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
          (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
          ∏ m ∈ Finset.range (3 * M), (1 - qVar ^ (2 * (m + 1))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ,
            show 3 * (M + 1) = 3 * M + 3 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
          calc _ = ((∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
                    (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))))) *
                    ((1 - qVar ^ (6 * M + 2)) * (1 - qVar ^ (6 * M + 4)) *
                      (1 - qVar ^ (6 * M + 6))) := by ring
            _ = _ := by
                rw [ih]
                have e1 : 2 * (3 * M + 1) = 6 * M + 2 := by omega
                have e2 : 2 * (3 * M + 1 + 1) = 6 * M + 4 := by omega
                have e3 : 2 * (3 * M + 2 + 1) = 6 * M + 6 := by omega
                rw [e1, e2, e3]; ring
      exact h3 N
    have hexp2 : Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) =
        ∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, ← hmerge]; ring
  have hRHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul]; ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N *
      Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1)))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, ← mul_assoc, mul_comm _ (Polynomial.C _), mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      rw [Polynomial.coeff_expand (by omega : 0 < 3)]
      by_cases hdvd : 3 ∣ (N + 2 * d - r)
      · rw [if_pos hdvd]
        set m := (N + 2 * d - r) / 3
        have hm3 : 3 * m = N + 2 * d - r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : m ≤ 2 * d + 1 := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
        change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd]
        rw [if_neg]
        intro heq
        apply hdvd
        exact ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ i : ℕ, pentNat i = d
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := (pentNat_iff_int d).mp hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k)
        rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 4 * (d : ℤ) + 3 := by dsimp only [N]; push_cast; ring
      have hbound : (k.natAbs : ℤ) ≤ (N : ℤ) := by nlinarith only [hk, h2, h0, hle1, hle2, hN]
      exact_mod_cast hbound
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by
      rw [Finset.mem_range]; omega
    have hr₀_cond : 3 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by
        rw [hr₀_eq]; simp
      rw [h1]
      zify
      rw [sq_abs, hr₀_eq]
      linarith
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r hr hne
      rw [if_neg]
      intro hcond
      apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (3 * k' + 1) = 2 * (d : ℤ) := by
        have hz : (3 * k'.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢
        nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (3 * (k' + k) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · omega
      · omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [if_neg]
    intro hcond
    apply hex
    rw [pentNat_iff_int]
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (3 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by
      exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

/-- Finite Jacobi cube identity over `ℤ[q]`: for `d : ℕ` and `N = 6 * d + 5`,
the coefficient of `q^d` in `(∏_{m=1}^N (1 - q^m))^3` mod 2 is the triangular number indicator. -/
private lemma jacobi_cube_fin_int (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : ZPoly →+* ZPoly :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : QPoly) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : ZPoly :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ Finset.range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Finset.Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P
    rw [map_prod]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      have h1 : qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) := by
        rw [pow_add, pow_two]; ring
      have h2 : qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) := by rw [pow_succ']
      rw [h1, h2]
      simp only [Polynomial.C_mul, Polynomial.C_neg]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
    conv_lhs =>
      arg 2
      rw [hsplit, Finset.prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]
    ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]
    simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : QPoly) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ Finset.range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Finset.Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : QPoly) ^ (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Finset.range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : QPoly) * (1 - qVar ^ (2 * (j + 1))) := by
        intro j _; simp [zVar]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp
    ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : QPoly) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']
        ring
      calc evenProd * -((-1 : QPoly) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : QPoly) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]
        conv_lhs => rw [← hN1]
        rw [Finset.prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : QPoly) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left
          have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₂_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ Finset.range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2
      rw [if_neg]
      intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb
      · apply h1; omega
      · apply h2; omega
    have hpair : ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range (2 * N + 1) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro hcond
    apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega

private lemma eulerPS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      eulerPS.coeff d := by
  set N := 4 * d + 3
  set L := max M (3 * N)
  have hpoly : ∀ K : ℕ,
      (∏ m ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))) =
      ((∏ m ∈ Finset.range K, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]
      simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ m ∈ Finset.range K₂, (1 - qVar ^ (m + 1))).coeff d) =
      ((∏ m ∈ Finset.range K₁, (1 - qVar ^ (m + 1))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : Finset.range K₂ = Finset.range K₁ ∪ Finset.Ico K₁ K₂ := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Ico K₁ K₂) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj]
    exact coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun m => m + 1) d
      (fun m hm => by simp only [Finset.mem_Ico] at hm; omega) _
  rw [hpoly M, coeff_coe_poly_ps, coeff_map_int_zmod2]
  have h1 := htrim M L hM (le_max_left _ _)
  have h2 := htrim (3 * N) L (by omega) (le_max_right _ _)
  rw [← h1, h2]
  simpa [eulerPS] using euler_pentagonal_fin_int d

private lemma coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma eulerPS_cube_eq_triPS : eulerPS ^ 3 = triPS := by
  apply PowerSeries.ext
  intro d
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, eulerPS.coeff m = P_N.coeff m := fun m hm =>
    (eulerPS_eq_prod_coeff m N (by omega)).symm
  have h2 : ∀ m ≤ d, (eulerPS * eulerPS).coeff m = (P_N * P_N).coeff m := fun m hm =>
    coeff_mul_eq_of_le (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (eulerPS ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_le h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]
      induction N with
      | zero => simp
      | succ K ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]
        simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, coeff_coe_poly_ps, coeff_map_int_zmod2]
  simpa [triPS] using jacobi_cube_fin_int d

private lemma partPS_mul_eulerPS : partPS * eulerPS = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hgen : partPS = Nat.Partition.genFun (fun _ _ => (1 : ZMod 2)) := by
    apply PowerSeries.ext
    intro n
    simp [partPS, Nat.Partition.coeff_genFun, Nat.partitionNumber]
  let f : ℕ → PowerSeries (ZMod 2) :=
    fun i => 1 + ∑' j, (1 : ZMod 2) • (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))
  have hf_coeff (i m : ℕ) : (f i).coeff m = if (i + 1) ∣ m then 1 else 0 := by
    dsimp only [f]
    rw [map_add, (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ZMod 2)) i).map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff _ _)]
    rcases m with _ | m
    · simp only [PowerSeries.coeff_one, ↓reduceIte, dvd_zero]
      simp
    · simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add]
      by_cases hd : (i + 1) ∣ (m + 1)
      · rw [if_pos hd]
        obtain ⟨q, hq⟩ := hd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq
          · omega
        rw [tsum_eq_single (q - 1)]
        · rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_pos]
          rw [Nat.sub_add_cancel hqpos, ← hq]
        · intro b hb
          rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
          intro heq
          apply hb
          have : (i + 1) * q = (i + 1) * (b + 1) := by omega
          have hqb := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) this
          omega
      · rw [if_neg hd]
        have h0 : ∀ j : ℕ, ((1 : ZMod 2) •
            (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff (m + 1) = 0 := by
          intro j
          rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
          intro heq
          exact hd ⟨j + 1, heq⟩
        rw [tsum_congr h0, tsum_zero]
  have hf_inv (i : ℕ) : f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1)) = 1 := by
    apply PowerSeries.ext
    intro m
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', hf_coeff]
    by_cases hm : i + 1 ≤ m
    · rw [if_pos hm, hf_coeff]
      have hdvd : (i + 1) ∣ m ↔ (i + 1) ∣ (m - (i + 1)) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hq1 : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          rw [Nat.mul_sub, mul_one, ← hq]
        · rintro ⟨q, hq⟩
          exact ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hm]⟩
      simp only [hdvd, sub_self, PowerSeries.coeff_one, if_neg (by omega : m ≠ 0)]
    · rw [if_neg hm, sub_zero, PowerSeries.coeff_one]
      have hdvd : (i + 1) ∣ m ↔ m = 0 := by
        constructor
        · intro h
          rcases m with _ | m
          · rfl
          · exfalso; exact hm (Nat.le_of_dvd (Nat.succ_pos m) h)
        · rintro rfl; exact dvd_zero _
      simp only [hdvd]
  have hprod := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ZMod 2))
  rw [← hgen] at hprod
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  apply PowerSeries.ext
  intro d
  have hev : ∀ m ∈ Finset.range (d + 1),
      ∃ s₀ : Finset ℕ, ∀ s : Finset ℕ, s₀ ⊆ s → (∏ i ∈ s, f i).coeff m = partPS.coeff m := by
    intro m _
    have hm := (tendsto_nhds.mp (hprod m)) {partPS.coeff m} (isOpen_discrete _) (Set.mem_singleton _)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hm
    exact ⟨s₀, fun s hs => Set.mem_singleton_iff.mp (hs₀ s hs)⟩
  choose s₀ hs₀ using hev
  let S : Finset ℕ := (Finset.range (d + 1)).attach.biUnion (fun m => s₀ m.1 m.2)
  let N : ℕ := max d (S.sup id + 1)
  have hrange : ∀ (m : ℕ) (hm : m ∈ Finset.range (d + 1)), s₀ m hm ⊆ Finset.range N := by
    intro m hm x hx
    rw [Finset.mem_range]
    have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, hx⟩
    have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hxS
    omega
  have hP_agree : ∀ m ≤ d, partPS.coeff m = (∏ i ∈ Finset.range N, f i).coeff m := by
    intro m hm
    have hm' : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    exact (hs₀ m hm' (Finset.range N) (hrange m hm')).symm
  have hE_agree : ∀ m ≤ d, eulerPS.coeff m =
      (∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m := by
    intro m hm
    exact (eulerPS_eq_prod_coeff m N (by omega)).symm
  rw [coeff_mul_eq_of_le hP_agree hE_agree, ← Finset.prod_mul_distrib]
  have hone : ∏ i ∈ Finset.range N, (f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))) = 1 :=
    Finset.prod_eq_one fun i _ => hf_inv i
  rw [hone]

/- ### Section 3: Frobenius, expansion, and the mod-2 partition convolution -/

private noncomputable def expandPS (s : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if s ∣ n then f.coeff (n / s) else 0

private lemma coeff_expandPS (s : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (expandPS s f).coeff n = if s ∣ n then f.coeff (n / s) else 0 := by
  simp [expandPS]

private lemma expandPS_one (s : ℕ) (hs : 0 < s) : expandPS s 1 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n)]
    split_ifs with hd hdiv0
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have hqne : q ≠ 0 := by rintro rfl; simp at hq
      have hdiv : (n + 1) / s = q := by rw [hq, Nat.mul_div_cancel_left q hs]
      omega
    · rfl
    · rfl

private lemma expandPS_mul (s : ℕ) (hs : 0 < s) (f g : PowerSeries (ZMod 2)) :
    expandPS s (f * g) = expandPS s f * expandPS s g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS]
  by_cases hd : s ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (s * p.1, s * p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : s * p₁.1 = s * p₂.1 := congrArg Prod.fst h
      have h2 : s * p₁.2 = s * p₂.2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs h1) (Nat.eq_of_mul_eq_mul_left hs h2)
    have hsub : (Finset.HasAntidiagonal.antidiagonal q).image emb ⊆
        Finset.HasAntidiagonal.antidiagonal (s * q) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp only [emb]
      rw [← mul_add, hsum]
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [emb]
      rw [coeff_expandPS, coeff_expandPS, if_pos (dvd_mul_right s p.1),
        if_pos (dvd_mul_right s p.2), Nat.mul_div_cancel_left p.1 hs,
        Nat.mul_div_cancel_left p.2 hs]
    · intro p hp hnot
      rw [coeff_expandPS, coeff_expandPS]
      by_cases h1 : s ∣ p.1
      · by_cases h2 : s ∣ p.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hab : a + b = q := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_add, ← ha, ← hb, hsum])
          exact Finset.mem_image.mpr ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hab,
            Prod.ext ha.symm hb.symm⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_expandPS, coeff_expandPS]
    by_cases h1 : s ∣ p.1
    · have h2 : ¬ s ∣ p.2 := by
        intro h2
        apply hd
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        exact dvd_add h1 h2
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma expandPS_pow (s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) (m : ℕ) :
    expandPS s (f ^ m) = (expandPS s f) ^ m := by
  induction m with
  | zero => simp [expandPS_one s hs]
  | succ m ih => rw [pow_succ, pow_succ, expandPS_mul s hs, ih]

private lemma expandPS_comp (r s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) :
    expandPS s (expandPS r f) = expandPS (r * s) f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS, coeff_expandPS, coeff_expandPS]
  by_cases h1 : s ∣ n
  · rw [if_pos h1]
    by_cases h2 : r ∣ n / s
    · rw [if_pos h2]
      have h12 : r * s ∣ n := by
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        rw [ha, Nat.mul_div_cancel_left a hs] at hb
        exact ⟨b, by rw [ha, hb]; ring⟩
      rw [if_pos h12, Nat.div_div_eq_div_mul, mul_comm s r]
    · rw [if_neg h2]
      have hnot : ¬ r * s ∣ n := by
        intro h12
        apply h2
        obtain ⟨c, hc⟩ := h12
        refine ⟨c, ?_⟩
        have : n = s * (r * c) := by rw [hc]; ring
        rw [this, Nat.mul_div_cancel_left _ hs]
      rw [if_neg hnot]
  · rw [if_neg h1]
    have hnot : ¬ r * s ∣ n := fun h => h1 (dvd_of_mul_left_dvd h)
    rw [if_neg hnot]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma pow_two_eq_expandPS (f : PowerSeries (ZMod 2)) : f ^ 2 = expandPS 2 f := by
  apply PowerSeries.ext
  intro n
  rw [sq, PowerSeries.coeff_mul, coeff_expandPS]
  let S := Finset.HasAntidiagonal.antidiagonal n
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hpart : S = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change (∑ p ∈ S, f.coeff p.1 * f.coeff p.2) = _
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : (∑ p ∈ Sgt, f.coeff p.1 * f.coeff p.2) = ∑ p ∈ Slt, f.coeff p.1 * f.coeff p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [Finset.mem_coe, Sgt, Slt, S, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _
      simp [mul_comm]
  rw [hswap, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨q, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hseq : Seq = {(q, q)} := by
      ext p
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact h2 ⟨p.1, by omega⟩
    rw [hseq, Finset.sum_empty]

private lemma pow_two_pow_eq_expandPS (f : PowerSeries (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = expandPS (2 ^ r) f := by
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro n
    simp [expandPS]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, pow_two_eq_expandPS, expandPS_comp (2 ^ r) 2 (by omega)]

noncomputable def deltaPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0

private lemma deltaPS_eq : deltaPS = PowerSeries.X * expandPS 8 (eulerPS ^ 3) := by
  rw [eulerPS_cube_eq_triPS]
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · simp [deltaPS]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_expandPS]
    simp only [deltaPS, PowerSeries.coeff_mk, triPS]
    have hiff : ((n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1) ↔
        (8 ∣ n ∧ ∃ m : ℕ, m * (m + 1) / 2 = n / 8) := by
      constructor
      · rintro ⟨hodd, hsq⟩
        set s := (n + 1).sqrt
        have hsodd : s % 2 = 1 := by
          by_contra hev
          have h0 : s % 2 = 0 := by omega
          have : s ^ 2 % 2 = 0 := by
            obtain ⟨a, ha⟩ : ∃ a, s = 2 * a := ⟨s / 2, by omega⟩
            rw [ha, show (2 * a) ^ 2 = 2 * (2 * a * a) by ring]; omega
          omega
        set m := s / 2
        have hsm : s = 2 * m + 1 := by omega
        have hn : n = 4 * (m * (m + 1)) := by
          have : (2 * m + 1) ^ 2 = n + 1 := by rwa [← hsm]
          nlinarith
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : n = 8 * (m * (m + 1) / 2) := by omega
        exact ⟨⟨m * (m + 1) / 2, hn8⟩, ⟨m, by rw [hn8, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
      · rintro ⟨h8, m, hm⟩
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : 8 * (n / 8) = n := Nat.mul_div_cancel' h8
        have hn : n + 1 = (2 * m + 1) ^ 2 := by nlinarith
        rw [hn]
        refine ⟨by omega, ?_⟩
        rw [show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) by ring, Nat.sqrt_eq]
        ring
    by_cases h1 : (n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1
    · rw [if_pos h1]
      obtain ⟨h8, hm⟩ := hiff.mp h1
      rw [if_pos h8, if_pos hm]
    · rw [if_neg h1]
      by_cases h8 : 8 ∣ n
      · rw [if_pos h8]
        have hnotm : ¬ ∃ m : ℕ, m * (m + 1) / 2 = n / 8 := fun hm => h1 (hiff.mpr ⟨h8, hm⟩)
        rw [if_neg hnotm]
      · rw [if_neg h8]

private lemma deltaPS_pow_eq (t : ℕ) :
    let k := (4 ^ t - 1) / 3
    deltaPS ^ k =
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
        expandPS 8 (partPS * expandPS (4 ^ t) eulerPS) := by
  intro k
  have h3dvd : 3 ∣ 4 ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
      have heq : 4 ^ (t + 1) - 1 = 4 * (4 ^ t - 1) + 3 := by
        rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have h3k : 3 * k + 1 = 4 ^ t := by
    have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
    have := Nat.mul_div_cancel' h3dvd
    omega
  have hpow4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    rw [pow_mul]; norm_num
  have hstep1 : expandPS 8 eulerPS * deltaPS ^ k =
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ k * expandPS 8 (expandPS (4 ^ t) eulerPS) := by
    rw [deltaPS_eq, expandPS_pow 8 (by omega) eulerPS 3, mul_pow, ← pow_mul, mul_left_comm,
      ← pow_succ', h3k, hpow4, pow_two_pow_eq_expandPS, ← hpow4,
      expandPS_comp 8 (4 ^ t) (by positivity),
      expandPS_comp (4 ^ t) 8 (by omega), mul_comm (4 ^ t) 8]
  have hinv : expandPS 8 partPS * expandPS 8 eulerPS = 1 := by
    rw [← expandPS_mul 8 (by omega), partPS_mul_eulerPS, expandPS_one 8 (by omega)]
  calc deltaPS ^ k
      = 1 * deltaPS ^ k := (one_mul _).symm
    _ = expandPS 8 partPS * (expandPS 8 eulerPS * deltaPS ^ k) := by rw [← hinv, mul_assoc]
    _ = expandPS 8 partPS * ((PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          expandPS 8 (expandPS (4 ^ t) eulerPS)) := by rw [hstep1]
    _ = (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          (expandPS 8 partPS * expandPS 8 (expandPS (4 ^ t) eulerPS)) := by ring
    _ = (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          expandPS 8 (partPS * expandPS (4 ^ t) eulerPS) := by
        rw [← expandPS_mul 8 (by omega)]

private def pentIdx (D2 n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i => D2 * pentNat i ≤ n)

private lemma mem_pentIdx_iff {D2 n i : ℕ} (hD2 : 1 ≤ D2) :
    i ∈ pentIdx D2 n ↔ D2 * pentNat i ≤ n := by
  simp only [pentIdx, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  have hi : i ≤ pentNat i := le_pentNat i
  have h1 : pentNat i ≤ D2 * pentNat i := Nat.le_mul_of_pos_left _ hD2
  omega

private lemma coeff_deltaPS_pow_conv (t n : ℕ) :
    let k := (4 ^ t - 1) / 3
    (deltaPS ^ k).coeff (8 * n + k) =
      ∑ i ∈ pentIdx (4 ^ t) n, (Nat.partitionNumber (n - 4 ^ t * pentNat i) : ZMod 2) := by
  intro k
  have hD2 : 0 < 4 ^ t := by positivity
  rw [deltaPS_pow_eq t, show 8 * n + k = k + 8 * n by omega,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega), show k + 8 * n - k = 8 * n by omega,
    coeff_expandPS, if_pos (dvd_mul_right 8 n), Nat.mul_div_cancel_left n (by omega),
    PowerSeries.coeff_mul]
  let emb : ℕ → ℕ × ℕ := fun i => (n - 4 ^ t * pentNat i, 4 ^ t * pentNat i)
  have hemb_inj : Set.InjOn emb (pentIdx (4 ^ t) n : Set ℕ) := by
    intro i₁ _ i₂ _ h
    have h2 : 4 ^ t * pentNat i₁ = 4 ^ t * pentNat i₂ := congrArg Prod.snd h
    exact pentNat_strictMono.injective (Nat.eq_of_mul_eq_mul_left hD2 h2)
  have hsub : (pentIdx (4 ^ t) n).image emb ⊆ Finset.HasAntidiagonal.antidiagonal n := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hle : 4 ^ t * pentNat i ≤ n := (mem_pentIdx_iff hD2).mp hi
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only [emb]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [emb]
    rw [coeff_expandPS, if_pos (dvd_mul_right (4 ^ t) (pentNat i)),
      Nat.mul_div_cancel_left _ hD2]
    simp only [partPS, eulerPS, PowerSeries.coeff_mk]
    rw [if_pos ⟨i, rfl⟩, mul_one]
  · intro p hp hnot
    rw [coeff_expandPS]
    by_cases hd : 4 ^ t ∣ p.2
    · rw [if_pos hd]
      simp only [eulerPS, PowerSeries.coeff_mk]
      by_cases hex : ∃ i : ℕ, pentNat i = p.2 / 4 ^ t
      · exfalso
        obtain ⟨i, hi⟩ := hex
        have hp2 : 4 ^ t * pentNat i = p.2 := by
          rw [hi]; exact Nat.mul_div_cancel' hd
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hle : 4 ^ t * pentNat i ≤ n := by omega
        apply hnot
        refine Finset.mem_image.mpr ⟨i, (mem_pentIdx_iff hD2).mpr hle, ?_⟩
        exact Prod.ext (by dsimp only [emb]; omega) hp2
      · rw [if_neg hex, mul_zero]
    · rw [if_neg hd, mul_zero]

private lemma exists_even_of_coeff_zero_odd_card {t n : ℕ}
    (hzero : (deltaPS ^ ((4 ^ t - 1) / 3)).coeff (8 * n + (4 ^ t - 1) / 3) = 0)
    (hodd : Odd (pentIdx (4 ^ t) n).card) :
    ∃ i ∈ pentIdx (4 ^ t) n, Even (Nat.partitionNumber (n - 4 ^ t * pentNat i)) := by
  by_contra hno
  push Not at hno
  have hconv := coeff_deltaPS_pow_conv t n
  dsimp only at hconv
  rw [hzero] at hconv
  have hall1 : ∀ i ∈ pentIdx (4 ^ t) n,
      (Nat.partitionNumber (n - 4 ^ t * pentNat i) : ZMod 2) = 1 := by
    intro i hi
    have hodd_p : Odd (Nat.partitionNumber (n - 4 ^ t * pentNat i)) :=
      Nat.not_even_iff_odd.mp (hno i hi)
    obtain ⟨m, hm⟩ := hodd_p
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one] at hconv
  obtain ⟨m, hm⟩ := hodd
  rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hconv
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add] at hconv
  exact zero_ne_one hconv

/- ### Section 4: the sharp form of the convolution inequality (6.9) -/

private lemma delta_mk_eq (inst : ∀ n : ℕ, Decidable (∃ m : ℕ, Odd m ∧ n = m ^ 2)) :
    (PowerSeries.mk fun n : ℕ =>
      @ite (ZMod 2) (∃ m : ℕ, Odd m ∧ n = m ^ 2) (inst n) 1 0) = deltaPS := by
  apply PowerSeries.ext
  intro n
  simp only [deltaPS, PowerSeries.coeff_mk]
  have hiff : (∃ m : ℕ, Odd m ∧ n = m ^ 2) ↔ (n % 2 = 1 ∧ n.sqrt ^ 2 = n) := by
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Nat.odd_iff.mp hm.pow, by rw [Nat.sqrt_eq']⟩
    · rintro ⟨hodd, hsq⟩
      refine ⟨n.sqrt, ?_, hsq.symm⟩
      rcases Nat.even_or_odd n.sqrt with he | ho
      · exfalso
        have hev : Even (n.sqrt ^ 2) := (Nat.even_pow.mpr ⟨he, by norm_num⟩)
        rw [hsq] at hev
        exact (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hodd)) hev
      · exact ho
  by_cases h : ∃ m : ℕ, Odd m ∧ n = m ^ 2
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma three_mul_k_add_one (t : ℕ) : 3 * ((4 ^ t - 1) / 3) + 1 = 4 ^ t := by
  have h3dvd : 3 ∣ 4 ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
      have heq : 4 ^ (t + 1) - 1 = 4 * (4 ^ t - 1) + 3 := by
        rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
  have := Nat.mul_div_cancel' h3dvd
  omega

lemma odd_of_coeff_deltaPS_pow_ne_zero {t n : ℕ} (ht : 1 ≤ t)
    (h : PowerSeries.coeff n (deltaPS ^ ((4 ^ t - 1) / 3)) ≠ 0) : Odd n := by
  have hk := deltaPS_pow_eq t
  dsimp only at hk
  rw [hk, PowerSeries.coeff_X_pow_mul'] at h
  have h3k : 3 * ((4 ^ t - 1) / 3) + 1 = 4 ^ t := three_mul_k_add_one t
  obtain ⟨c, hc⟩ : 4 ∣ 4 ^ t := dvd_pow_self 4 (by omega)
  by_cases hkn : (4 ^ t - 1) / 3 ≤ n
  · rw [if_pos hkn, coeff_expandPS] at h
    by_cases h8 : 8 ∣ n - (4 ^ t - 1) / 3
    · obtain ⟨j, hj⟩ := h8
      rw [Nat.odd_iff]
      omega
    · rw [if_neg h8] at h
      exact absurd rfl h
  · rw [if_neg hkn] at h
    exact absurd rfl h

private lemma pentIdx_eq_range {D2 n j : ℕ} (hD2 : 0 < D2) (h1 : D2 * pentNat (2 * j) ≤ n)
    (h2 : n < D2 * pentNat (2 * j + 1)) : pentIdx D2 n = Finset.range (2 * j + 1) := by
  ext i
  rw [mem_pentIdx_iff hD2, Finset.mem_range]
  constructor
  · intro hle
    by_contra hge
    have hge' : 2 * j + 1 ≤ i := by omega
    have hmono : pentNat (2 * j + 1) ≤ pentNat i := pentNat_strictMono.monotone hge'
    have : D2 * pentNat (2 * j + 1) ≤ D2 * pentNat i := Nat.mul_le_mul_left D2 hmono
    omega
  · intro hlt
    have hmono : pentNat i ≤ pentNat (2 * j) := pentNat_strictMono.monotone (by omega)
    have : D2 * pentNat i ≤ D2 * pentNat (2 * j) := Nat.mul_le_mul_left D2 hmono
    omega

private lemma sum_odd_range (J : ℕ) : (∑ j ∈ Finset.range J, (2 * j + 1)) = J ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma odd_count_caseA {x D Jr P0 Nxr card : ℝ} (hD : 0 < D) (hJ : 0 ≤ Jr) (hx : 0 < x)
    (hp0 : 2 * P0 = Jr * (3 * Jr + 1)) (hle : D * P0 ≤ x) (hlt : x < Nxr + 1)
    (hcard : card + D * P0 = D * Jr ^ 2 + (Nxr + 1)) :
    2 / 3 * x - Real.sqrt (8 * D * x / 3) ≤ card := by
  have e : 2 * (D * P0) = 3 * (D * Jr ^ 2) + D * Jr := by
    rw [show 2 * (D * P0) = D * (2 * P0) by ring, hp0]; ring
  have hDJ : 0 ≤ D * Jr := mul_nonneg hD.le hJ
  have hDJ2 : 0 ≤ D * Jr ^ 2 := mul_nonneg hD.le (sq_nonneg Jr)
  have hs : D * Jr / 3 ≤ Real.sqrt (8 * D * x / 3) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : D * (D * P0) ≤ D * x := mul_le_mul_of_nonneg_left hle hD.le
    have e2 : 2 * (D * (D * P0)) = 3 * (D ^ 2 * Jr ^ 2) + D ^ 2 * Jr := by
      rw [show 2 * (D * (D * P0)) = D ^ 2 * (2 * P0) by ring, hp0]; ring
    have h2 : 0 ≤ D ^ 2 * Jr ^ 2 := by positivity
    have h3 : 0 ≤ D ^ 2 * Jr := by positivity
    have e3 : (D * Jr / 3) ^ 2 = D ^ 2 * Jr ^ 2 / 9 := by ring
    have e4 : 8 * D * x / 3 = 8 / 3 * (D * x) := by ring
    rw [e3, e4]
    linarith
  linarith

private lemma odd_count_caseB {x D Jr P1 P2 card : ℝ} (hD : 0 < D) (hJ : 0 ≤ Jr) (hx : 0 < x)
    (hp1 : 2 * P1 = (Jr + 1) * (3 * Jr + 2)) (hp2 : 2 * P2 = (Jr + 1) * (3 * (Jr + 1) + 1))
    (hle : D * P1 ≤ x) (hlt : x < D * P2) (hcard : card = D * Jr ^ 2 + D * (2 * Jr + 1)) :
    2 / 3 * x - Real.sqrt (8 * D * x / 3) ≤ card := by
  have e : 2 * (D * P2) = 3 * (D * Jr ^ 2) + 7 * (D * Jr) + 4 * D := by
    rw [show 2 * (D * P2) = D * (2 * P2) by ring, hp2]; ring
  have hDJ : 0 ≤ D * Jr := mul_nonneg hD.le hJ
  have hDJ2 : 0 ≤ D * Jr ^ 2 := mul_nonneg hD.le (sq_nonneg Jr)
  have hs : (D * Jr + D) / 3 ≤ Real.sqrt (8 * D * x / 3) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : D * (D * P1) ≤ D * x := mul_le_mul_of_nonneg_left hle hD.le
    have e2 : 2 * (D * (D * P1)) = 3 * (D ^ 2 * Jr ^ 2) + 5 * (D ^ 2 * Jr) + 2 * D ^ 2 := by
      rw [show 2 * (D * (D * P1)) = D ^ 2 * (2 * P1) by ring, hp1]; ring
    have h2 : 0 ≤ D ^ 2 * Jr ^ 2 := by positivity
    have h3 : 0 ≤ D ^ 2 * Jr := by positivity
    have h4 : 0 ≤ D ^ 2 := by positivity
    have e3 : ((D * Jr + D) / 3) ^ 2 = D ^ 2 * Jr ^ 2 / 9 + 2 * (D ^ 2 * Jr) / 9 + D ^ 2 / 9 := by
      ring
    have e4 : 8 * D * x / 3 = 8 / 3 * (D * x) := by ring
    rw [e3, e4]
    linarith
  rw [hcard]
  have e5 : D * (2 * Jr + 1) = 2 * (D * Jr) + D := by ring
  rw [e5]
  linarith

private lemma two_J_le {x D Jr P0 : ℝ} (hD : 0 < D) (hJ : 0 ≤ Jr) (hx : 0 < x)
    (hp0 : 2 * P0 = Jr * (3 * Jr + 1)) (hle : D * P0 ≤ x) :
    2 * Jr ≤ Real.sqrt (8 * x / (3 * D)) := by
  have e : 2 * (D * P0) = 3 * (D * Jr ^ 2) + D * Jr := by
    rw [show 2 * (D * P0) = D * (2 * P0) by ring, hp0]; ring
  have hDJ : 0 ≤ D * Jr := mul_nonneg hD.le hJ
  rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  have e3 : (2 * Jr) ^ 2 * (3 * D) = 12 * (D * Jr ^ 2) := by ring
  rw [e3]
  linarith

set_option maxHeartbeats 1000000 in
lemma conv_sharp (x : ℝ) (t : ℕ) (hx_pos : 0 < x) :
    (2 / 3 : ℝ) * x - Real.sqrt (8 * (4 : ℝ) ^ t * x / 3) -
      ({n : ℕ | (n : ℝ) ≤ 8 * x + (((4 ^ t - 1) / 3 : ℕ) : ℝ) ∧
        PowerSeries.coeff n (deltaPS ^ ((4 ^ t - 1) / 3)) ≠ 0}.ncard : ℝ) ≤
    ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) *
      (Real.sqrt (8 * x / (3 * (4 : ℝ) ^ t)) + 2) := by
  have hcast : (((4 : ℕ) ^ t : ℕ) : ℝ) = (4 : ℝ) ^ t := by
    rw [Nat.cast_pow]; norm_num
  rw [← hcast]
  set D2 : ℕ := 4 ^ t with hD2_def
  set k : ℕ := (D2 - 1) / 3 with hk_def
  have hD2_pos : 0 < D2 := by positivity
  set Nx : ℕ := ⌊x⌋₊
  have hNx_le : (Nx : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_Nx1 : x < (Nx : ℝ) + 1 := Nat.lt_floor_add_one x
  let SJ : Finset ℕ := (Finset.range (Nx + 1)).filter (fun j => D2 * pentNat (2 * j) ≤ Nx)
  have hSJ_ne : SJ.Nonempty := ⟨0, by simp [SJ, pentNat_zero]⟩
  set J : ℕ := SJ.max' hSJ_ne
  have hJ_mem : J ∈ SJ := Finset.max'_mem SJ hSJ_ne
  have hJ_le : D2 * pentNat (2 * J) ≤ Nx := (Finset.mem_filter.mp hJ_mem).2
  have hJ_gt : Nx < D2 * pentNat (2 * (J + 1)) := by
    by_contra hle
    have hle' : D2 * pentNat (2 * (J + 1)) ≤ Nx := by omega
    have hJ1_mem : J + 1 ∈ SJ := by
      rw [Finset.mem_filter, Finset.mem_range]
      have h1 : J + 1 ≤ pentNat (2 * (J + 1)) := by
        have := le_pentNat (2 * (J + 1)); omega
      have h2 : pentNat (2 * (J + 1)) ≤ D2 * pentNat (2 * (J + 1)) :=
        Nat.le_mul_of_pos_left _ hD2_pos
      exact ⟨by omega, hle'⟩
    have hmax := Finset.le_max' SJ (J + 1) hJ1_mem
    omega
  set U : ℕ := min (Nx + 1) (D2 * pentNat (2 * J + 1)) with hU_def
  have hU_le1 : U ≤ Nx + 1 := min_le_left _ _
  have hU_le2 : U ≤ D2 * pentNat (2 * J + 1) := min_le_right _ _
  have hU_ge : D2 * pentNat (2 * J) ≤ U := by
    apply le_min
    · omega
    · exact Nat.mul_le_mul_left D2 (pentNat_strictMono.monotone (by omega))
  let B : ℕ → Finset ℕ := fun j =>
    Finset.Ico (D2 * pentNat (2 * j)) (D2 * pentNat (2 * j + 1))
  let O1 : Finset ℕ := (Finset.range J).biUnion B
  let O2 : Finset ℕ := Finset.Ico (D2 * pentNat (2 * J)) U
  let O : Finset ℕ := O1 ∪ O2
  have hB_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [B, Finset.mem_Ico] at hn1 hn2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : pentNat (2 * j₁ + 1) < pentNat (2 * j₂) :=
        pentNat_strictMono (by omega)
      have : D2 * pentNat (2 * j₁ + 1) < D2 * pentNat (2 * j₂) :=
        Nat.mul_lt_mul_of_pos_left hmono hD2_pos
      omega
    · have hmono : pentNat (2 * j₂ + 1) < pentNat (2 * j₁) :=
        pentNat_strictMono (by omega)
      have : D2 * pentNat (2 * j₂ + 1) < D2 * pentNat (2 * j₁) :=
        Nat.mul_lt_mul_of_pos_left hmono hD2_pos
      omega
  have hO1_card : O1.card = D2 * J ^ 2 := by
    dsimp only [O1]
    rw [Finset.card_biUnion hB_disj]
    have hB_card : ∀ j ∈ Finset.range J, (B j).card = D2 * (2 * j + 1) := by
      intro j _
      dsimp only [B]
      rw [Nat.card_Ico, pentNat_step_even, mul_add]
      omega
    rw [Finset.sum_congr rfl hB_card, ← Finset.mul_sum, sum_odd_range]
  have hO2_card : O2.card = U - D2 * pentNat (2 * J) := Nat.card_Ico _ _
  have hO12_disj : Disjoint O1 O2 := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    obtain ⟨j, hj, hnB⟩ := Finset.mem_biUnion.mp hn1
    have hjJ : j < J := Finset.mem_range.mp hj
    simp only [B, Finset.mem_Ico] at hnB
    simp only [O2, Finset.mem_Ico] at hn2
    have hpent_le : pentNat (2 * j + 1) ≤ pentNat (2 * J) :=
      pentNat_strictMono.monotone (by omega)
    have : D2 * pentNat (2 * j + 1) ≤ D2 * pentNat (2 * J) :=
      Nat.mul_le_mul_left D2 hpent_le
    omega
  have hO_card : O.card = D2 * J ^ 2 + (U - D2 * pentNat (2 * J)) := by
    dsimp only [O]
    rw [Finset.card_union_of_disjoint hO12_disj, hO1_card, hO2_card]
  have hO_sub : ∀ n ∈ O, n ≤ Nx ∧ Odd (pentIdx D2 n).card := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn1 | hn2
    · obtain ⟨j, hj, hnB⟩ := Finset.mem_biUnion.mp hn1
      have hjJ : j < J := Finset.mem_range.mp hj
      simp only [B, Finset.mem_Ico] at hnB
      have hpent_le : pentNat (2 * j + 1) ≤ pentNat (2 * J) :=
        pentNat_strictMono.monotone (by omega)
      have hnNx : n ≤ Nx := by
        have : D2 * pentNat (2 * j + 1) ≤ D2 * pentNat (2 * J) :=
          Nat.mul_le_mul_left D2 hpent_le
        omega
      refine ⟨hnNx, ?_⟩
      rw [pentIdx_eq_range hD2_pos hnB.1 hnB.2, Finset.card_range]
      exact ⟨j, by ring⟩
    · simp only [O2, Finset.mem_Ico] at hn2
      refine ⟨by omega, ?_⟩
      rw [pentIdx_eq_range hD2_pos hn2.1 (lt_of_lt_of_le hn2.2 hU_le2), Finset.card_range]
      exact ⟨J, by ring⟩
  let Bad := O.filter (fun n => PowerSeries.coeff (8 * n + k) (deltaPS ^ k) ≠ 0)
  let Good := O.filter (fun n => PowerSeries.coeff (8 * n + k) (deltaPS ^ k) = 0)
  have hOGB : Good.card + Bad.card = O.card := by
    dsimp only [Good, Bad]
    exact Finset.card_filter_add_card_filter_not _
  have hBad_le : (Bad.card : ℝ) ≤
      ({m : ℕ | (m : ℝ) ≤ 8 * x + (k : ℝ) ∧
        PowerSeries.coeff m (deltaPS ^ k) ≠ 0}.ncard : ℝ) := by
    let SW : Set ℕ := {m : ℕ | (m : ℝ) ≤ 8 * x + (k : ℝ) ∧
      PowerSeries.coeff m (deltaPS ^ k) ≠ 0}
    have hSW_fin : SW.Finite := by
      refine (Set.finite_Iic ⌊8 * x + (k : ℝ)⌋₊).subset fun m hm => ?_
      exact Nat.le_floor hm.1
    let BadImg := Bad.image (fun n => 8 * n + k)
    have hsub : (BadImg : Set ℕ) ⊆ SW := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      have hnO : n ∈ O := (Finset.mem_filter.mp hn).1
      have hne : PowerSeries.coeff (8 * n + k) (deltaPS ^ k) ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnNx : n ≤ Nx := (hO_sub n hnO).1
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnNx) hNx_le
      refine ⟨?_, hne⟩
      push_cast; linarith
    have hinj : Function.Injective (fun n : ℕ => 8 * n + k) := fun a b h => by
      dsimp only at h; omega
    have hcard_eq : Bad.card = BadImg.card := (Finset.card_image_of_injective Bad hinj).symm
    have hle_ncard : BadImg.card ≤ SW.ncard := by
      rw [← Set.ncard_coe_finset BadImg]
      exact Set.ncard_le_ncard hsub hSW_fin
    rw [hcard_eq]; exact_mod_cast hle_ncard
  let Ev : Finset ℕ := (Finset.range (Nx + 1)).filter (fun r => Even (Nat.partitionNumber r))
  have hEv_eq : Ev.card = ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}).ncard := by
    rw [← Set.ncard_coe_finset Ev]
    congr 1
    ext n
    simp only [Ev, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hev⟩
      have : (n : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast (show n ≤ Nx by omega)
      exact ⟨this.trans hNx_le, hev⟩
    · rintro ⟨hn, hev⟩
      have : n ≤ Nx := Nat.le_floor hn
      exact ⟨by omega, hev⟩
  have hGood_sub : Good ⊆ (Ev ×ˢ pentIdx D2 Nx).image (fun p => p.1 + D2 * pentNat p.2) := by
    intro n hn
    have hnO : n ∈ O := (Finset.mem_filter.mp hn).1
    have hzero : PowerSeries.coeff (8 * n + k) (deltaPS ^ k) = 0 := (Finset.mem_filter.mp hn).2
    obtain ⟨hnNx, hodd⟩ := hO_sub n hnO
    obtain ⟨i, hi, hev⟩ := exists_even_of_coeff_zero_odd_card hzero hodd
    have hile : D2 * pentNat i ≤ n := (mem_pentIdx_iff hD2_pos).mp hi
    have hiNx : i ∈ pentIdx D2 Nx := (mem_pentIdx_iff hD2_pos).mpr (le_trans hile hnNx)
    set r := n - D2 * pentNat i
    have hrEv : r ∈ Ev := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hev⟩
    exact Finset.mem_image.mpr ⟨(r, i), Finset.mem_product.mpr ⟨hrEv, hiNx⟩, by
      dsimp only [r]; omega⟩
  have hGood_le : Good.card ≤ Ev.card * (pentIdx D2 Nx).card := by
    calc Good.card
        ≤ ((Ev ×ˢ pentIdx D2 Nx).image (fun p => p.1 + D2 * pentNat p.2)).card :=
          Finset.card_le_card hGood_sub
      _ ≤ (Ev ×ˢ pentIdx D2 Nx).card := Finset.card_image_le
      _ = Ev.card * (pentIdx D2 Nx).card := Finset.card_product _ _
  have hIdx_le : (pentIdx D2 Nx).card ≤ 2 * J + 2 := by
    have hsub : pentIdx D2 Nx ⊆ Finset.range (2 * J + 2) := by
      intro i hi
      rw [Finset.mem_range]
      have hile : D2 * pentNat i ≤ Nx := (mem_pentIdx_iff hD2_pos).mp hi
      have hlt : D2 * pentNat i < D2 * pentNat (2 * (J + 1)) := lt_of_le_of_lt hile hJ_gt
      have hlt2 : pentNat i < pentNat (2 * (J + 1)) := Nat.lt_of_mul_lt_mul_left hlt
      have hlt3 : i < 2 * (J + 1) := pentNat_strictMono.lt_iff_lt.mp hlt2
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hGood_le_r : (Good.card : ℝ) ≤ (Ev.card : ℝ) * ((2 * J + 2 : ℕ) : ℝ) := by
    have hnat : Good.card ≤ Ev.card * (2 * J + 2) := hGood_le.trans (Nat.mul_le_mul_left _ hIdx_le)
    exact_mod_cast hnat
  -- real-variable bookkeeping
  have hp0 : (2 : ℝ) * (pentNat (2 * J) : ℝ) = (J : ℝ) * (3 * (J : ℝ) + 1) := by
    exact_mod_cast two_mul_pentNat_even J
  have hp1 : (2 : ℝ) * (pentNat (2 * J + 1) : ℝ) = ((J : ℝ) + 1) * (3 * (J : ℝ) + 2) := by
    exact_mod_cast two_mul_pentNat_odd J
  have hp2 : (2 : ℝ) * (pentNat (2 * (J + 1)) : ℝ) = ((J : ℝ) + 1) * (3 * ((J : ℝ) + 1) + 1) := by
    exact_mod_cast two_mul_pentNat_even (J + 1)
  have hJr : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hDr : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hJ_le_r : (D2 : ℝ) * (pentNat (2 * J) : ℝ) ≤ x := by
    have : ((D2 * pentNat (2 * J) : ℕ) : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast hJ_le
    push_cast at this
    linarith
  have hJ_gt_r : x < (D2 : ℝ) * (pentNat (2 * (J + 1)) : ℝ) := by
    have : ((Nx + 1 : ℕ) : ℝ) ≤ ((D2 * pentNat (2 * (J + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hJ_gt
    push_cast at this
    linarith
  have hO_ge : (2 / 3 : ℝ) * x - Real.sqrt (8 * (D2 : ℝ) * x / 3) ≤ (O.card : ℝ) := by
    by_cases hcase : Nx + 1 ≤ D2 * pentNat (2 * J + 1)
    · -- the last odd interval is cut by x
      have hU : U = Nx + 1 := min_eq_left hcase
      have hcard_nat : O.card + D2 * pentNat (2 * J) = D2 * J ^ 2 + (Nx + 1) := by
        rw [hO_card, hU]; omega
      have hcard : (O.card : ℝ) + (D2 : ℝ) * (pentNat (2 * J) : ℝ) =
          (D2 : ℝ) * (J : ℝ) ^ 2 + ((Nx : ℝ) + 1) := by exact_mod_cast hcard_nat
      exact odd_count_caseA hDr hJr hx_pos hp0 hJ_le_r hx_lt_Nx1 hcard
    · -- the last odd interval is complete
      have hcase' : D2 * pentNat (2 * J + 1) ≤ Nx := by omega
      have hU : U = D2 * pentNat (2 * J + 1) := min_eq_right (by omega)
      have hcard_nat : O.card = D2 * J ^ 2 + D2 * (2 * J + 1) := by
        rw [hO_card, hU, pentNat_step_even, mul_add]; omega
      have hcard : (O.card : ℝ) = (D2 : ℝ) * (J : ℝ) ^ 2 + (D2 : ℝ) * (2 * (J : ℝ) + 1) := by
        exact_mod_cast hcard_nat
      have hx_ge : (D2 : ℝ) * (pentNat (2 * J + 1) : ℝ) ≤ x := by
        have : ((D2 * pentNat (2 * J + 1) : ℕ) : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast hcase'
        push_cast at this
        linarith
      exact odd_count_caseB hDr hJr hx_pos hp1 hp2 hx_ge hJ_gt_r hcard
  have h2J : ((2 * J + 2 : ℕ) : ℝ) ≤ Real.sqrt (8 * x / (3 * (D2 : ℝ))) + 2 := by
    have h2 := two_J_le hDr hJr hx_pos hp0 hJ_le_r
    push_cast
    linarith
  have hOGB_r : (Good.card : ℝ) + (Bad.card : ℝ) = (O.card : ℝ) := by exact_mod_cast hOGB
  have hEv_nonneg : (0 : ℝ) ≤ (Ev.card : ℝ) := Nat.cast_nonneg _
  rw [← hEv_eq]
  calc (2 / 3 : ℝ) * x - Real.sqrt (8 * (D2 : ℝ) * x / 3) -
        ({m : ℕ | (m : ℝ) ≤ 8 * x + (k : ℝ) ∧
          PowerSeries.coeff m (deltaPS ^ k) ≠ 0}.ncard : ℝ)
      ≤ (Good.card : ℝ) := by linarith
    _ ≤ (Ev.card : ℝ) * ((2 * J + 2 : ℕ) : ℝ) := hGood_le_r
    _ ≤ (Ev.card : ℝ) * (Real.sqrt (8 * x / (3 * (D2 : ℝ))) + 2) :=
        mul_le_mul_of_nonneg_left h2J hEv_nonneg

private lemma final_form {x b W E : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hβ : Real.sqrt (3 * b / (2 * x)) ≤ 0.001)
    (h : (2 / 3 : ℝ) * x - Real.sqrt (8 * b * x / 3) - W ≤
      E * (Real.sqrt (8 * x / (3 * b)) + 2)) :
    Real.sqrt (3 * b / 8) * Real.sqrt x *
        ((1 - 2 * Real.sqrt (3 * b / (2 * x))) / (1 + Real.sqrt (3 * b / (2 * x)))) *
        (2 / 3 - W / (x * (1 - 2 * Real.sqrt (3 * b / (2 * x))))) ≤ E := by
  have hβr : Real.sqrt (3 * b / (2 * x)) * Real.sqrt (8 * x / (3 * b)) = 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 3 * b / (2 * x) * (8 * x / (3 * b)) = 2 ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by norm_num)
  have hur : Real.sqrt (3 * b / 8) * Real.sqrt x * Real.sqrt (8 * x / (3 * b)) = x := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    rw [show 3 * b / 8 * x * (8 * x / (3 * b)) = x ^ 2 by field_simp]
    exact Real.sqrt_sq hx.le
  have hsr : Real.sqrt (8 * b * x / 3) * Real.sqrt (8 * x / (3 * b)) = 8 * x / 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 8 * b * x / 3 * (8 * x / (3 * b)) = (8 * x / 3) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have hr_pos : 0 < Real.sqrt (8 * x / (3 * b)) := Real.sqrt_pos.mpr (by positivity)
  have hβ_nonneg : 0 ≤ Real.sqrt (3 * b / (2 * x)) := Real.sqrt_nonneg _
  generalize Real.sqrt (3 * b / (2 * x)) = β at *
  generalize Real.sqrt (8 * x / (3 * b)) = r at *
  generalize Real.sqrt (8 * b * x / 3) = s at *
  generalize Real.sqrt (3 * b / 8) * Real.sqrt x = u at *
  have h1 : 0 < 1 - 2 * β := by linarith
  have h2 : 0 < 1 + β := by linarith
  have e1 : (1 - 2 * β) * (2 / 3 - W / (x * (1 - 2 * β))) = 2 / 3 * (1 - 2 * β) - W / x := by
    field_simp
  have e2 : u * ((1 - 2 * β) / (1 + β)) * (2 / 3 - W / (x * (1 - 2 * β))) * (r * (1 + β)) =
      (u * r) * ((1 - 2 * β) * (2 / 3 - W / (x * (1 - 2 * β)))) := by
    field_simp
  have e3 : r * (1 + β) = r + 2 := by rw [mul_add, mul_one, mul_comm r β, hβr]
  have e4 : (u * r) * ((1 - 2 * β) * (2 / 3 - W / (x * (1 - 2 * β)))) =
      2 / 3 * x - s - W := by
    rw [e1, hur]
    have hs : s = 4 / 3 * x * β := by
      have h3 : s * r = 4 / 3 * x * β * r := by rw [hsr, mul_assoc, hβr]; ring
      exact mul_right_cancel₀ hr_pos.ne' h3
    rw [hs]
    field_simp
    ring
  have hpos : 0 < r * (1 + β) := mul_pos hr_pos h2
  have key : u * ((1 - 2 * β) / (1 + β)) * (2 / 3 - W / (x * (1 - 2 * β))) * (r * (1 + β)) ≤
      E * (r * (1 + β)) := by
    rw [e2, e4, e3]
    exact h
  exact le_of_mul_le_mul_right key hpos

private lemma exp_164_ge : (16000 : ℝ) ≤ Real.exp 16.4 := by
  have h1 : (2.64 : ℝ) ≤ Real.exp 1.64 := by
    have := Real.add_one_le_exp (1.64 : ℝ)
    linarith
  have h2 : Real.exp 16.4 = (Real.exp 1.64) ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (16000 : ℝ) ≤ (2.64 : ℝ) ^ (10 : ℕ) := by norm_num
    _ ≤ (Real.exp 1.64) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10

private lemma params (x : ℝ) (hx : 3 ≤ x) (hL : 16.4 ≤ Real.log (Real.log x)) :
    ∃ m : ℕ, 1 ≤ m ∧ 0.335 * Real.log (Real.log x) ≤ (2 : ℝ) ^ m ∧
      (2 : ℝ) ^ (m - 1) < 0.335 * Real.log (Real.log x) ∧
      (4 : ℝ) ^ m ≤ 2 / 3 * (1 / 1000000) * x := by
  set L := Real.log (Real.log x) with hL_def
  have hex : ∃ m : ℕ, 0.335 * L ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (0.335 * L) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, hm.le⟩
  have hm1 : 0.335 * L ≤ (2 : ℝ) ^ (Nat.find hex) := Nat.find_spec hex
  have hm_pos : 1 ≤ Nat.find hex := by
    by_contra h0
    have hm0 : Nat.find hex = 0 := by omega
    rw [hm0] at hm1
    norm_num at hm1
    linarith
  have hm2 : (2 : ℝ) ^ (Nat.find hex - 1) < 0.335 * L := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact lt_of_not_ge this
  generalize Nat.find hex = m at hm1 hm_pos hm2
  refine ⟨m, hm_pos, hm1, hm2, ?_⟩
  have hu_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hu_ge : Real.exp 16.4 ≤ Real.log x := (Real.le_log_iff_exp_le hu_pos).mp hL
  have hu16 : (16000 : ℝ) ≤ Real.log x := exp_164_ge.trans hu_ge
  have hLu : L ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hexp4 : (Real.log x / 4) ^ (4 : ℕ) ≤ x := by
    have h1 : Real.log x / 4 ≤ Real.exp (Real.log x / 4) := by
      have := Real.add_one_le_exp (Real.log x / 4)
      linarith
    calc (Real.log x / 4) ^ (4 : ℕ) ≤ (Real.exp (Real.log x / 4)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (Real.log x) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ = x := Real.exp_log (by linarith)
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h4m : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hp_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
  have hp_le : (2 : ℝ) ^ (m - 1) ≤ 0.335 * Real.log x := by nlinarith
  have h4m_le : (4 : ℝ) ^ m ≤ 0.4489 * (Real.log x) ^ 2 := by
    rw [h4m, h2m]
    nlinarith
  have hu2 : (172377600 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
  have hfin : 0.4489 * (Real.log x) ^ 2 ≤ 2 / 3 * (1 / 1000000) * (Real.log x / 4) ^ (4 : ℕ) := by
    have h3 : (Real.log x) ^ 2 * 172377600 ≤ (Real.log x) ^ 2 * (Real.log x) ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h4 : (Real.log x / 4) ^ (4 : ℕ) = (Real.log x) ^ 2 * (Real.log x) ^ 2 / 256 := by ring
    rw [h4]
    linarith
  calc (4 : ℝ) ^ m ≤ 0.4489 * (Real.log x) ^ 2 := h4m_le
    _ ≤ 2 / 3 * (1 / 1000000) * (Real.log x / 4) ^ (4 : ℕ) := hfin
    _ ≤ 2 / 3 * (1 / 1000000) * x := by
        apply mul_le_mul_of_nonneg_left hexp4 (by norm_num)

private lemma log_coeff' : (0.2965 : ℝ) ≤ 1 - 0.335 + 0.335 * Real.log 0.335 := by
  have hexp : 1 / (0.335 : ℝ) ≤ Real.exp (1.1 : ℝ) := calc
    _ ≤ ∑ i ∈ Finset.range 5, (1.1 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) _
  have hinv : Real.exp (-1.1 : ℝ) ≤ 0.335 := by
    rw [Real.exp_neg]
    calc
      _ ≤ (1 / (0.335 : ℝ))⁻¹ := by
        simpa only [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 0.335) hexp
      _ = _ := by norm_num
  have hlog : (-1.1 : ℝ) ≤ Real.log 0.335 := (Real.le_log_iff_exp_le (by norm_num)).2 hinv
  linarith

lemma assemble
    (hSupp : ∀ m n : ℕ, 1 ≤ m → PowerSeries.coeff n (deltaPS ^ ((4 ^ m - 1) / 3)) ≠ 0 →
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card < 2 ^ (m - 1))
    (hCount : ∀ (y : ℝ) (h : ℕ), 0 < y → 16.4 ≤ Real.log (Real.log y) →
      (h : ℝ) + 1 ≤ 0.335 * Real.log (Real.log y) →
      ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
        (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
      3.29 * y / ((1 - 0.335) * (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ)))
    (x : ℝ) (hx : 3 ≤ x) (hL : 16.4 ≤ Real.log (Real.log x)) :
    ∃ d : ℕ,
      0.335 * Real.log (Real.log x) ≤ Real.sqrt ((2 : ℝ) ^ d) ∧
      Real.sqrt (3 * (2 : ℝ) ^ d / (2 * x)) ≤ 0.001 ∧
      (({n : ℕ | (n : ℝ) ≤ 8 * x + (((2 ^ d - 1) / 3 : ℕ) : ℝ) ∧
          PowerSeries.coeff n (deltaPS ^ ((2 ^ d - 1) / 3)) ≠ 0}.ncard : ℝ) ≤
        (3.29 * (8 + 0.001) * x) /
          ((1 - 0.335) * (Real.log (8 * x)) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ))) ∧
      Real.sqrt (3 * (2 : ℝ) ^ d / 8) * Real.sqrt x *
          ((1 - 2 * Real.sqrt (3 * (2 : ℝ) ^ d / (2 * x))) /
            (1 + Real.sqrt (3 * (2 : ℝ) ^ d / (2 * x)))) *
          (2 / 3 - ({n : ℕ | (n : ℝ) ≤ 8 * x + (((2 ^ d - 1) / 3 : ℕ) : ℝ) ∧
              PowerSeries.coeff n (deltaPS ^ ((2 ^ d - 1) / 3)) ≠ 0}.ncard : ℝ) /
            (x * (1 - 2 * Real.sqrt (3 * (2 : ℝ) ^ d / (2 * x))))) ≤
        ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  obtain ⟨m, hm_pos, hm1, hm2, hsmall⟩ := params x hx hL
  have hx_pos : 0 < x := by linarith
  have hd4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hd4n : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hβ : Real.sqrt (3 * (4 : ℝ) ^ m / (2 * x)) ≤ 0.001 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    norm_num
    linarith
  refine ⟨2 * m, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul', Real.sqrt_sq (by positivity)]
    exact hm1
  · rw [hd4]
    exact hβ
  · rw [hd4n]
    set k : ℕ := (4 ^ m - 1) / 3 with hk_def
    have hk3 : (3 : ℝ) * (k : ℝ) + 1 = (4 : ℝ) ^ m := by
      exact_mod_cast three_mul_k_add_one m
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    set y : ℝ := 8 * x + (k : ℝ) with hy_def
    have hy_ge : 8 * x ≤ y := by linarith
    have hy_le : y ≤ (8 + 0.001) * x := by
      rw [hy_def]; linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog8x : Real.log x ≤ Real.log (8 * x) := Real.log_le_log hx_pos (by linarith)
    have hlogy : Real.log (8 * x) ≤ Real.log y := Real.log_le_log (by positivity) hy_ge
    have hLy : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
      Real.log_le_log hlogx_pos (hlog8x.trans hlogy)
    have hone : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hh : (((2 ^ (m - 1) - 1 : ℕ) : ℝ)) + 1 = (2 : ℝ) ^ (m - 1) := by
      rw [Nat.cast_sub hone]; push_cast; ring
    have hy_pos : 0 < y := by linarith
    have hcnt := hCount y (2 ^ (m - 1) - 1) hy_pos (hL.trans hLy) (by rw [hh]; nlinarith)
    have hsub : {n : ℕ | (n : ℝ) ≤ y ∧ PowerSeries.coeff n (deltaPS ^ k) ≠ 0} ⊆
        {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
          (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 2 ^ (m - 1) - 1} := by
      intro n hn
      refine ⟨hn.1, odd_of_coeff_deltaPS_pow_ne_zero hm_pos hn.2, ?_⟩
      have := hSupp m n hm_pos hn.2
      omega
    have hfin : {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
          (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤
            2 ^ (m - 1) - 1}.Finite := by
      refine (Set.finite_Iic ⌊y⌋₊).subset fun n hn => ?_
      exact Nat.le_floor hn.1
    have hle : ({n : ℕ | (n : ℝ) ≤ y ∧ PowerSeries.coeff n (deltaPS ^ k) ≠ 0}.ncard : ℝ) ≤
        ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
          (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤
            2 ^ (m - 1) - 1}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    refine hle.trans (hcnt.trans ?_)
    have hQ : (0 : ℝ) ≤ 1 - 0.335 + 0.335 * Real.log 0.335 := by
      linarith [log_coeff']
    have hlog8x_pos : 0 < Real.log (8 * x) := lt_of_lt_of_le hlogx_pos hlog8x
    have hpow_pos : 0 < (Real.log (8 * x)) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) :=
      Real.rpow_pos_of_pos hlog8x_pos _
    have hpow_le : (Real.log (8 * x)) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) ≤
        (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) :=
      Real.rpow_le_rpow hlog8x_pos.le hlogy hQ
    apply div_le_div₀ (by positivity)
    · nlinarith
    · exact mul_pos (by norm_num) hpow_pos
    · exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  · rw [hd4, hd4n]
    exact final_form hx_pos h4pos hβ (conv_sharp x m hx_pos)

end OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1
-- reductions/PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H1.R1.lean
-- Git blob 1a854a4c522a58854fc07e27217c558b5ceb051a
-- Credit: @zepedroc
namespace BNDescent
/- ### Primes with odd exponent -/

private lemma factorization_pow_mul_of_ne {p r u e : ℕ} (hp : p.Prime) (hu : u ≠ 0)
    (hrp : r ≠ p) : (p ^ e * u).factorization r = u.factorization r := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu, Nat.Prime.factorization_pow hp,
    Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hrp), zero_add]

lemma oddCount_le_pow_mul {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hpu : ¬ p ∣ u)
    (e : ℕ) :
    (u.primeFactors.filter fun r => Odd (u.factorization r)).card ≤
      ((p ^ e * u).primeFactors.filter fun r => Odd ((p ^ e * u).factorization r)).card := by
  apply Finset.card_le_card
  intro r hr
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hr ⊢
  obtain ⟨⟨hr, hru, _⟩, hodd⟩ := hr
  have hrp : r ≠ p := by
    rintro rfl
    exact hpu hru
  refine ⟨⟨hr, Dvd.dvd.mul_left hru _, mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu⟩, ?_⟩
  rw [factorization_pow_mul_of_ne hp hu hrp]
  exact hodd

lemma oddCount_pow_mul_le {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) (e : ℕ) :
    ((p ^ e * u).primeFactors.filter fun r => Odd ((p ^ e * u).factorization r)).card ≤
      (u.primeFactors.filter fun r => Odd (u.factorization r)).card + 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le p _)
  intro r hr
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hr
  obtain ⟨⟨hr, hrd, _⟩, hodd⟩ := hr
  by_cases hrp : r = p
  · rw [hrp]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    have hru : r ∣ u := by
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)) hrp
      · exact h
    refine ⟨⟨hr, hru, hu⟩, ?_⟩
    rw [← factorization_pow_mul_of_ne hp hu hrp]
    exact hodd

end BNDescent
-- proofs/PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H2.lean
-- Git blob 01ccb36214265b5fe8f591e654f531c1284f37e4

-- Step PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1
-- Credit: @zepedroc

/-
# Integers whose squarefree part has few prime factors

For `16.4 ≤ log (log y)` and `h + 1 ≤ 0.335 * log (log y)`, the number of odd `n ≤ y` with at
most `h` primes of odd exponent is at most
`3.29 y / (0.665 (log y) ^ (0.665 + 0.335 log 0.335))`.

Write `z = 0.335`, `L = log y` and `n = s ^ 2 * t` with `t` squarefree: the primes of odd
exponent of `n` are the primes of `t`. Parity is not used.

* Rankin's trick: the indicator of `ω(t) ≤ h` is at most `z ^ (ω(t) - h)`, and
  `z ^ (-h) ≤ z * L ^ (z * log (1 / z))`.
* `S(u) = ∑ z ^ ω(t)` over the squarefree `t ≤ u` satisfies
  `S(u) * log u ≤ (z * log 4 + 1 / e) * u * ∑ z ^ ω(m) / m`, from `log t = ∑_{p ∣ t} log p`,
  the Chebyshev bound `θ(v) ≤ v * log 4` of Mathlib and `log v ≤ v / e`.
* `∑ z ^ ω(m) / m ≤ ∏_{p ≤ u} (1 + z / p) ≤ exp (z * ∑_{p ≤ u} 1 / p)` and
  `∑_{p ≤ N} 1 / p ≤ log (log N) + 3 - log (log 2)`, obtained by induction from
  `∑_{p ≤ N} log p / p ≤ log N + log 4` (Legendre's formula for `N !` and `N ! ≤ N ^ N`).
* For `s ≤ log y` one has `log (y / s ^ 2) ≥ log y / 2` and `∑ 1 / s ^ 2 ≤ 2`; the `s > log y`
  contribute at most `y / ⌊log y⌋`.

The bound (with the final step after BNDescent.support1) is proved for every `0 ≤ y` (`count_bound`): for `y < 1` the set is empty and the
right side is nonnegative. For negative `y` the right side is negative, which is why the
statement carries the hypothesis `0 < y`.

The lemma `sum_div_log_le` is taken from the merged proof of
`Erdos1141.erdos_1141.variants.mertens_third`.
-/

namespace OMA.Step_BN_count

open Finset

/-- Legendre: the sum over primes of `⌊t / p⌋ log p` is at most `log t!`.
(From proofs/Erdos1141.erdos_1141.variants.mertens_third.lean.) -/
private lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ Nat.primesLE t, ((t / p : ℕ) : ℝ) * Real.log p ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Nat.primesLE t) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpt : p ≤ t := Nat.le_of_mem_primesLE hp
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpt : p ≤ t := Nat.le_of_mem_primesLE hp
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- Mertens, first theorem, upper bound: `∑_{p ≤ N} log p / p ≤ log N + log 4`. -/
private lemma mertens_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (N:ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤
      ∑ p ∈ Nat.primesLE N, (((N / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ N hpp.pos
    have hle : (N:ℝ) ≤ p * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (N:ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (N:ℝ) * (Real.log p / p) = ((N:ℝ) / p) * Real.log p := by ring
      _ ≤ (((N / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le N
  have h3 : ∑ p ∈ Nat.primesLE N, Real.log p ≤ Real.log 4 * N := by
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at h
  have h4 : Real.log (N.factorial) ≤ N * Real.log N := by
    have : ((N.factorial : ℕ) : ℝ) ≤ (N:ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    calc Real.log (N.factorial) ≤ Real.log ((N:ℝ)^N) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) this
      _ = N * Real.log N := Real.log_pow _ _
  have key : (N:ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left key hNpos

private lemma mertens_two_aux (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤
      Real.log (Real.log N) - Real.log (Real.log 2) + 2 - Real.log 4 / Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2, h4]
    simp only [sum_singleton, Nat.cast_ofNat]
    have e1 : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
    have e2 : 2 * Real.log 2 / Real.log 2 = 2 := by field_simp
    rw [e1, e2]
    linarith
  | succ N hN ih =>
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
    have ha : 0 < Real.log N := Real.log_pos (by linarith)
    have hab : Real.log N < Real.log ((N:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
    have hb : 0 < Real.log ((N:ℝ)+1) := by linarith
    have hA := mertens_one N (by omega)
    set A := ∑ p ∈ Nat.primesLE N, Real.log p / p with hAdef
    set B := ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) with hBdef
    have hstep : (∑ p ∈ Nat.primesLE (N+1), 1 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE (N+1), Real.log p / p) / Real.log ((N:ℝ)+1) =
        B - A / Real.log ((N:ℝ)+1) := by
      rw [Nat.primesLE_succ]
      split_ifs with hp
      · have hnm : N + 1 ∉ Nat.primesLE N := by simp [Nat.mem_primesLE]
        rw [sum_insert hnm, sum_insert hnm]
        push_cast
        have hN1 : (0:ℝ) < (N:ℝ) + 1 := by linarith
        field_simp
        ring
      · rfl
    push_cast
    rw [hstep]
    have h1 := Real.log_le_sub_one_of_pos (x := Real.log N / Real.log ((N:ℝ)+1)) (by positivity)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : A * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) ≤
        (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_right hA
      have := one_div_le_one_div_of_le ha hab.le
      linarith
    have e1 : (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) =
        1 - Real.log N / Real.log ((N:ℝ)+1) + Real.log 4 / Real.log N
          - Real.log 4 / Real.log ((N:ℝ)+1) := by
      field_simp; ring
    have e2 : B - A / Real.log ((N:ℝ)+1) =
        (B - A / Real.log N) + A * (1 / Real.log N - 1 / Real.log ((N:ℝ)+1)) := by ring
    linarith

/-- Mertens, second theorem, upper bound: `∑_{p ≤ N} 1 / p ≤ log log N + 3 - log log 2`. -/
private lemma mertens_two (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ≤
      Real.log (Real.log N) + 3 - Real.log (Real.log 2) := by
  have h := mertens_two_aux N hN
  have hA := mertens_one N (by omega)
  have ha : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h5 : (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤
      (Real.log N + Real.log 4) / Real.log N := by gcongr
  have e : (Real.log N + Real.log 4) / Real.log N = 1 + Real.log 4 / Real.log N := by
    field_simp
  linarith

private lemma log_le_exp_neg_one_mul (x : ℝ) (hx : 0 < x) : Real.log x ≤ Real.exp (-1) * x := by
  have h := Real.log_le_sub_one_of_pos (x := Real.exp (-1) * x) (by positivity)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at h
  linarith

private lemma log_eq_sum_primeFactors {t : ℕ} (ht : Squarefree t) :
    Real.log t = ∑ p ∈ t.primeFactors, Real.log p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ht]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma card_primeFactors_of_mem {t p : ℕ} (ht : Squarefree t) (hp : p ∈ t.primeFactors) :
    t.primeFactors.card = (t / p).primeFactors.card + 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨m, rfl⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hp
  rw [Nat.mul_div_cancel_left m hpp.pos, Nat.primeFactors_mul hpp.ne_zero hm0, hpp.primeFactors]
  have hnot : p ∉ m.primeFactors := by
    intro h
    have hpm := Nat.dvd_of_mem_primeFactors h
    have h2 : p * p ∣ p * m := Nat.mul_dvd_mul_left p hpm
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (ht p h2))
  rw [← Finset.insert_eq, Finset.card_insert_of_notMem hnot]

private lemma sum_sqf_le_prod (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) ≤
      ∏ p ∈ Nat.primesLE N, (1 + z / (p:ℝ)) := by
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn Nat.primeFactors ((Icc 1 N).filter Squarefree : Set ℕ) := by
    intro a ha b hb hab
    have ha2 := (mem_filter.mp (mem_coe.mp ha)).2
    have hb2 := (mem_filter.mp (mem_coe.mp hb)).2
    rw [← Nat.prod_primeFactors_of_squarefree ha2, ← Nat.prod_primeFactors_of_squarefree hb2, hab]
  have himg : ((Icc 1 N).filter Squarefree).image Nat.primeFactors ⊆
      (Nat.primesLE N).powerset := by
    intro A hA
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
    have hmN := (mem_Icc.mp (mem_filter.mp hm).1).2
    rw [mem_powerset]
    intro p hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_mem_primeFactors hp).trans hmN, Nat.prime_of_mem_primeFactors hp⟩
  calc ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ)
      = ∑ m ∈ (Icc 1 N).filter Squarefree, ∏ p ∈ m.primeFactors, z / (p:ℝ) := by
        apply sum_congr rfl
        intro m hm
        rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2]
    _ = ∑ A ∈ ((Icc 1 N).filter Squarefree).image Nat.primeFactors, ∏ p ∈ A, z / (p:ℝ) := by
        rw [sum_image hinj]
    _ ≤ ∑ A ∈ (Nat.primesLE N).powerset, ∏ p ∈ A, z / (p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg himg
        intro A _ _
        apply prod_nonneg
        intro p _
        positivity

private lemma sum_log_le (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t ≤
      z * ∑ m ∈ (Icc 1 N).filter Squarefree,
        z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p := by
  have hL : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t =
      ∑ x ∈ ((Icc 1 N).filter Squarefree).sigma (fun t => t.primeFactors),
        z * (z ^ (x.1 / x.2).primeFactors.card * Real.log x.2) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro t ht
    rw [log_eq_sum_primeFactors (mem_filter.mp ht).2, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [card_primeFactors_of_mem (mem_filter.mp ht).2 hp, pow_succ]
    ring
  have hR : z * ∑ m ∈ (Icc 1 N).filter Squarefree,
        z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p =
      ∑ x ∈ ((Icc 1 N).filter Squarefree).sigma (fun m => Nat.primesLE (N / m)),
        z * (z ^ x.1.primeFactors.card * Real.log x.2) := by
    rw [sum_sigma, mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
  rw [hL, hR]
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => (⟨x.1 / x.2, x.2⟩ : Σ _ : ℕ, ℕ))
      (((Icc 1 N).filter Squarefree).sigma (fun t => t.primeFactors) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨t, p⟩ hx ⟨t', p'⟩ hx' h
    have hx1 := mem_sigma.mp (mem_coe.mp hx)
    have hx2 := mem_sigma.mp (mem_coe.mp hx')
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have d1 : p ∣ t := Nat.dvd_of_mem_primeFactors hx1.2
    have d2 : p ∣ t' := Nat.dvd_of_mem_primeFactors hx2.2
    have : t = t' := by
      rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, h1]
    subst this; rfl
  refine le_trans (le_of_eq (sum_image (f := fun y : (Σ _ : ℕ, ℕ) =>
    z * (z ^ y.1.primeFactors.card * Real.log (y.2 : ℝ))) hinj).symm) ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨⟨t, p⟩, hx, rfl⟩ := mem_image.mp hy
    have hx1 := mem_sigma.mp hx
    simp only [mem_filter, mem_Icc] at hx1
    obtain ⟨⟨⟨ht1, htN⟩, hsq⟩, hp⟩ := hx1
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpp.pos
    rw [mem_sigma]
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    refine ⟨⟨⟨hpos, (Nat.div_le_self t p).trans htN⟩,
      hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)⟩, ?_, hpp⟩
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_div_cancel' hd]
    exact htN
  · intro y _ _
    have : 0 ≤ Real.log (y.2 : ℝ) := Real.log_natCast_nonneg _
    positivity

private lemma S_mul_log_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 1 ≤ u) :
    (∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ t.primeFactors.card) * Real.log u ≤
      (z * Real.log 4 + Real.exp (-1)) * u *
        ∑ m ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
  have hu0 : 0 < u := by linarith
  have hNu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  set N := ⌊u⌋₊ with hN
  have h1 : (∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card) * Real.log u =
      ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t +
      ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log (u / t) := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
    have : (0:ℝ) < t := by exact_mod_cast ht1
    rw [Real.log_div hu0.ne' this.ne']
    ring
  have h2 : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log (u / t) ≤
      Real.exp (-1) * u *
        ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
    have htpos : (0:ℝ) < t := by exact_mod_cast ht1
    have hlog := log_le_exp_neg_one_mul (u / t) (by positivity)
    calc z ^ t.primeFactors.card * Real.log (u / t)
        ≤ z ^ t.primeFactors.card * (Real.exp (-1) * (u / t)) :=
          mul_le_mul_of_nonneg_left hlog (pow_nonneg hz _)
      _ = Real.exp (-1) * u * (z ^ t.primeFactors.card / (t:ℝ)) := by ring
  have h3 : ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card * Real.log t ≤
      z * Real.log 4 * u *
        ∑ m ∈ (Icc 1 N).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) := by
    refine (sum_log_le z hz N).trans ?_
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
    have hθ : ∑ p ∈ Nat.primesLE (N / m), Real.log p ≤ Real.log 4 * (u / m) := by
      have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (N / m))
      rw [Chebyshev.theta_eq_sum_primesLE_log] at h
      refine h.trans ?_
      have h4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h5 : ((N / m : ℕ) : ℝ) ≤ (N:ℝ) / m := Nat.cast_div_le
      have h6 : (N:ℝ) / m ≤ u / m := div_le_div_of_nonneg_right hNu hmpos.le
      exact mul_le_mul_of_nonneg_left (h5.trans h6) h4
    calc z * (z ^ m.primeFactors.card * ∑ p ∈ Nat.primesLE (N / m), Real.log p)
        ≤ z * (z ^ m.primeFactors.card * (Real.log 4 * (u / m))) := by
          apply mul_le_mul_of_nonneg_left _ hz
          exact mul_le_mul_of_nonneg_left hθ (pow_nonneg hz _)
      _ = z * Real.log 4 * u * (z ^ m.primeFactors.card / (m:ℝ)) := by ring
  rw [h1, add_mul, add_mul]
  linarith

private lemma R_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 2 ≤ u) :
    ∑ m ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ m.primeFactors.card / (m:ℝ) ≤
      Real.exp (z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2))) := by
  have hN2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hNu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  set N := ⌊u⌋₊ with hN
  have hN2r : (2:ℝ) ≤ N := by exact_mod_cast hN2
  refine (sum_sqf_le_prod z hz N).trans ?_
  refine (Real.prod_one_add_le_exp_sum (f := fun p : ℕ => z / (p:ℝ)) _
    (fun p => by positivity)).trans ?_
  rw [Real.exp_le_exp]
  have hB := mertens_two N hN2
  have hlog : Real.log (Real.log N) ≤ Real.log (Real.log u) := by
    apply Real.log_le_log (Real.log_pos (by linarith))
    exact Real.log_le_log (by linarith) hNu
  calc ∑ p ∈ Nat.primesLE N, z / (p:ℝ) = z * ∑ p ∈ Nat.primesLE N, 1 / (p:ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    _ ≤ z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2)) := by
        apply mul_le_mul_of_nonneg_left _ hz
        linarith

/-- The Rankin sum over squarefree numbers. -/
private lemma S_le (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (hu : 2 ≤ u) :
    ∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, z ^ t.primeFactors.card ≤
      (z * Real.log 4 + Real.exp (-1)) * Real.exp (z * (3 - Real.log (Real.log 2))) * u *
        (Real.log u) ^ (z - 1) := by
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have h1 := S_mul_log_le z hz u (by linarith)
  have h2 := R_le z hz u hu
  have hc : 0 ≤ (z * Real.log 4 + Real.exp (-1)) * u := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he := Real.exp_pos (-1)
    positivity
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  have e1 : Real.exp (z * (Real.log (Real.log u) + 3 - Real.log (Real.log 2))) =
      (Real.log u) ^ z * Real.exp (z * (3 - Real.log (Real.log 2))) := by
    rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
    congr 1; ring
  have e2 : (Real.log u) ^ (z - 1) = (Real.log u) ^ z / Real.log u :=
    Real.rpow_sub_one hlog.ne' z
  rw [e1] at h3
  rw [e2]
  refine ((le_div_iff₀ hlog).mpr h3).trans (le_of_eq ?_)
  ring

/-- If `a` is squarefree, the primes with odd exponent in `b ^ 2 * a` are the primes of `a`. -/
private lemma odd_filter_eq {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    ((b ^ 2 * a).primeFactors.filter fun p => Odd ((b ^ 2 * a).factorization p)) =
      a.primeFactors := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  ext p
  have hfac : (b ^ 2 * a).factorization p = 2 * b.factorization p + a.factorization p := by
    rw [Nat.factorization_mul hb2 ha0, Nat.factorization_pow]
    simp
  have hle := ha.natFactorization_le_one p
  rw [mem_filter, hfac]
  constructor
  · rintro ⟨_, hodd⟩
    have hne : a.factorization p ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hodd
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hne
  · intro hp
    have hne : a.factorization p ≠ 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.mem_support_iff.mp hp
    have h1 : a.factorization p = 1 := by omega
    refine ⟨?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, hd.mul_left _, mul_ne_zero hb2 ha0⟩
    · rw [h1]
      exact ⟨b.factorization p, rfl⟩

/-- Rankin's trick: the indicator of `ω(t) ≤ h` is at most `z ^ (ω(t) - h)`. -/
private lemma card_T_le (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (h N : ℕ) :
    (((Icc 1 N).filter (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤
      (∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card) / z ^ h := by
  rw [le_div_iff₀ (pow_pos hz0 h), ← Finset.filter_filter]
  calc ((((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h)).card : ℝ) * z ^ h
      = ∑ t ∈ ((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h), z ^ h := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ ((Icc 1 N).filter Squarefree).filter (fun t => t.primeFactors.card ≤ h),
          z ^ t.primeFactors.card := by
        apply sum_le_sum
        intro t ht
        exact pow_le_pow_of_le_one hz0.le hz1 (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ (Icc 1 N).filter Squarefree, z ^ t.primeFactors.card := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro t _ _
        positivity

/-- Writing `n = b ^ 2 * a` with `a` squarefree. -/
private lemma ncard_le_sum (y : ℝ) (h : ℕ) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    ∑ s ∈ Icc 1 ⌊y⌋₊, (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) := by
  have hsub : {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h} ⊆
      ↑((Icc 1 ⌊y⌋₊).biUnion (fun s => ((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
        (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).image (fun t => s ^ 2 * t))) := by
    rintro n ⟨hny, hodd, hcard⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hodd
    obtain ⟨a, b, hab, hsq⟩ := Nat.sq_mul_squarefree n
    have ha0 : a ≠ 0 := hsq.ne_zero
    subst hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hn0
    rw [odd_filter_eq hsq hb0] at hcard
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hny
    have hbpos : (0:ℝ) < (b:ℝ) ^ 2 := by positivity
    rw [mem_coe, mem_biUnion]
    refine ⟨b, ?_, ?_⟩
    · rw [mem_Icc]
      refine ⟨Nat.pos_of_ne_zero hb0, ?_⟩
      apply Nat.le_floor
      have h1 : b ≤ b ^ 2 * a := by
        nlinarith [Nat.pos_of_ne_zero hb0, Nat.pos_of_ne_zero ha0]
      exact le_trans (by exact_mod_cast h1) hny
    · rw [mem_image]
      refine ⟨a, ?_, rfl⟩
      rw [mem_filter, mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero ha0, ?_⟩, hsq, hcard⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hbpos]
      have e : ((b ^ 2 * a : ℕ) : ℝ) = (a:ℝ) * (b:ℝ) ^ 2 := by push_cast; ring
      rw [← e]
      exact hny
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (h1.trans card_biUnion_le).trans (sum_le_sum fun s _ => card_image_le)
  exact_mod_cast h2

private lemma sum_inv_sq_Icc_le (K : ℕ) : ∑ s ∈ Icc 1 K, ((s:ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [← Finset.add_sum_Ioc_eq_sum_Icc hK]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hK
    have h0 : (0:ℝ) ≤ (K:ℝ)⁻¹ := by positivity
    norm_num at h ⊢
    linarith

private lemma sum_split_le (M K : ℕ) (hK : K ≠ 0) (c y : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y) (f : ℕ → ℝ)
    (h1 : ∀ s ∈ Icc 1 K, f s ≤ c * (y / (s:ℝ) ^ 2))
    (h2 : ∀ s : ℕ, 1 ≤ s → f s ≤ y / (s:ℝ) ^ 2) :
    ∑ s ∈ Icc 1 M, f s ≤ 2 * c * y + y / K := by
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun s => s ≤ K) f]
  have hA : ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), f s ≤ 2 * c * y := by
    calc ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), f s
        ≤ ∑ s ∈ (Icc 1 M).filter (fun s => s ≤ K), c * y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro s hs
          have hs' := mem_filter.mp hs
          calc f s ≤ c * (y / (s:ℝ) ^ 2) :=
                h1 s (mem_Icc.mpr ⟨(mem_Icc.mp hs'.1).1, hs'.2⟩)
            _ = c * y * ((s:ℝ) ^ 2)⁻¹ := by ring
      _ ≤ ∑ s ∈ Icc 1 K, c * y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro s hs
            have hs' := mem_filter.mp hs
            exact mem_Icc.mpr ⟨(mem_Icc.mp hs'.1).1, hs'.2⟩
          · intro s _ _
            positivity
      _ = c * y * ∑ s ∈ Icc 1 K, ((s:ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ c * y * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K) (mul_nonneg hc hy)
      _ = 2 * c * y := by ring
  have hB : ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), f s ≤ y / K := by
    calc ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), f s
        ≤ ∑ s ∈ (Icc 1 M).filter (fun s => ¬ s ≤ K), y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro s hs
          have hs' := mem_filter.mp hs
          calc f s ≤ y / (s:ℝ) ^ 2 := h2 s (mem_Icc.mp hs'.1).1
            _ = y * ((s:ℝ) ^ 2)⁻¹ := by ring
      _ ≤ ∑ s ∈ Ioc K (max K M), y * ((s:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro s hs
            have hs' := mem_filter.mp hs
            rw [mem_Ioc]
            exact ⟨by omega, le_max_of_le_right (mem_Icc.mp hs'.1).2⟩
          · intro s _ _
            positivity
      _ = y * ∑ s ∈ Ioc K (max K M), ((s:ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ y * ((K:ℝ)⁻¹ - ((max K M : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hK (le_max_left _ _)) hy
      _ ≤ y * (K:ℝ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hy
          have h0 : (0:ℝ) ≤ ((max K M : ℕ) : ℝ)⁻¹ := by positivity
          linarith
      _ = y / K := by ring
  linarith

/-- The numerical inequality between the constants. -/
lemma const_bound :
    4 * ((0.335 * Real.log 4 + Real.exp (-1)) *
        Real.exp (0.335 * (3 - Real.log (Real.log 2)))) * 0.335 + 1.1 ≤
      3.29 / (1 - 0.335) := by
  have hl2a := Real.log_two_lt_d9
  have hl2b := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have he := Real.exp_neg_one_lt_d9
  have hll : -0.443 ≤ Real.log (Real.log 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := Real.log 2) (by linarith)
    have h5 : (Real.log 2)⁻¹ ≤ 1.443 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    linarith
  have hexp : Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ 3.33 := by
    have h1 : Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ Real.exp 1.2 := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.exp 1.2 ^ 5 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h6 : Real.exp 1.2 < 3.33 := by
      apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
      rw [h2]
      calc Real.exp 1 ^ 6 < 2.7182818286 ^ 6 :=
            pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
        _ < 3.33 ^ 5 := by norm_num
    linarith
  have hA : 0.335 * Real.log 4 + Real.exp (-1) ≤ 0.8323 := by rw [h4]; linarith
  have hE0 : 0 ≤ Real.exp (0.335 * (3 - Real.log (Real.log 2))) := (Real.exp_pos _).le
  have hprod : (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) ≤ 0.8323 * 3.33 :=
    mul_le_mul hA hexp hE0 (by norm_num)
  norm_num at hprod ⊢
  linarith

/-- The count, for `1 ≤ y`. -/
lemma count_intermediate (y : ℝ) (h : ℕ) (hy1 : 1 ≤ y)
    (hLL : 11.5 ≤ Real.log (Real.log y)) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    2 * (2 * ((0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2)))) *
      Real.log y ^ ((0.335:ℝ) - 1) / (0.335:ℝ) ^ h) * y + y / ⌊Real.log y⌋₊ := by
  have hy0 : 0 < y := by linarith
  have hL0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hLpos : 0 < Real.log y := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at hLL
      norm_num at hLL
    · exact h0
  have hLexp : Real.log y = Real.exp (Real.log (Real.log y)) := (Real.exp_log hLpos).symm
  have hquad := Real.quadratic_le_exp_of_nonneg (x := Real.log (Real.log y)) (by linarith)
  rw [← hLexp] at hquad
  set L := Real.log y with hLdef
  set LL := Real.log L with hLLdef
  have hL151 : 151 ≤ L := by
    have he : (2:ℝ)^11 ≤ Real.exp 11 := by
      have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 11
      rw [← Real.exp_nat_mul] at h
      norm_num at h ⊢
      exact h
    have h11 : Real.exp 11 ≤ Real.exp LL := Real.exp_le_exp.mpr (by linarith)
    rw [← hLexp] at h11
    linarith
  have hL4 : 4 * LL ≤ L := by nlinarith
  have hKL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0
  have hKL1 : L - 1 < ⌊L⌋₊ := Nat.sub_one_lt_floor L
  set K := ⌊L⌋₊ with hKdef
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0] at hKL1
    norm_num at hKL1
    linarith
  -- constants
  have hlz : Real.log (0.335:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hC1 : 0 ≤ (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he := Real.exp_pos (-1)
    positivity
  set C1 := (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) with hC1def
  have hP : 0 < L ^ ((0.335:ℝ) - 1) := Real.rpow_pos_of_pos hLpos _
  set P := L ^ ((0.335:ℝ) - 1) with hPdef
  have hzh : 0 < (0.335:ℝ) ^ h := by positivity
  -- the sum over s
  have hsum := ncard_le_sum y h
  have hhead : ∀ s ∈ Icc 1 K, (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤
      (2 * C1 * P / (0.335:ℝ) ^ h) * (y / (s:ℝ) ^ 2) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsK : s ≤ K := (mem_Icc.mp hs).2
    have hspos : (0:ℝ) < s := by exact_mod_cast hs1
    have hsL : (s:ℝ) ≤ L := le_trans (by exact_mod_cast hsK) hKL
    have hlogs : Real.log s ≤ LL := Real.log_le_log hspos hsL
    have hupos : 0 < y / (s:ℝ) ^ 2 := by positivity
    have hlogu : Real.log (y / (s:ℝ) ^ 2) = L - 2 * Real.log s := by
      rw [Real.log_div hy0.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    set u := y / (s:ℝ) ^ 2 with hu
    have hlogu2 : L / 2 ≤ Real.log u := by rw [hlogu]; linarith
    have hu2 : 2 ≤ u := by
      have h5 := Real.add_one_le_exp (Real.log u)
      rw [Real.exp_log hupos] at h5
      linarith
    have h1 := card_T_le 0.335 (by norm_num) (by norm_num) h ⌊u⌋₊
    have h2 := S_le 0.335 (by norm_num) u hu2
    have h3 : (Real.log u) ^ ((0.335:ℝ) - 1) ≤ 2 * P := by
      calc (Real.log u) ^ ((0.335:ℝ) - 1) ≤ (L / 2) ^ ((0.335:ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlogu2 (by norm_num)
        _ = L ^ ((0.335:ℝ) - 1) / 2 ^ ((0.335:ℝ) - 1) := Real.div_rpow hL0 (by norm_num) _
        _ ≤ L ^ ((0.335:ℝ) - 1) / 2 ^ (-1 : ℝ) := by
            apply div_le_div_of_nonneg_left hP.le (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 * P := by rw [Real.rpow_neg_one]; ring
    have h4 : C1 * u * (Real.log u) ^ ((0.335:ℝ) - 1) ≤ C1 * u * (2 * P) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hC1 hupos.le)
    calc (((Icc 1 ⌊u⌋₊).filter
          (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ)
        ≤ (∑ t ∈ (Icc 1 ⌊u⌋₊).filter Squarefree, (0.335:ℝ) ^ t.primeFactors.card) /
            (0.335:ℝ) ^ h := h1
      _ ≤ (C1 * u * (2 * P)) / (0.335:ℝ) ^ h :=
          div_le_div_of_nonneg_right (h2.trans h4) hzh.le
      _ = (2 * C1 * P / (0.335:ℝ) ^ h) * u := by ring
  have htail : ∀ s : ℕ, 1 ≤ s → (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
      (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ) ≤ y / (s:ℝ) ^ 2 := by
    intro s hs
    have h0 : 0 ≤ y / (s:ℝ) ^ 2 := by positivity
    calc (((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).filter
          (fun t => Squarefree t ∧ t.primeFactors.card ≤ h)).card : ℝ)
        ≤ ((Icc 1 ⌊y / (s:ℝ) ^ 2⌋₊).card : ℝ) := by exact_mod_cast card_filter_le _ _
      _ = (⌊y / (s:ℝ) ^ 2⌋₊ : ℝ) := by simp
      _ ≤ y / (s:ℝ) ^ 2 := Nat.floor_le h0
  have hc0 : 0 ≤ 2 * C1 * P / (0.335:ℝ) ^ h := by positivity
  have htotal := hsum.trans (sum_split_le ⌊y⌋₊ K hK0 _ y hc0 hy0.le _ hhead htail)
  exact htotal

lemma count_bound_main (y : ℝ) (h : ℕ) (hy1 : 1 ≤ y)
    (hLL : 16.4 ≤ Real.log (Real.log y))
    (hh : (h : ℝ) + 1 ≤ 0.335 * Real.log (Real.log y)) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    3.29 * y / ((1 - 0.335) * (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  have hL0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hLpos : 0 < Real.log y := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at hLL
      norm_num at hLL
    · exact h0
  have hLexp : Real.log y = Real.exp (Real.log (Real.log y)) := (Real.exp_log hLpos).symm
  have hquad := Real.quadratic_le_exp_of_nonneg (x := Real.log (Real.log y)) (by linarith)
  rw [← hLexp] at hquad
  set L := Real.log y with hLdef
  set LL := Real.log L with hLLdef
  have hL151 : 151 ≤ L := by nlinarith
  have hL4 : 4 * LL ≤ L := by nlinarith
  have hKL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0
  have hKL1 : L - 1 < ⌊L⌋₊ := Nat.sub_one_lt_floor L
  set K := ⌊L⌋₊ with hKdef
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0] at hKL1
    norm_num at hKL1
    linarith
  -- constants
  have hlz : Real.log (0.335:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hC1 : 0 ≤ (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have he := Real.exp_pos (-1)
    positivity
  set C1 := (0.335 * Real.log 4 + Real.exp (-1)) *
      Real.exp (0.335 * (3 - Real.log (Real.log 2))) with hC1def
  have hP : 0 < L ^ ((0.335:ℝ) - 1) := Real.rpow_pos_of_pos hLpos _
  set P := L ^ ((0.335:ℝ) - 1) with hPdef
  have hzh : 0 < (0.335:ℝ) ^ h := by positivity
  have htotal : _ ≤ 2 * (2 * C1 * P / (0.335:ℝ) ^ h) * y + y / K := count_intermediate y h hy1 (by linarith)
  -- Rankin: z ^ (-h) ≤ z * L ^ (z log (1 / z))
  have hQ : 0 < L ^ (-(0.335 * Real.log 0.335) : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hzh2 : 1 / (0.335:ℝ) ^ h ≤ 0.335 * L ^ (-(0.335 * Real.log 0.335) : ℝ) := by
    have e1 : (0.335:ℝ) ^ h = Real.exp (h * Real.log 0.335) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have e2 : 0.335 * L ^ (-(0.335 * Real.log 0.335) : ℝ) =
        Real.exp (Real.log 0.335 + LL * (-(0.335 * Real.log 0.335))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hLpos]
    rw [e1, e2, one_div, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hlz.le (sub_nonpos.mpr hh)]
  set Q := L ^ (-(0.335 * Real.log 0.335) : ℝ) with hQdef
  -- the denominator
  have hD : 0 < L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hPQ : P * Q = (L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ))⁻¹ := by
    rw [hPdef, hQdef, ← Real.rpow_add hLpos, ← Real.rpow_neg hL0]
    congr 1
    ring
  have hDL : L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) ≤ L := by
    calc L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) ≤ L ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = L := Real.rpow_one L
  set D := L ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ) with hDdef
  have hKinv : y / (K:ℝ) ≤ 1.1 * y * D⁻¹ := by
    have hKpos : (0:ℝ) < K := by linarith
    have h5 : D * 1 ≤ 1.1 * (K:ℝ) := by linarith
    rw [div_le_iff₀ hKpos]
    have h6 : y * (D * 1) ≤ y * (1.1 * (K:ℝ)) := mul_le_mul_of_nonneg_left h5 hy0.le
    have h7 : 1.1 * y * D⁻¹ * (K:ℝ) = y * (1.1 * (K:ℝ)) * D⁻¹ := by ring
    rw [h7, ← div_eq_mul_inv, le_div_iff₀ hD]
    linarith
  have hhead2 : 2 * (2 * C1 * P / (0.335:ℝ) ^ h) * y ≤ 4 * C1 * 0.335 * y * D⁻¹ := by
    have h8 : P * (1 / (0.335:ℝ) ^ h) ≤ P * (0.335 * Q) := mul_le_mul_of_nonneg_left hzh2 hP.le
    have h9 : 2 * (2 * C1 * P / (0.335:ℝ) ^ h) * y = 4 * C1 * y * (P * (1 / (0.335:ℝ) ^ h)) := by
      ring
    have h10 : 4 * C1 * 0.335 * y * D⁻¹ = 4 * C1 * y * (P * (0.335 * Q)) := by
      rw [← hPQ]; ring
    rw [h9, h10]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hconst := const_bound
  rw [← hC1def] at hconst
  have hyD : 0 ≤ y * D⁻¹ := by positivity
  have hfinal : (4 * C1 * 0.335 + 1.1) * (y * D⁻¹) ≤ 3.29 / (1 - 0.335) * (y * D⁻¹) :=
    mul_le_mul_of_nonneg_right hconst hyD
  have hgoal : 3.29 * y / ((1 - 0.335) * D) = 3.29 / (1 - 0.335) * (y * D⁻¹) := by
    field_simp
  rw [hgoal]
  linarith


end OMA.Step_BN_count
-- proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H1.R1.H1.lean
-- Git blob 081654b5a2a99a356d8838866de6e0ccbd449497

/-
Prefix counts of odd partition values, restricted here to 64 and 1024.

Credit: @connoranderson, with the Euler-product inverse and byte-counting
argument of @csjune (PR 146025), which credits PR 34634 and its Kolberg proof.
-/
open PowerSeries PowerSeries.WithPiTopology Finset

namespace OddParityCertificate
/-- The Euler inverse from merged PR 34634 and its credited Kolberg proof. -/
theorem prod_eq_one :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

/-- The bound from the transfer theorem in merged PR 34634. -/
theorem z_square (z : ℤ) : z^2 ≤ (pentagonal z : ℤ) := by
  have hh := two_mul_natCast_pentagonal z
  rcases le_or_gt z 0 with hn|hp
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (show z-1≤0 by omega)]
  · nlinarith [mul_nonneg hp.le (show 0≤z-1 by omega)]

lemma mk_bits_xor (a b : ℕ) :
    (mk fun n ↦ if (a ^^^ b).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if a.testBit n then (1 : ZMod 2) else 0) +
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) := by
  ext n
  simp only [coeff_mk, map_add, Nat.testBit_xor]
  cases a.testBit n <;> cases b.testBit n <;> decide

lemma mk_bits_shift (b g : ℕ) :
    (mk fun n ↦ if (b <<< g).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * X ^ g := by
  ext n
  rw [coeff_mk, coeff_mul_X_pow', Nat.testBit_shiftLeft]
  by_cases h : g ≤ n <;> simp [h, coeff_mk]

lemma xor_product (b J : ℕ) (g : ℕ → ℕ) :
    (mk fun n ↦ if (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< g i)) J).testBit n
      then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * ∑ i ∈ Finset.range J, X ^ g i := by
  induction J with
  | zero => ext n; simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ← mk_bits_shift, ← mk_bits_xor]

lemma prefix_mul {N : ℕ} (F G U : (ZMod 2)⟦X⟧)
    (eqc : ∀ n < N, coeff n F = coeff n G) :
    ∀ n < N, coeff n (F*U) = coeff n (G*U) := by
  intro n hn
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  rw [eqc ij.1 (by omega)]

lemma neg_one_two (z : ℤ) : (Int.negOnePow z : ZMod 2) = 1 := by
  rcases z.even_or_odd with h | h
  · rw [Int.negOnePow_even _ h]; decide
  · rw [Int.negOnePow_odd _ h]; decide

lemma pentagonal_prefix (K N : ℕ) (hKN : N ≤ (K+1)^2) (n : ℕ) (hn : n < N) :
    coeff n (∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)) =
      coeff n (pentagonalSeries (ZMod 2)) := by
  rw [map_sum]
  by_cases hit : n ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hit
    have hz := z_square z
    have bound : (pentagonal z : ℤ) < ((K:ℤ)+1)^2 := by exact_mod_cast (lt_of_lt_of_le hn hKN)
    have hzK : -(K:ℤ) ≤ z ∧ z ≤ K := by
      constructor
      · by_contra! h
        have := mul_nonneg (show 0 ≤ -z-(K+1:ℤ) by omega) (show 0 ≤ -z+(K+1:ℤ) by omega)
        nlinarith
      · by_contra! h
        have := mul_nonneg (show 0 ≤ z-(K+1:ℤ) by omega) (show 0 ≤ z+(K+1:ℤ) by omega)
        nlinarith
    have hcast : (((z+K).toNat : ℕ) : ℤ) = z+K := Int.toNat_of_nonneg (by omega)
    rw [Finset.sum_eq_single (z+K).toNat]
    · rw [show (((z+K).toNat : ℕ) : ℤ)-K=z by omega, coeff_X_pow, if_pos rfl,
        coeff_pentagonalSeries_pentagonal, neg_one_two]
    · intro i _ hi
      have hd : pentagonal z ≠ pentagonal ((i:ℤ)-K) := by
        intro he
        have := pentagonal_injective he
        omega
      simp [coeff_X_pow, hd]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [coeff_pentagonalSeries_eq_zero _ hit]
    apply Finset.sum_eq_zero
    intro i _
    have hd : n ≠ pentagonal ((i:ℤ)-K) := fun h ↦ hit ⟨_, h.symm⟩
    simp [coeff_X_pow, hd]

lemma certificate {b N K : ℕ} (hKN : N ≤ (K+1)^2)
    (check : (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< pentagonal ((i:ℤ)-K))) (2*K+1)) % 2^N = 1) :
    ∀ n < N, b.testBit n = true ↔ Odd (Nat.partitionNumber n) := by
  let B : (ZMod 2)⟦X⟧ := mk fun n ↦ if b.testBit n then 1 else 0
  let E := pentagonalSeries (ZMod 2)
  let P := mk fun n ↦ (Nat.partitionNumber n : ZMod 2)
  let T := ∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)
  have finiteE : ∀ i < N, coeff i T = coeff i E := pentagonal_prefix K N hKN
  have inverse : ∀ i < N, coeff i (B*E) = coeff i 1 := by
    intro i hi
    have emul := prefix_mul T E B finiteE i hi
    rw [mul_comm T B, mul_comm E B] at emul
    rw [← emul]
    change coeff i ((mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * T) = _
    dsimp only [T]
    rw [← xor_product, coeff_mk, coeff_one]
    have hbit := congrArg (fun q : ℕ ↦ q.testBit i) check
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit
    rw [hbit]
    cases i with
    | zero => decide
    | succ j => simp [Nat.testBit_add_one]
  have hEP : E*P=1 := by rw [mul_comm]; exact prod_eq_one
  intro n hn
  have hp := prefix_mul (B*E) 1 P inverse n hn
  rw [mul_assoc, hEP, mul_one, one_mul] at hp
  simp only [B, P, coeff_mk] at hp
  have oddEq : Odd (Nat.partitionNumber n) ↔ (Nat.partitionNumber n : ZMod 2) = 1 := by
    rw [Nat.odd_iff]
    change _ ↔ (Nat.partitionNumber n : ZMod 2) = ((1:ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  rw [oddEq, ←hp]
  cases b.testBit n <;> decide

lemma byte_count (b : ℕ) :
    (∑ i ∈ Finset.range 8, if b.testBit i then 1 else 0) =
    (let x := b % 256
     let u := x - ((x >>> 1) &&& 85)
     let v := (u &&& 51) + ((u >>> 2) &&& 51)
     (v + (v >>> 4)) &&& 15) := by
  have table : ∀ a : Fin 256,
      (∑ i ∈ Finset.range 8, if a.val.testBit i then 1 else 0) =
      (let u := a.val - ((a.val >>> 1) &&& 85)
       let v := (u &&& 51) + ((u >>> 2) &&& 51)
       (v + (v >>> 4)) &&& 15) := by decide +kernel
  rw [← table ⟨b%256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.testBit_mod_two_pow b 8 i
  simp only [decide_eq_true (Finset.mem_range.mp hi), Bool.true_and] at h
  rw [h]

/-- Split into bytes before evaluating their Hamming weights. -/
lemma byte_tree (d b : ℕ) :
    (∑ i ∈ Finset.range (2^(d+3)), if b.testBit i then 1 else 0) =
    Nat.rec (motive := fun _ ↦ ℕ → ℕ)
      (fun n ↦ let x := n % 256
               let u := x - ((x >>> 1) &&& 85)
               let v := (u &&& 51) + ((u >>> 2) &&& 51)
               (v + (v >>> 4)) &&& 15)
      (fun j f x ↦ f (x % 2^(2^(j+3))) + f (x >>> 2^(j+3))) d b := by
  induction d generalizing b with
  | zero => exact byte_count b
  | succ d ih =>
    rw [show d+1+3=(d+3)+1 by omega, pow_succ, Nat.mul_two, Finset.sum_range_add]
    change _ + _ = _ + _
    congr 1
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
    · simpa only [Nat.testBit_shiftRight] using ih (b >>> 2^(d+3))

lemma count_from_certificate (b m : ℕ) (hc : ∀ i < m, b.testBit i = true ↔ Odd (Nat.partitionNumber i)) :
    ((Finset.range m).filter fun i ↦ Odd (Nat.partitionNumber i)).card =
    ∑ i ∈ Finset.range m, if b.testBit i then 1 else 0 := by
  symm
  calc
    _ = ∑ i ∈ Finset.range m, if Odd (Nat.partitionNumber i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hc i (Finset.mem_range.mp hi)]
    _ = _ := by simp


/-- Multiply the sixteen polynomials E(X^(2^j)) in F₂[X]/(X^65536).
The inverse-product certificate below checks every coefficient independently. -/
private def bits : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 1 (fun j acc ↦
    let stride := 2^j
    let K := 256 >>> (j/2)
    (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i product ↦
      let shift := stride * pentagonal ((i:ℤ)-K)
      if shift < 65536 then product ^^^ (acc <<< shift) else product) (2*K+1)) % 2^65536) 16

set_option maxRecDepth 100000 in
private theorem valid : ∀ i < 65536, bits.testBit i = true ↔ Odd (Nat.partitionNumber i) := by
  apply @certificate bits 65536 256 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
theorem prefix64 :
    ((Finset.range 64).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 37 := by
  rw [count_from_certificate bits 64 (fun i hi ↦ valid i (by omega))]
  rw [show (64:ℕ) = 2^(3+3) by decide, byte_tree 3 bits]
  decide +kernel

set_option maxRecDepth 100000 in
theorem prefix1024 :
    ((Finset.range 1024).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 537 := by
  rw [count_from_certificate bits 1024 (fun i hi ↦ valid i (by omega))]
  rw [show (1024:ℕ) = 2^(7+3) by decide, byte_tree 7 bits]
  decide +kernel

end OddParityCertificate
-- reductions/PartitionParity.bellaiche_nicolas.even.R2.H2.R1.lean
-- Git blob 168457b64d50db9c828b5b008484cdfdcb90dd4f
-- Credit: Amit Pinchasi, commit cb467098524d64d4f5401418520ca48ab409822f.
-- Only the Hecke annihilation statement is adapted here, lines 26–33.
-- The original proof also applies at t = 1 (use (t - 1) + 1 = t).
namespace BNDescent
def H1 : Prop :=
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  ∀ (t : ℕ), 1 ≤ t → ∀ (l : List ℕ), l.length = 2 ^ (t - 1) →
    (∀ p ∈ l, Nat.Prime p ∧ p ≠ 2) →
    ∀ u : ℕ,
      l.foldr (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then a (r / p) else 0)
        (fun n => PowerSeries.coeff n (delta ^ ((4 ^ t - 1) / 3))) u = 0
end BNDescent
-- proofs/PartitionParity.bellaiche_nicolas.even.R2.H2.R1.H1.lean
-- Git blob 0a23b60a8c0fe58d8b1422bc491cea1071552732

-- Step PartitionParity.bellaiche_nicolas.even.R2.H2.R1.H1: hypothesis H1 of reduction PartitionParity.bellaiche_nicolas.even.R2.H2.R1
-- Credit: @illya-naumov

/-
# Nicolas-Serre Theorem 1: Order of Nilpotency of Mod-2 Hecke Operators on Delta^((4^t - 1)/3)

We establish Theorem 1 of Nicolas and Serre (CRAS 350, 2012):
1. Level-1 integral modular forms `E₄`, `E₆`, `Δ`, Miller's mod-2 polynomial expansion in `J`
   with degree bound `≤ r`, and uniqueness/parity properties of `𝔽₂[J]`.
2. Mod-2 Hecke operators `heckeOp p` / `Tp p` (pairwise commuting and annihilating `J`),
   power-sum modular forms `Psum p k`, and the mod-2 action `Tp p (J^k) ∈ 𝔽₂[J]` of degree `≤ k`.
3. Power-sum Vieta recurrence, Newton's identities, exact computation of `E_r(3)` (`r ≤ 4`) and
   `E_r(5)` (`r ≤ 6`) modulo 2, and exact recurrences and base cases for `T₃` and `T₅`.
4. Closed-form binomial/Lucas polynomials `t3Poly`, `t5Poly` matching `T₃(J^k)` and `T₅(J^k)`.
5. Base-4 bitwise codes `(eCode, oCode, wCode)`, unitriangularity of `T₃` and `T₅`,
   filtration drop for all odd-prime `T_p`, and annihilation at `k = (4^t - 1)/3`.
-/

namespace NicolasSerreProof

open UpperHalfPlane ModularForm SlashInvariantForm ModularFormClass MatrixGroups
  EisensteinSeries Finset Polynomial Filter Function
open scoped BigOperators Nat ArithmeticFunction.sigma Manifold ModularForm

/- ## Part A: Integral q-expansions of E₄, E₆, Δ, and Δ mod 2 = J -/

private lemma bernoulli_coeff_four : -(2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = 240 := by
  have h1 := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ 1
  rw [ModularForm.E₄_qExpansion_coeff_one] at h1
  have hs : (ArithmeticFunction.sigma 3 1 : ℂ) = 1 := by simp
  simpa [hs] using h1.symm

private lemma bernoulli_coeff_six : -(2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = -504 := by
  have h1 := EisensteinSeries.E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ 1
  rw [ModularForm.E₆_qExpansion_coeff_one] at h1
  have hs : (ArithmeticFunction.sigma 5 1 : ℂ) = 1 := by simp
  simpa [hs] using h1.symm

private noncomputable def Aℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 3 m : ℤ)

private noncomputable def Bℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 5 m : ℤ)

private noncomputable def E₄ℤ : PowerSeries ℤ :=
  1 + PowerSeries.C (240 : ℤ) * Aℤ

private noncomputable def E₆ℤ : PowerSeries ℤ :=
  1 - PowerSeries.C (504 : ℤ) * Bℤ

private lemma Aℤ_coeff (m : ℕ) :
    Aℤ.coeff m = if m = 0 then 0 else (ArithmeticFunction.sigma 3 m : ℤ) := by
  simp [Aℤ]

private lemma Bℤ_coeff (m : ℕ) :
    Bℤ.coeff m = if m = 0 then 0 else (ArithmeticFunction.sigma 5 m : ℤ) := by
  simp [Bℤ]

private lemma E₄_qExpansion_eq :
    qExpansion 1 ModularForm.E₄ = E₄ℤ.map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E₄ℤ]
  by_cases hm : m = 0
  · subst hm
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_mul,
      PowerSeries.constantCoeff_C, E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩]
    have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
      simp [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]
    simp [hA0]
  · have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ m
    rw [if_neg hm, bernoulli_coeff_four] at hc
    rw [map_add, PowerSeries.coeff_one, if_neg hm, zero_add, PowerSeries.coeff_C_mul, Aℤ_coeff,
      if_neg hm]
    simpa [hm] using hc

private lemma E₆_qExpansion_eq :
    qExpansion 1 ModularForm.E₆ = E₆ℤ.map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E₆ℤ]
  by_cases hm : m = 0
  · subst hm
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_C, E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3, rfl⟩]
    have hB0 : PowerSeries.constantCoeff Bℤ = 0 := by
      simp [← PowerSeries.coeff_zero_eq_constantCoeff, Bℤ_coeff]
    simp [hB0]
  · have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ m
    rw [if_neg hm, bernoulli_coeff_six] at hc
    rw [map_sub, PowerSeries.coeff_one, if_neg hm, zero_sub, PowerSeries.coeff_C_mul, Bℤ_coeff,
      if_neg hm]
    simpa [hm, neg_mul] using hc

private lemma mod24_helper (d : ℕ) :
    (5 * d ^ 3 + 7 * d ^ 5) % 24 = if d % 2 = 0 then 0 else 12 := by
  have hr : d % 24 < 24 := Nat.mod_lt d (by decide)
  have hd2 : d % 2 = (d % 24) % 2 := by omega
  have hpow3 : d ^ 3 % 24 = (d % 24) ^ 3 % 24 := Nat.pow_mod d 3 24
  have hpow5 : d ^ 5 % 24 = (d % 24) ^ 5 % 24 := Nat.pow_mod d 5 24
  have hmod : (5 * d ^ 3 + 7 * d ^ 5) % 24 = (5 * (d % 24) ^ 3 + 7 * (d % 24) ^ 5) % 24 := by
    rw [Nat.add_mod, Nat.mul_mod 5, hpow3, ← Nat.mul_mod 5, Nat.mul_mod 7, hpow5, ← Nat.mul_mod 7,
      ← Nat.add_mod]
  rw [hmod, hd2]
  interval_cases (d % 24) <;> decide

private lemma dvd_twelve_linear_comb (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  set n := 5 * d ^ 3 + 7 * d ^ 5
  have h := mod24_helper d
  have hdiv : 24 * (n / 24) + n % 24 = n := Nat.div_add_mod n 24
  by_cases hd : d % 2 = 0
  · rw [if_pos hd] at h
    exact ⟨2 * (n / 24), by omega⟩
  · rw [if_neg hd] at h
    exact ⟨2 * (n / 24) + 1, by omega⟩

private lemma linear_comb_div_twelve_mod_two (d : ℕ) :
    ((5 * d ^ 3 + 7 * d ^ 5) / 12) % 2 = d % 2 := by
  set n := 5 * d ^ 3 + 7 * d ^ 5
  have h := mod24_helper d
  have hdiv : 24 * (n / 24) + n % 24 = n := Nat.div_add_mod n 24
  by_cases hd : d % 2 = 0
  · rw [if_pos hd] at h
    have hn : n = 12 * (2 * (n / 24)) := by omega
    rw [hn, Nat.mul_div_right _ (by decide)]
    omega
  · rw [if_neg hd] at h
    have hn : n = 12 * (2 * (n / 24) + 1) := by omega
    rw [hn, Nat.mul_div_right _ (by decide)]
    omega

private noncomputable def Lℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 0
    else ∑ d ∈ m.divisors, (((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ)

private lemma Lℤ_coeff (m : ℕ) :
    Lℤ.coeff m =
      if m = 0 then 0 else ∑ d ∈ m.divisors, (((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ) := by
  simp [Lℤ]

private lemma twelve_mul_Lℤ :
    PowerSeries.C (12 : ℤ) * Lℤ = PowerSeries.C (5 : ℤ) * Aℤ + PowerSeries.C (7 : ℤ) * Bℤ := by
  ext m
  simp only [map_add, PowerSeries.coeff_C_mul, Lℤ_coeff, Aℤ_coeff, Bℤ_coeff]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm, if_neg hm, if_neg hm]
    simp only [ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := dvd_twelve_linear_comb d
    have hnat : 12 * ((5 * d ^ 3 + 7 * d ^ 5) / 12) = 5 * d ^ 3 + 7 * d ^ 5 :=
      Nat.mul_div_cancel' hd
    exact_mod_cast hnat

private noncomputable def Δℤ : PowerSeries ℤ :=
  Lℤ + PowerSeries.C (100 : ℤ) * Aℤ ^ 2 + PowerSeries.C (8000 : ℤ) * Aℤ ^ 3 -
    PowerSeries.C (147 : ℤ) * Bℤ ^ 2

private lemma Δℤ_coeff_zero : Δℤ.coeff 0 = 0 := by
  have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]; simp
  have hB0 : PowerSeries.constantCoeff Bℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Bℤ_coeff]; simp
  have hL0 : PowerSeries.constantCoeff Lℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Lℤ_coeff]; simp
  rw [Δℤ, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_add, map_add, map_mul, map_mul,
    map_mul, map_pow, map_pow, map_pow, hA0, hB0, hL0]
  ring

private lemma Δℤ_relation :
    PowerSeries.C (1728 : ℤ) * Δℤ = E₄ℤ ^ 3 - E₆ℤ ^ 2 := by
  have h12 := twelve_mul_Lℤ
  have h1728 : (PowerSeries.C (1728 : ℤ) : PowerSeries ℤ) =
      PowerSeries.C (144 : ℤ) * PowerSeries.C (12 : ℤ) := by
    rw [← map_mul]; norm_num
  have h100 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (100 : ℤ) = PowerSeries.C (172800 : ℤ) := by
    rw [← map_mul]; norm_num
  have h8000 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (8000 : ℤ) = PowerSeries.C (13824000 : ℤ) := by
    rw [← map_mul]; norm_num
  have h147 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (147 : ℤ) = PowerSeries.C (254016 : ℤ) := by
    rw [← map_mul]; norm_num
  calc
    PowerSeries.C (1728 : ℤ) * Δℤ
        = PowerSeries.C (144 : ℤ) * (PowerSeries.C (12 : ℤ) * Lℤ) +
            PowerSeries.C (172800 : ℤ) * Aℤ ^ 2 + PowerSeries.C (13824000 : ℤ) * Aℤ ^ 3 -
            PowerSeries.C (254016 : ℤ) * Bℤ ^ 2 := by
          rw [Δℤ, mul_sub, mul_add, mul_add, ← mul_assoc (PowerSeries.C 1728), h100,
            ← mul_assoc (PowerSeries.C 1728), h8000, ← mul_assoc (PowerSeries.C 1728), h147,
            h1728, mul_assoc (PowerSeries.C 144)]
    _ = PowerSeries.C (144 : ℤ) * (PowerSeries.C (5 : ℤ) * Aℤ + PowerSeries.C (7 : ℤ) * Bℤ) +
            PowerSeries.C (172800 : ℤ) * Aℤ ^ 2 + PowerSeries.C (13824000 : ℤ) * Aℤ ^ 3 -
            PowerSeries.C (254016 : ℤ) * Bℤ ^ 2 := by
          rw [h12]
    _ = (1 + PowerSeries.C (240 : ℤ) * Aℤ) ^ 3 - (1 - PowerSeries.C (504 : ℤ) * Bℤ) ^ 2 := by
          have hc1 : PowerSeries.C (144 : ℤ) * PowerSeries.C (5 : ℤ) = PowerSeries.C (720 : ℤ) := by
            rw [← map_mul]; norm_num
          have hc2 : PowerSeries.C (144 : ℤ) * PowerSeries.C (7 : ℤ) = PowerSeries.C (1008 : ℤ) := by
            rw [← map_mul]; norm_num
          have hc3 : (3 : PowerSeries ℤ) * PowerSeries.C (240 : ℤ) = PowerSeries.C (720 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_mul]; norm_num
          have hc4 : (3 : PowerSeries ℤ) * PowerSeries.C (240 : ℤ) ^ 2 = PowerSeries.C (172800 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_pow, ← map_mul]; norm_num
          have hc5 : PowerSeries.C (240 : ℤ) ^ 3 = PowerSeries.C (13824000 : ℤ) := by
            rw [← map_pow]; norm_num
          have hc6 : (2 : PowerSeries ℤ) * PowerSeries.C (504 : ℤ) = PowerSeries.C (1008 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_mul]; norm_num
          have hc7 : PowerSeries.C (504 : ℤ) ^ 2 = PowerSeries.C (254016 : ℤ) := by
            rw [← map_pow]; norm_num
          rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2, ← hc3, ← hc4, ← hc5, ← hc6, ← hc7]
          ring
    _ = E₄ℤ ^ 3 - E₆ℤ ^ 2 := rfl

private lemma delta_qExpansion_eq :
    qExpansion 1 ModularForm.discriminant = Δℤ.map (Int.castRingHom ℂ) := by
  let G : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
      ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)
  have hG_apply : ∀ z : ℍ, G z = (1728 : ℂ) * ModularForm.discriminant z := by
    intro z
    change (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) = 1728 * ModularForm.discriminant z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  have hqG : qExpansion 1 G =
      ((qExpansion 1 ModularForm.E₄) ^ 3 - (qExpansion 1 ModularForm.E₆) ^ 2) := by
    dsimp [G]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.coe_mcast, ModularForm.coe_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hG_smul : (G : ℍ → ℂ) = (1728 : ℂ) • (ModularForm.discriminant : ℍ → ℂ) := by
    ext z; exact hG_apply z
  have hΔ_smul : qExpansion 1 ((1728 : ℂ) • (ModularForm.discriminant : ℍ → ℂ)) =
      (1728 : ℂ) • qExpansion 1 ModularForm.discriminant :=
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL 1728 CuspForm.discriminant
  have h1728 : (1728 : ℂ) • qExpansion 1 ModularForm.discriminant =
      (1728 : ℂ) • Δℤ.map (Int.castRingHom ℂ) := by
    calc (1728 : ℂ) • qExpansion 1 ModularForm.discriminant
        = qExpansion 1 G := by rw [← hΔ_smul, ← hG_smul]
      _ = (E₄ℤ ^ 3 - E₆ℤ ^ 2).map (Int.castRingHom ℂ) := by
          rw [hqG, E₄_qExpansion_eq, E₆_qExpansion_eq, map_sub, map_pow, map_pow]
      _ = (PowerSeries.C (1728 : ℤ) * Δℤ).map (Int.castRingHom ℂ) := by rw [← Δℤ_relation]
      _ = (1728 : ℂ) • Δℤ.map (Int.castRingHom ℂ) := by
          ext m
          rw [map_mul, PowerSeries.map_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul,
            PowerSeries.coeff_map, smul_eq_mul, eq_intCast, Int.cast_ofNat]
  ext m
  have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) h1728
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at hm
  exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hm

private lemma delta_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => (Δℤ.coeff n : ℂ) • Periodic.qParam (1 : ℝ) τ ^ n)
      (ModularForm.discriminant τ) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    CuspForm.discriminant.holo'
    (by
      have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
        ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
      exact ModularFormClass.bdd_at_infty CuspForm.discriminant)
    τ
  rw [CuspForm.coe_discriminant, delta_qExpansion_eq] at h
  simpa only [PowerSeries.coeff_map, eq_intCast] using h

private lemma Δℤ_coeff_one : Δℤ.coeff 1 = 1 := by
  have h := congr_arg (fun f : PowerSeries ℂ => f.coeff 1) delta_qExpansion_eq
  rw [ModularForm.discriminant_qExpansion_coeff_one, PowerSeries.coeff_map, eq_intCast] at h
  exact_mod_cast h.symm

private lemma E₄ℤ_mod2 : E₄ℤ.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext m
  rw [E₄ℤ, map_add, map_one, map_mul, PowerSeries.map_C]
  have h240 : Int.castRingHom (ZMod 2) (240 : ℤ) = 0 := by decide
  rw [h240, map_zero, zero_mul, add_zero]

private noncomputable def S₂ : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ZMod 2)

private lemma Δℤ_mod2_eq_S₂ :
    Δℤ.map (Int.castRingHom (ZMod 2)) = S₂ + S₂ ^ 2 := by
  have hL : Lℤ.map (Int.castRingHom (ZMod 2)) = S₂ := by
    ext n
    simp only [PowerSeries.coeff_map, Lℤ_coeff, S₂, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (((((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ) : ZMod 2)) = (d : ZMod 2)
      rw [Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
      exact linear_comb_div_twelve_mod_two d
  have hB : Bℤ.map (Int.castRingHom (ZMod 2)) = S₂ := by
    ext n
    simp only [PowerSeries.coeff_map, Bℤ_coeff, S₂, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, ArithmeticFunction.sigma_apply, Nat.cast_sum]
      simp only [Nat.cast_pow, map_sum, map_pow]
      refine Finset.sum_congr rfl fun d _ => ?_
      change ((d : ZMod 2) ^ 5) = (d : ZMod 2)
      have hpow5 : ∀ x : ZMod 2, x ^ 5 = x := fun x => by fin_cases x <;> rfl
      exact hpow5 (d : ZMod 2)
  have h100 : Int.castRingHom (ZMod 2) (100 : ℤ) = 0 := by decide
  have h8000 : Int.castRingHom (ZMod 2) (8000 : ℤ) = 0 := by decide
  have h147 : Int.castRingHom (ZMod 2) (147 : ℤ) = 1 := by decide
  simp only [Δℤ, map_sub, map_add, map_mul, map_pow, PowerSeries.map_C, h100, h8000, h147,
    map_zero, map_one, zero_mul, add_zero, one_mul, hL, hB]
  ext m
  rw [map_sub, map_add, sub_eq_add_neg]
  congr 1
  have hneg : ∀ x : ZMod 2, -x = x := fun x => by fin_cases x <;> rfl
  exact hneg _

private lemma odd_divisors_card_mod2 {u : ℕ} (hu : Odd u) :
    ((u.divisors.card : ℕ) : ZMod 2) = if IsSquare u then 1 else 0 := by
  classical
  have hu0 : u ≠ 0 := hu.pos.ne'
  let fixed := u.divisors.filter (fun d => d * d = u)
  let nonfixed := u.divisors.filter (fun d => d * d ≠ u)
  have hpart : u.divisors.card = fixed.card + nonfixed.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun d => d * d = u)]
  let low := nonfixed.filter (fun d => d < u / d)
  let high := nonfixed.filter (fun d => u / d < d)
  have hnf_split : nonfixed.card = low.card + high.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun d => d < u / d) (s := nonfixed)]
    congr 2
    ext d
    simp only [Finset.mem_filter, high, nonfixed]
    constructor
    · rintro ⟨⟨hd, hne⟩, hnlt⟩
      refine ⟨⟨hd, hne⟩, ?_⟩
      have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hd_dvd
      by_contra hnot
      have heq : d = u / d := by omega
      apply hne
      conv_rhs => rw [← hmul]
      rw [← heq]
    · rintro ⟨⟨hd, hne⟩, hgt⟩
      exact ⟨⟨hd, hne⟩, by omega⟩
  have div_div_dvd : ∀ {d : ℕ}, d ∣ u → u / (u / d) = d := by
    intro d hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hu.pos
    have hq_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu.pos hd_dvd) hd_pos
    exact Nat.div_eq_of_eq_mul_left hq_pos (Nat.mul_div_cancel' hd_dvd).symm
  have hcard_lh : low.card = high.card := by
    refine Finset.card_bij (fun d _ => u / d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, low, nonfixed] at hd
      rcases hd with ⟨⟨hdu, hne⟩, hlt⟩
      have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hdu
      have hq_mem : u / d ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hu0⟩
      have hq_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu.pos hd_dvd) (Nat.pos_of_mem_divisors hdu)
      have hdiv_div : u / (u / d) = d := div_div_dvd hd_dvd
      have hmul : (u / d) * d = u := Nat.div_mul_cancel hd_dvd
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq_mem, fun hsq => hne ?_⟩, ?_⟩
      · have hqd : u / d = d := Nat.eq_of_mul_eq_mul_left hq_pos (hsq.trans hmul.symm)
        nlinarith
      · rw [hdiv_div]; exact hlt
    · intro a ha b hb hab
      simp only [Finset.mem_filter, low, nonfixed] at ha hb
      have had : a ∣ u := Nat.dvd_of_mem_divisors ha.1.1
      have hbd : b ∣ u := Nat.dvd_of_mem_divisors hb.1.1
      rw [← div_div_dvd had, ← div_div_dvd hbd, hab]
    · intro q hq
      simp only [Finset.mem_filter, high, nonfixed] at hq
      rcases hq with ⟨⟨hqu, hne⟩, hgt⟩
      have hq_dvd : q ∣ u := Nat.dvd_of_mem_divisors hqu
      have hd_mem : u / q ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq_dvd, hu0⟩
      have hd_pos : 0 < u / q := Nat.div_pos (Nat.le_of_dvd hu.pos hq_dvd) (Nat.pos_of_mem_divisors hqu)
      have hdiv_div : u / (u / q) = q := div_div_dvd hq_dvd
      have hmul : (u / q) * q = u := Nat.div_mul_cancel hq_dvd
      refine ⟨u / q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_mem, fun hsq => hne ?_⟩, ?_⟩, hdiv_div⟩
      · have hqd : u / q = q := Nat.eq_of_mul_eq_mul_left hd_pos (hsq.trans hmul.symm)
        nlinarith
      · rw [hdiv_div]; exact hgt
  have hnf_mod2 : ((nonfixed.card : ℕ) : ZMod 2) = 0 := by
    rw [hnf_split, hcard_lh, Nat.cast_add]
    have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
    exact hadd_self _
  have hfix_sub : fixed.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨_, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb2⟩ := Finset.mem_filter.mp hb
    nlinarith
  rw [hpart, Nat.cast_add, hnf_mod2, add_zero]
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    have hk0 : k ≠ 0 := by
      rintro rfl; simp at hk; exact absurd hk hu0
    have hmem : k ∈ fixed :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨k, hk⟩, hu0⟩, hk.symm⟩
    have hpos : 0 < fixed.card := Finset.card_pos.mpr ⟨k, hmem⟩
    have heq1 : fixed.card = 1 := by omega
    simp [heq1]
  · have hempty : fixed = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      exact hex ⟨d, (Finset.mem_filter.mp hd).2.symm⟩
    simp [hempty]

open Classical in
private lemma S₂_coeff (m : ℕ) :
    S₂.coeff m = if ∃ a k : ℕ, Odd k ∧ m = 2 ^ a * k ^ 2 then 1 else 0 := by
  simp only [S₂, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    have hex : ¬ ∃ a k : ℕ, Odd k ∧ (0 : ℕ) = 2 ^ a * k ^ 2 := by
      rintro ⟨a, k, hk, heq⟩
      have hkpos : 0 < k := hk.pos
      have hpos : 0 < 2 ^ a * k ^ 2 := by positivity
      omega
    rw [if_neg hex]
    simp
  · obtain ⟨a, u, hu_odd, hu_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 2 Nat.prime_two.ne_one
    have hu_odd' : Odd u := Nat.odd_iff.mpr (by omega)
    have hm_eq : m = 2 ^ a * u := by rw [hu_eq]
    have hsplit : (∑ d ∈ m.divisors, (d : ZMod 2)) = ((u.divisors.card : ℕ) : ZMod 2) := by
      have hodd_divs : m.divisors.filter Odd = u.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, hm_eq]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hdodd⟩
          have hcop : Nat.Coprime d (2 ^ a) :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr hdodd.not_two_dvd_nat).pow_left a).symm
          exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hu_odd'.pos.ne'⟩
        · rintro ⟨hdvd, _⟩
          have hd_odd : Odd d := hu_odd'.of_dvd_nat hdvd
          exact ⟨⟨dvd_mul_of_dvd_right hdvd _, by omega⟩, hd_odd⟩
      calc (∑ d ∈ m.divisors, (d : ZMod 2))
          = ∑ d ∈ m.divisors.filter Odd, (d : ZMod 2) +
              ∑ d ∈ m.divisors.filter (fun d => ¬ Odd d), (d : ZMod 2) :=
            (Finset.sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d : ZMod 2))).symm
        _ = ∑ _d ∈ u.divisors, (1 : ZMod 2) + 0 := by
            congr 1
            · rw [hodd_divs]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_odd : Odd d := hu_odd'.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
              exact hd_odd.natCast_zmod_two
            · refine Finset.sum_eq_zero fun d hd => ?_
              have hne : Even d := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
              exact hne.natCast_zmod_two
        _ = ((u.divisors.card : ℕ) : ZMod 2) := by simp
    rw [hsplit, odd_divisors_card_mod2 hu_odd']
    have hequiv : IsSquare u ↔ ∃ a k : ℕ, Odd k ∧ m = 2 ^ a * k ^ 2 := by
      constructor
      · rintro ⟨k, hk⟩
        have hk_odd : Odd k := hu_odd'.of_dvd_nat ⟨k, hk⟩
        exact ⟨a, k, hk_odd, by rw [hm_eq, hk, sq]⟩
      · rintro ⟨b, k, hk_odd, hmb⟩
        have hcop : Nat.Coprime (2 ^ a) (k ^ 2) :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat).pow_right 2).pow_left a
        have ha_dvd : 2 ^ a ∣ 2 ^ b * k ^ 2 := by
          rw [← hmb, hm_eq]; exact dvd_mul_right _ _
        have hb_dvd : 2 ^ b ∣ 2 ^ a * u := by
          rw [← hm_eq, hmb]; exact dvd_mul_right _ _
        have ha_le_b : 2 ^ a ∣ 2 ^ b := hcop.dvd_of_dvd_mul_right ha_dvd
        have hcop2 : Nat.Coprime (2 ^ b) u :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd'.not_two_dvd_nat).pow_left b
        have hb_le_a : 2 ^ b ∣ 2 ^ a := hcop2.dvd_of_dvd_mul_right hb_dvd
        have heq_pow : 2 ^ a = 2 ^ b := Nat.dvd_antisymm ha_le_b hb_le_a
        rw [hm_eq, ← heq_pow] at hmb
        have hu_sq : u = k ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) hmb
        exact ⟨k, by rw [hu_sq, sq]⟩
    by_cases hsq : IsSquare u
    · rw [if_pos hsq, if_pos (hequiv.mp hsq)]
    · rw [if_neg hsq, if_neg (fun h => hsq (hequiv.mpr h))]

private lemma S₂_sq_coeff (m : ℕ) :
    (S₂ ^ 2).coeff m = if 2 ∣ m then S₂.coeff (m / 2) else 0 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  by_cases hm : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hm
    have hk_div : 2 * k / 2 = k := by omega
    rw [if_pos (dvd_mul_right 2 k), hk_div]
    have hsplit : Finset.range (2 * k + 1) =
        insert k (Finset.range k ∪ (Finset.Ioc k (2 * k))) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hmem : k ∉ Finset.range k ∪ Finset.Ioc k (2 * k) := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ioc k (2 * k)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hmem, Finset.sum_union hdisj]
    have hsym : ∑ i ∈ Finset.Ioc k (2 * k), S₂.coeff i * S₂.coeff (2 * k - i) =
        ∑ i ∈ Finset.range k, S₂.coeff i * S₂.coeff (2 * k - i) := by
      refine Finset.sum_bij (fun i _ => 2 * k - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        simp only [Finset.mem_Ioc] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨2 * k - j, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        rw [mul_comm, show 2 * k - (2 * k - i) = i by omega]
    rw [hsym, add_comm (S₂.coeff k * S₂.coeff (2 * k - k)), hadd_self, zero_add]
    have hmid : 2 * k - k = k := by omega
    rw [hmid]
    generalize S₂.coeff k = c
    fin_cases c <;> rfl
  · rw [if_neg hm]
    have hpart : Finset.range (m + 1) = Finset.range (m / 2 + 1) ∪ Finset.Ioc (m / 2) m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (m / 2 + 1)) (Finset.Ioc (m / 2) m) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ioc]; omega
    rw [hpart, Finset.sum_union hdisj]
    have hsym : ∑ i ∈ Finset.Ioc (m / 2) m, S₂.coeff i * S₂.coeff (m - i) =
        ∑ i ∈ Finset.range (m / 2 + 1), S₂.coeff i * S₂.coeff (m - i) := by
      refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        simp only [Finset.mem_Ioc] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        rw [mul_comm, show m - (m - i) = i by omega]
    rw [hsym, hadd_self]

open Classical in
private lemma S₂_add_sq_eq_J :
    S₂ + S₂ ^ 2 = PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0 := by
  ext n
  simp only [map_add, PowerSeries.coeff_mk]
  rw [S₂_sq_coeff]
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  by_cases hn2 : 2 ∣ n
  · rw [if_pos hn2]
    have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hn2)
    rw [if_neg (fun h => hnot_odd h.1)]
    by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.zero_div, S₂_coeff 0]
      exact hadd_self _
    · obtain ⟨k, rfl⟩ := hn2
      have hdiv : 2 * k / 2 = k := by omega
      rw [hdiv, S₂_coeff (2 * k), S₂_coeff k]
      have heq_ex : (∃ a m : ℕ, Odd m ∧ 2 * k = 2 ^ a * m ^ 2) ↔
          (∃ a m : ℕ, Odd m ∧ k = 2 ^ a * m ^ 2) := by
        constructor
        · rintro ⟨a, m, hm, hmk⟩
          cases a with
          | zero =>
            have : Even (m ^ 2) := even_iff_two_dvd.mpr ⟨k, by simpa using hmk.symm⟩
            exact absurd (hm.pow) (Nat.not_odd_iff_even.mpr this)
          | succ a' =>
            refine ⟨a', m, hm, ?_⟩
            rw [pow_succ', mul_assoc] at hmk
            exact Nat.eq_of_mul_eq_mul_left (by decide) hmk
        · rintro ⟨a, m, hm, hkm⟩
          exact ⟨a + 1, m, hm, by rw [pow_succ', mul_assoc, hkm]⟩
      rw [heq_ex]
      exact hadd_self _
  · rw [if_neg hn2, add_zero, S₂_coeff n]
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hequiv : (∃ a k : ℕ, Odd k ∧ n = 2 ^ a * k ^ 2) ↔ (Odd n ∧ IsSquare n) := by
      constructor
      · rintro ⟨a, k, _, heq⟩
        cases a with
        | zero => exact ⟨hn_odd, ⟨k, by simpa [sq] using heq⟩⟩
        | succ a' =>
          exfalso
          apply hn2
          rw [heq, pow_succ', mul_assoc]
          exact dvd_mul_right _ _
      · rintro ⟨_, ⟨k, hk⟩⟩
        have hk_odd : Odd k := hn_odd.of_dvd_nat ⟨k, hk⟩
        exact ⟨0, k, hk_odd, by simpa [sq] using hk⟩
    by_cases h : Odd n ∧ IsSquare n
    · rw [if_pos h, if_pos (hequiv.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hequiv.mp h'))]

open Classical in
private lemma Δℤ_mod2_eq_J :
    Δℤ.map (Int.castRingHom (ZMod 2)) =
      PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0 := by
  rw [Δℤ_mod2_eq_S₂, S₂_add_sq_eq_J]

/- ## Part B: Integral Miller Expansion on ModularForm 𝒮ℒ (12 * r) -/

private lemma exists_integral_quot_of_delta_mul (gℤ : PowerSeries ℤ) (hℂ : PowerSeries ℂ)
    (hmul : gℤ.map (Int.castRingHom ℂ) = Δℤ.map (Int.castRingHom ℂ) * hℂ) :
    ∃ hℤ : PowerSeries ℤ, hℂ = hℤ.map (Int.castRingHom ℂ) := by
  have hcoeff : ∀ n : ℕ, ∃ z : ℤ, hℂ.coeff n = (z : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hmn := congr_arg (fun s : PowerSeries ℂ => s.coeff (n + 1)) hmul
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmn
      have hsplit : Finset.range (n + 2) =
          insert 0 (insert 1 (Finset.Icc 2 (n + 1))) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hmn
      have h0 : (Δℤ.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
        rw [PowerSeries.coeff_map, Δℤ_coeff_zero, map_zero]
      have h1 : (Δℤ.map (Int.castRingHom ℂ)).coeff 1 = 1 := by
        rw [PowerSeries.coeff_map, Δℤ_coeff_one, map_one]
      dsimp only at hmn
      rw [h0, zero_mul, zero_add, h1, one_mul, show n + 1 - 1 = n by omega] at hmn
      have hex : ∀ x ∈ Finset.Icc 2 (n + 1), ∃ z : ℤ, hℂ.coeff (n + 1 - x) = (z : ℂ) := by
        intro x hx
        simp only [Finset.mem_Icc] at hx
        exact ih (n + 1 - x) (by omega)
      let f (x : ℕ) : ℤ := if hx : x ∈ Finset.Icc 2 (n + 1) then Classical.choose (hex x hx) else 0
      have hf : ∀ x ∈ Finset.Icc 2 (n + 1), hℂ.coeff (n + 1 - x) = (f x : ℂ) := by
        intro x hx
        simp only [f, dif_pos hx]
        exact Classical.choose_spec (hex x hx)
      let S : ℤ := ∑ x ∈ Finset.Icc 2 (n + 1), Δℤ.coeff x * f x
      have hS : (∑ x ∈ Finset.Icc 2 (n + 1),
          (Δℤ.map (Int.castRingHom ℂ)).coeff x * hℂ.coeff (n + 1 - x)) = (S : ℂ) := by
        simp only [S, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [PowerSeries.coeff_map, eq_intCast, hf x hx]
      rw [hS] at hmn
      refine ⟨gℤ.coeff (n + 1) - S, ?_⟩
      push_cast
      linear_combination -hmn
  choose f hf using hcoeff
  refine ⟨PowerSeries.mk f, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast, hf n]


open Classical in
private theorem levelOne_mod2_mem_adjoin_J :
    ∀ (r : ℕ) (f : ModularForm 𝒮ℒ (12 * (r : ℤ))) (fℤ : PowerSeries ℤ),
      qExpansion 1 f = fℤ.map (Int.castRingHom ℂ) →
      ∃ A : Polynomial (ZMod 2), A.natDegree ≤ r ∧
        fℤ.map (Int.castRingHom (ZMod 2)) =
          Polynomial.aeval (PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0) A := by
  intro r
  induction r with
  | zero =>
    intro f fℤ hf
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    have hf_eq : qExpansion 1 f = PowerSeries.C c := by
      have hc_fun : (f : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
        ext z; simp [hc]
      rw [show qExpansion 1 (f : ℍ → ℂ) = qExpansion 1 (c • (1 : ℍ → ℂ)) by rw [hc_fun]]
      rw [UpperHalfPlane.qExpansion_smul (by
        have h1 : ((1 : ModularForm 𝒮ℒ 0) : ℍ → ℂ) = 1 := ModularForm.one_coe_eq_one
        rw [← h1]
        exact ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL) c]
      rw [UpperHalfPlane.qExpansion_one, Algebra.smul_def, mul_one]
      rfl
    rw [hf_eq] at hf
    have hcoeff_zero : ∀ m : ℕ, 1 ≤ m → fℤ.coeff m = 0 := by
      intro m hm
      have h := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hf
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C, if_neg (by omega), eq_intCast] at h
      exact_mod_cast h.symm
    refine ⟨Polynomial.C (fℤ.coeff 0 : ZMod 2), by simp, ?_⟩
    ext m
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul,
      PowerSeries.coeff_one, PowerSeries.coeff_map, eq_intCast]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm, smul_zero, hcoeff_zero m (Nat.one_le_iff_ne_zero.mpr hm), Int.cast_zero]
  | succ r ih =>
    intro f fℤ hf
    let c : ℤ := fℤ.coeff 0
    let E4p : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (ModularForm.E₄.pow (3 * (r + 1)))
    let g : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := f - (c : ℂ) • E4p
    let gℤ : PowerSeries ℤ := fℤ - PowerSeries.C c * E₄ℤ ^ (3 * (r + 1))
    have hqE4p : qExpansion 1 E4p = (E₄ℤ ^ (3 * (r + 1))).map (Int.castRingHom ℂ) := by
      dsimp [E4p]
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        E₄_qExpansion_eq, map_pow]
    have hqg : qExpansion 1 g = gℤ.map (Int.castRingHom ℂ) := by
      dsimp [g, gℤ]
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        hf, hqE4p, map_sub, map_mul, PowerSeries.map_C]
      congr 1
      ext m
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, eq_intCast]
    have hgℤ0 : gℤ.coeff 0 = 0 := by
      have hE40 : (E₄ℤ ^ (3 * (r + 1))).coeff 0 = 1 := by
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, E₄ℤ, map_add, map_one, map_mul]
        have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]; simp
        simp [hA0]
      simp only [gℤ, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_C, c]
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hE40, mul_one, sub_self]
    have hcusp : (qExpansion 1 g).coeff 0 = 0 := by
      rw [hqg, PowerSeries.coeff_map, hgℤ0, map_zero]
    let gf : CuspForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := ModularForm.toCuspForm g hcusp
    let h' : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12) := CuspForm.discriminantEquiv gf
    let h : ModularForm 𝒮ℒ (12 * (r : ℤ)) := ModularForm.mcast (by push_cast; ring) h'
    have hmul : gℤ.map (Int.castRingHom ℂ) =
        Δℤ.map (Int.castRingHom ℂ) * qExpansion 1 h := by
      rw [← hqg, ← delta_qExpansion_eq,
        ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hcusp]
      rfl
    obtain ⟨hℤ, hhℤ⟩ := exists_integral_quot_of_delta_mul gℤ (qExpansion 1 h) hmul
    obtain ⟨Q, hQdeg, hQ⟩ := ih h hℤ hhℤ
    have hgℤ_eq : gℤ = Δℤ * hℤ := by
      have hℂ_eq : gℤ.map (Int.castRingHom ℂ) = (Δℤ * hℤ).map (Int.castRingHom ℂ) := by
        rw [map_mul, ← hhℤ, hmul]
      ext m
      have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hℂ_eq
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at hm
      exact_mod_cast hm
    have hfℤ_eq : fℤ = PowerSeries.C c * E₄ℤ ^ (3 * (r + 1)) + Δℤ * hℤ := by
      rw [← hgℤ_eq]; ring
    refine ⟨Polynomial.C (c : ZMod 2) + Polynomial.X * Q, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_X]
      omega
    · rw [hfℤ_eq, map_add, map_mul, map_pow, PowerSeries.map_C, E₄ℤ_mod2, one_pow, mul_one,
        map_mul, Δℤ_mod2_eq_J, hQ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl

/- ## Polynomial Uniqueness and Parity in F₂[J] -/

open Classical in
private noncomputable def JSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

private lemma JSeries_eq_deltaNS :
    JSeries = PowerSeries.mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then (1 : ZMod 2) else 0 := by
  ext n
  simp only [JSeries, PowerSeries.coeff_mk]
  have heq : (Odd n ∧ IsSquare n) ↔ (n % 2 = 1 ∧ n.sqrt ^ 2 = n) := by
    rw [Nat.odd_iff]
    constructor
    · rintro ⟨h1, r, hr⟩
      refine ⟨h1, ?_⟩
      have hsq : n = r * r := hr
      rw [hsq, Nat.sqrt_eq, sq]
    · rintro ⟨h1, hsq⟩
      exact ⟨h1, n.sqrt, by simpa [sq] using hsq.symm⟩
  by_cases h : Odd n ∧ IsSquare n
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (heq.mpr h'))]

private lemma Δℤ_mod2_eq_JSeries :
    Δℤ.map (Int.castRingHom (ZMod 2)) = JSeries :=
  Δℤ_mod2_eq_J

private lemma JSeries_coeff_zero : JSeries.coeff 0 = 0 := by
  classical
  simp [JSeries]

private lemma JSeries_coeff_one : JSeries.coeff 1 = 1 := by
  classical
  simp [JSeries]

private lemma pow_JSeries_coeff_lt (k : ℕ) :
    ∀ m : ℕ, m < k → (JSeries ^ k).coeff m = 0 := by
  induction k with
  | zero =>
    intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha : ab.1 < k
    · rw [ih ab.1 ha, zero_mul]
    · have hb : ab.2 = 0 := by omega
      rw [hb, JSeries_coeff_zero, mul_zero]

private lemma pow_JSeries_coeff_self (k : ℕ) :
    (JSeries ^ k).coeff k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih, JSeries_coeff_one, mul_one]
    · rintro ⟨a, b⟩ hab hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : a < k
      · rw [pow_JSeries_coeff_lt k a ha, zero_mul]
      · have hb0 : b = 0 := by
          by_contra hbne
          have : a = k ∧ b = 1 := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [hb0, JSeries_coeff_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot

private lemma aeval_JSeries_coeff_lt {P : Polynomial (ZMod 2)} {d : ℕ}
    (h : ∀ j < d, P.coeff j = 0) :
    (Polynomial.aeval JSeries P).coeff d = P.coeff d := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  have halg : ∀ c : ZMod 2,
      (algebraMap (ZMod 2) (PowerSeries (ZMod 2)) c) = PowerSeries.C c := fun _ => rfl
  by_cases hd_mem : d ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single d]
    · simp only [Algebra.smul_def, halg, PowerSeries.coeff_C_mul, pow_JSeries_coeff_self d, mul_one]
    · intro i hi hne
      by_cases hid : i < d
      · rw [h i hid, zero_smul, map_zero]
      · have hdi : d < i := by omega
        simp only [Algebra.smul_def, halg, PowerSeries.coeff_C_mul,
          pow_JSeries_coeff_lt i d hdi, mul_zero]
    · intro hnot; exact absurd hd_mem hnot
  · simp only [Finset.mem_range, not_lt] at hd_mem
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_mem]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [h i (by omega), zero_smul, map_zero]

private lemma aeval_JSeries_injective :
    Function.Injective (Polynomial.aeval JSeries : Polynomial (ZMod 2) → PowerSeries (ZMod 2)) := by
  intro P Q hPQ
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let d := (P - Q).natTrailingDegree
  have hzero_lt : ∀ j < d, (P - Q).coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  have hcoeff_d := aeval_JSeries_coeff_lt hzero_lt
  have hPQ0 : Polynomial.aeval JSeries (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  rw [hPQ0, map_zero] at hcoeff_d
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hsub hcoeff_d.symm

private lemma aeval_JSeries_eq_of_coeff_le {P Q : Polynomial (ZMod 2)} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (h : ∀ m ≤ d, (Polynomial.aeval JSeries P).coeff m = (Polynomial.aeval JSeries Q).coeff m) :
    P = Q := by
  suffices hsuff : ∀ m, (P - Q).coeff m = 0 by
    exact sub_eq_zero.mp (Polynomial.ext hsuff)
  intro m
  by_cases hmd : m ≤ d
  · induction m using Nat.strong_induction_on with
    | h m ih =>
      have hzero_lt : ∀ j < m, (P - Q).coeff j = 0 := fun j hj => ih j hj (by omega)
      have hc := aeval_JSeries_coeff_lt hzero_lt
      have hm_eq : (Polynomial.aeval JSeries (P - Q)).coeff m = 0 := by
        rw [map_sub, map_sub, h m hmd, sub_self]
      rw [hm_eq] at hc
      exact hc.symm
  · have hdeg : (P - Q).natDegree ≤ d :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma JSeries_even_coeff_eq_zero {n : ℕ} (hn : Even n) : JSeries.coeff n = 0 := by
  classical
  simp only [JSeries, PowerSeries.coeff_mk]
  rw [if_neg (fun h => (Nat.not_odd_iff_even.mpr hn) h.1)]

private lemma pow_JSeries_coeff_parity :
    ∀ k n : ℕ, (Odd k → Even n → (JSeries ^ k).coeff n = 0) ∧
      (Even k → Odd n → (JSeries ^ k).coeff n = 0) := by
  intro k
  induction k with
  | zero =>
    intro n
    refine ⟨fun hk _ => absurd hk (by decide), fun _ hn => ?_⟩
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by rintro rfl; exact (by decide : ¬ Odd 0) hn)]
  | succ k ih =>
    intro n
    constructor
    · intro hk hn
      have hke : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk)
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : Even ab.1
      · have hb : Even ab.2 := by
          obtain ⟨u, hu⟩ := hn
          obtain ⟨v, hv⟩ := ha
          refine ⟨u - v, ?_⟩
          omega
        rw [JSeries_even_coeff_eq_zero hb, mul_zero]
      · have hao : Odd ab.1 := Nat.not_even_iff_odd.mp ha
        rw [(ih ab.1).2 hke hao, zero_mul]
    · intro hk hn
      have hko : Odd k := by
        rw [Nat.even_add_one] at hk
        exact Nat.not_even_iff_odd.mp hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : Even ab.1
      · rw [(ih ab.1).1 hko ha, zero_mul]
      · have hb : Even ab.2 := by
          have hao : Odd ab.1 := Nat.not_even_iff_odd.mp ha
          obtain ⟨u, hu⟩ := hao
          obtain ⟨v, hv⟩ := hn
          refine ⟨v - u, ?_⟩
          omega
        rw [JSeries_even_coeff_eq_zero hb, mul_zero]

private lemma aeval_JSeries_mul_C_pow (c : ZMod 2) (i n : ℕ) :
    (Polynomial.aeval JSeries (Polynomial.C c * Polynomial.X ^ i)).coeff n =
      c * (JSeries ^ i).coeff n := by
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have halg : (algebraMap (ZMod 2) (PowerSeries (ZMod 2)) c) = PowerSeries.C c := rfl
  rw [halg, PowerSeries.coeff_C_mul]

private lemma poly_odd_of_odd_support (P : Polynomial (ZMod 2))
    (h : ∀ n, Even n → (Polynomial.aeval JSeries P).coeff n = 0) :
    ∀ k, Even k → P.coeff k = 0 := by
  classical
  let P_even : Polynomial (ZMod 2) :=
    ∑ i ∈ P.support.filter Even, Polynomial.C (P.coeff i) * Polynomial.X ^ i
  let P_odd : Polynomial (ZMod 2) :=
    ∑ i ∈ P.support.filter (fun i => ¬ Even i), Polynomial.C (P.coeff i) * Polynomial.X ^ i
  have hP_split : P = P_even + P_odd := by
    have hsum := Finset.sum_filter_add_sum_filter_not P.support Even
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i)
    rw [← Polynomial.as_sum_support_C_mul_X_pow P] at hsum
    exact hsum.symm
  have h_aeval_zero : Polynomial.aeval JSeries P_even = 0 := by
    ext n
    rw [map_zero]
    by_cases hn : Even n
    · have hodd_z : (Polynomial.aeval JSeries P_odd).coeff n = 0 := by
        simp only [P_odd, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_odd : Odd i := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
        rw [aeval_JSeries_mul_C_pow, (pow_JSeries_coeff_parity i n).1 hi_odd hn, mul_zero]
      have hP_z := h n hn
      rw [hP_split, map_add, map_add, hodd_z, add_zero] at hP_z
      exact hP_z
    · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn
      simp only [P_even, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_ev : Even i := (Finset.mem_filter.mp hi).2
      rw [aeval_JSeries_mul_C_pow, (pow_JSeries_coeff_parity i n).2 hi_ev hn_odd, mul_zero]
  have hP_even_zero : P_even = 0 := aeval_JSeries_injective (by simpa using h_aeval_zero)
  intro k hk
  have hk_coeff : P_even.coeff k = 0 := by rw [hP_even_zero, Polynomial.coeff_zero]
  rw [← hk_coeff]
  simp only [P_even, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hmem : k ∈ P.support
  · have hmem_f : k ∈ P.support.filter Even := Finset.mem_filter.mpr ⟨hmem, hk⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd hmem_f hnot
  · have hpk : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hmem
    rw [hpk, Finset.sum_eq_zero]
    intro i _
    split_ifs with hik
    · subst hik; exact hpk
    · rfl

/- ## Mod-2 Hecke Operator `heckeOp` and `Tp` -/

private def heckeOp (p : ℕ) (a : ℕ → ZMod 2) (r : ℕ) : ZMod 2 :=
  a (r * p) + if p ∣ r then a (r / p) else 0

private noncomputable def Tp (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk (heckeOp p fun n => f.coeff n)

private lemma Tp_coeff (p : ℕ) (f : PowerSeries (ZMod 2)) (r : ℕ) :
    (Tp p f).coeff r = f.coeff (r * p) + if p ∣ r then f.coeff (r / p) else 0 := by
  simp [Tp, heckeOp]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma Tp_add (p : ℕ) (f g : PowerSeries (ZMod 2)) :
    Tp p (f + g) = Tp p f + Tp p g := by
  ext r
  simp only [Tp_coeff, map_add]
  split_ifs <;> ring

private lemma Tp_zero (p : ℕ) : Tp p 0 = 0 := by
  ext r
  simp [Tp_coeff]

private lemma Tp_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → PowerSeries (ZMod 2)) :
    Tp p (∑ i ∈ s, f i) = ∑ i ∈ s, Tp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tp_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Tp_add, ih, Finset.sum_insert has]

private lemma heckeOp_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : ℕ → ZMod 2) :
    heckeOp p (heckeOp q a) = heckeOp q (heckeOp p a) := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · funext r
    have hcp : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
    have hcq : q.Coprime p := hcp.symm
    have hdvd_qp : q ∣ r * p ↔ q ∣ r :=
      ⟨fun h => hcq.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h p⟩
    have hdvd_pq : p ∣ r * q ↔ p ∣ r :=
      ⟨fun h => hcp.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h q⟩
    have hdiv_qp : q ∣ r → (r * p) / q = (r / q) * p := by
      rintro ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ hq.pos, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
    have hdiv_pq : p ∣ r → (r * q) / p = (r / p) * q := by
      rintro ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hdiv_dvd_p : q ∣ r → (p ∣ r / q ↔ p ∣ r) := by
      rintro ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ hq.pos]
      exact ⟨fun hk => dvd_mul_of_dvd_right hk q, fun hk => hcp.dvd_of_dvd_mul_left hk⟩
    have hdiv_dvd_q : p ∣ r → (q ∣ r / p ↔ q ∣ r) := by
      rintro ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨fun hk => dvd_mul_of_dvd_right hk p, fun hk => hcq.dvd_of_dvd_mul_left hk⟩
    simp only [heckeOp]
    by_cases hp_r : p ∣ r <;> by_cases hq_r : q ∣ r
    · rw [if_pos hp_r, if_pos hq_r, if_pos (hdvd_qp.mpr hq_r), if_pos (hdvd_pq.mpr hp_r),
        if_pos ((hdiv_dvd_q hp_r).mpr hq_r), if_pos ((hdiv_dvd_p hq_r).mpr hp_r),
        hdiv_qp hq_r, hdiv_pq hp_r, show r * p * q = r * q * p by ring,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
      ring
    · rw [if_pos hp_r, if_neg hq_r, if_neg (mt hdvd_qp.mp hq_r), if_pos (hdvd_pq.mpr hp_r),
        if_neg (mt (hdiv_dvd_q hp_r).mp hq_r), hdiv_pq hp_r,
        show r * p * q = r * q * p by ring]
      ring
    · rw [if_neg hp_r, if_pos hq_r, if_pos (hdvd_qp.mpr hq_r), if_neg (mt hdvd_pq.mp hp_r),
        if_neg (mt (hdiv_dvd_p hq_r).mp hp_r), hdiv_qp hq_r,
        show r * p * q = r * q * p by ring]
      ring
    · rw [if_neg hp_r, if_neg hq_r, if_neg (mt hdvd_qp.mp hq_r), if_neg (mt hdvd_pq.mp hp_r),
        show r * p * q = r * q * p by ring]

private lemma Tp_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (f : PowerSeries (ZMod 2)) :
    Tp p (Tp q f) = Tp q (Tp p f) := by
  ext n
  simpa only [Tp, PowerSeries.coeff_mk] using congr_fun (heckeOp_comm hp hq fun k => f.coeff k) n

private lemma padicValNat_even_sq {n p : ℕ} (hp : p.Prime) (hs : IsSquare n) (hn : n ≠ 0) :
    Even (padicValNat p n) := by
  obtain ⟨r, rfl⟩ := hs
  have hr : r ≠ 0 := by rintro rfl; exact hn rfl
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul hr hr, ← two_mul]
  exact even_two_mul _

private lemma Tp_JSeries_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Tp p JSeries = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  ext r
  rw [Tp_coeff, map_zero]
  by_cases hpr : p ∣ r
  · obtain ⟨q, rfl⟩ := hpr
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q hp.pos]
    have heqv : (Odd (p * q * p) ∧ IsSquare (p * q * p)) ↔ (Odd q ∧ IsSquare q) := by
      have hmul : p * q * p = q * p ^ 2 := by ring
      have hp2_odd : Odd (p ^ 2) := hp_odd.pow
      rw [hmul, Nat.odd_mul, and_iff_left hp2_odd]
      constructor
      · rintro ⟨hqo, hsq⟩
        refine ⟨hqo, ?_⟩
        by_cases hq0 : q = 0
        · subst hq0; simp
        · obtain ⟨u, hu⟩ := hsq
          have hu_eq : u * u = q * p ^ 2 := hu.symm
          have hpu : p ∣ u := (hp.prime.dvd_mul.mp ⟨q * p, by linarith [hu_eq]⟩).elim id id
          obtain ⟨v, rfl⟩ := hpu
          refine ⟨v, ?_⟩
          have hp2ne : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
          have hqq : q * (p * p) = (v * v) * (p * p) := by
            calc q * (p * p) = q * p ^ 2 := by ring
              _ = p * v * (p * v) := hu_eq.symm
              _ = v * v * (p * p) := by ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2ne) hqq
      · rintro ⟨hqo, u, rfl⟩
        exact ⟨hqo, u * p, by ring⟩
    simp only [JSeries, PowerSeries.coeff_mk]
    by_cases hq : Odd q ∧ IsSquare q
    · rw [if_pos (heqv.mpr hq), if_pos hq]; decide
    · rw [if_neg (mt heqv.mp hq), if_neg hq, add_zero]
  · rw [if_neg hpr, add_zero]
    simp only [JSeries, PowerSeries.coeff_mk]
    rw [if_neg]
    rintro ⟨_, hsq⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact hpr (dvd_zero p)
    have hrp0 : r * p ≠ 0 := Nat.mul_ne_zero hr0 hp.ne_zero
    have hev := padicValNat_even_sq hp hsq hrp0
    rw [padicValNat.mul hr0 hp.ne_zero, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hpr, zero_add] at hev
    exact (by decide : ¬ Even 1) hev

private lemma Tp_odd_support {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (f : PowerSeries (ZMod 2)) (hf : ∀ n, Even n → f.coeff n = 0) :
    ∀ n, Even n → (Tp p f).coeff n = 0 := by
  intro n hn
  rw [Tp_coeff]
  have hn1 : Even (n * p) := hn.mul_right p
  rw [hf _ hn1, zero_add]
  split_ifs with hpn
  · obtain ⟨q, rfl⟩ := hpn
    rw [Nat.mul_div_cancel_left q hp.pos]
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hq_even : Even q := by
      rcases (Nat.even_mul).mp hn with hpe | hqe
      · exact absurd hpe (Nat.not_even_iff_odd.mpr hp_odd)
      · exact hqe
    exact hf q hq_even
  · rfl

/- ## Helper Matrices and Vieta Identity (outside PrimeSection) -/

private lemma coe_SL_toGL_apply (A : SL(2, ℤ)) (r c : Fin 2) :
    (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) :=
  rfl

private noncomputable def mkGL2Pos (a b c d : ℝ) (h : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)
    (by
      change Matrix.det (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0
      rw [Matrix.det_fin_two]
      simpa using h.ne')

private lemma mkGL2Pos_det_pos (a b c d : ℝ) (h : 0 < a * d - b * c) :
    0 < (mkGL2Pos a b c d h).det.val := by
  have hd : (mkGL2Pos a b c d h).det.val =
      Matrix.det (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [hd, Matrix.det_fin_two]
  simpa using h

private lemma mkGL2Pos_coe (a b c d : ℝ) (h : 0 < a * d - b * c) :
    ((mkGL2Pos a b c d h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] :=
  rfl

private lemma vieta_prod_sub {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (v : ι → R) (x : R) :
    (∏ i : ι, (x - v i)) = ∑ r ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ r * (∑ s ∈ (Finset.univ : Finset ι).powersetCard r, ∏ i ∈ s, v i) *
        x ^ (Fintype.card ι - r) := by
  classical
  have hgen : ∀ (U : Finset ι),
      (∏ i ∈ U, (x - v i)) = ∑ r ∈ Finset.range (U.card + 1),
        (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      simp
    | @insert a U haU ih =>
      rw [Finset.prod_insert haU, ih, Finset.card_insert_of_notMem haU, sub_mul]
      have hx : x * ∑ r ∈ Finset.range (U.card + 1),
          (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) =
          ∑ r ∈ Finset.range (U.card + 1),
            (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card + 1 - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [show U.card + 1 - r = (U.card - r) + 1 by omega, pow_succ']
        ring
      have hv : v a * ∑ r ∈ Finset.range (U.card + 1),
          (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) =
          -∑ r ∈ Finset.Icc 1 (U.card + 1),
            (-1 : R) ^ r * (∑ s ∈ (U.powersetCard (r - 1)).image (insert a), ∏ i ∈ s, v i) *
              x ^ (U.card + 1 - r) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro r₁ _ r₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          simp only [Finset.mem_range] at hr
          have hsub : r + 1 - 1 = r := by omega
          have hsub2 : U.card + 1 - (r + 1) = U.card - r := by omega
          rw [hsub, hsub2, Finset.sum_image (by
            intro s₁ hs₁ s₂ hs₂ heq
            have ha1 : a ∉ s₁ := fun ha => haU ((Finset.mem_powersetCard.mp hs₁).1 ha)
            have ha2 : a ∉ s₂ := fun ha => haU ((Finset.mem_powersetCard.mp hs₂).1 ha)
            ext y
            have hy := Finset.ext_iff.mp heq y
            simp only [Finset.mem_insert] at hy
            by_cases hya : y = a
            · subst hya; simp [ha1, ha2]
            · simpa [hya] using hy)]
          have hprod_sum : ∑ s ∈ U.powersetCard r, ∏ i ∈ insert a s, v i =
              v a * ∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have ha : a ∉ s := fun ha => haU ((Finset.mem_powersetCard.mp hs).1 ha)
            exact Finset.prod_insert ha
          rw [hprod_sum, pow_succ]
          ring
      rw [hx, hv, sub_neg_eq_add]
      have hsplit_lhs : Finset.range (U.card + 1) = insert 0 (Finset.Icc 1 U.card) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsplit_rhs : Finset.Icc 1 (U.card + 1) = insert (U.card + 1) (Finset.Icc 1 U.card) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_full : Finset.range (U.card + 2) =
          insert 0 (insert (U.card + 1) (Finset.Icc 1 U.card)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit_lhs, Finset.sum_insert (by simp), hsplit_rhs,
        Finset.sum_insert (by simp), hsplit_full, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      have h0 : (insert a U).powersetCard 0 = U.powersetCard 0 := by simp
      have hfull : (insert a U).powersetCard (U.card + 1) =
          (U.powersetCard U.card).image (insert a) := by
        have h1 : (insert a U).powersetCard (insert a U).card = {insert a U} := Finset.powersetCard_self _
        have h2 : U.powersetCard U.card = {U} := Finset.powersetCard_self _
        rw [Finset.card_insert_of_notMem haU] at h1
        rw [h1, h2, Finset.image_singleton]
      rw [h0, hfull]
      have hmid : ∑ r ∈ Finset.Icc 1 U.card,
          (-1 : R) ^ r * (∑ s ∈ (insert a U).powersetCard r, ∏ i ∈ s, v i) *
            x ^ (U.card + 1 - r) =
          ∑ r ∈ Finset.Icc 1 U.card,
            ((-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card + 1 - r) +
              (-1 : R) ^ r * (∑ s ∈ (U.powersetCard (r - 1)).image (insert a), ∏ i ∈ s, v i) *
                x ^ (U.card + 1 - r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_Icc] at hr
        have hpr : (insert a U).powersetCard r =
            U.powersetCard r ∪ (U.powersetCard (r - 1)).image (insert a) := by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          rw [Nat.succ_sub_one]
          exact Finset.powersetCard_succ_insert haU r'
        have hdisj : Disjoint (U.powersetCard r) ((U.powersetCard (r - 1)).image (insert a)) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          rw [Finset.mem_powersetCard] at hs1
          rw [Finset.mem_image] at hs2
          obtain ⟨s', _, rfl⟩ := hs2
          exact haU (hs1.1 (Finset.mem_insert_self a s'))
        rw [hpr, Finset.sum_union hdisj]
        ring
      rw [hmid, Finset.sum_add_distrib, show U.card + 1 - 1 = U.card by omega]
      ring
  exact hgen Finset.univ

private lemma hasSum_comp_mul {α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    (g : ℕ → α) (s : α) (k : ℕ) (hk : k ≠ 0) (hg : ∀ n, ¬ k ∣ n → g n = 0)
    (hm : HasSum (fun m => g (k * m)) s) : HasSum g s :=
  (mul_right_injective₀ hk).hasSum_iff (fun n hn => hg n (fun ⟨m, h⟩ => hn ⟨m, h.symm⟩)) |>.mp hm

private lemma qExpansion_eq_of_hasSum {h : ℝ} {f : ℍ → ℂ} {S : PowerSeries ℂ}
    (hh : 0 < h) (hfanalytic : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ => S.coeff m • Periodic.qParam h τ ^ m) (f τ)) :
    qExpansion h f = S := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (UpperHalfPlane.cuspFunction h f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion h f).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using hfanalytic.hasFPowerSeriesAt
  have heq := h1.eq_formalMultilinearSeries h2
  ext m
  have hm := congr_arg (FormalMultilinearSeries.coeff · m) heq
  simpa using hm.symm

/- ## Part C: Conjugates f_p, S/T Permutation Invariance, Elementary Symmetric Forms E_r -/

section PrimeSection

variable (p : ℕ) (hp : p.Prime)
include hp

private noncomputable def M_p (i : Option (Fin p)) : GL (Fin 2) ℝ :=
  match i with
  | none => mkGL2Pos (p : ℝ) 0 0 1 (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)
  | some b => mkGL2Pos 1 (b.val : ℝ) 0 (p : ℝ) (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)

private lemma M_p_det_pos (i : Option (Fin p)) : 0 < (M_p p hp i).det.val := by
  cases i with
  | none => exact mkGL2Pos_det_pos (p : ℝ) 0 0 1 (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)
  | some b => exact mkGL2Pos_det_pos 1 (b.val : ℝ) 0 (p : ℝ) (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)

private lemma M_p_1_0 (i : Option (Fin p)) : (M_p p hp i : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  cases i <;> rfl

private noncomputable def f_p (i : Option (Fin p)) : ℍ → ℂ :=
  (p : ℂ) • ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (M_p p hp i))

private lemma f_p_holo (i : Option (Fin p)) : MDiff (f_p p hp i) :=
  (CuspForm.discriminant.holo'.slash (12 : ℤ) (M_p p hp i)).const_smul (p : ℂ)

private lemma f_p_isZeroAtImInfty (i : Option (Fin p)) : IsZeroAtImInfty (f_p p hp i) := by
  have hz : IsZeroAtImInfty ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (M_p p hp i)) :=
    UpperHalfPlane.IsZeroAtImInfty.slash (12 : ℤ) (M_p_1_0 p hp i)
      ModularForm.discriminant_isZeroAtImInfty
  rw [IsZeroAtImInfty, ZeroAtFilter] at hz ⊢
  have hfun : (f_p p hp i) =
      fun x => (p : ℂ) * ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] M_p p hp i) x :=
    rfl
  rw [hfun]
  simpa only [mul_zero] using hz.const_mul (p : ℂ)

private lemma f_p_isBoundedAtImInfty (i : Option (Fin p)) :
    IsBoundedAtImInfty (f_p p hp i) :=
  (f_p_isZeroAtImInfty p hp i).boundedAtFilter

private def π_T : Option (Fin p) ≃ Option (Fin p) where
  toFun
    | none => none
    | some b => some (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩)
  invFun
    | none => none
    | some b => some (b - ⟨1 % p, Nat.mod_lt 1 hp.pos⟩)
  left_inv x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    cases x with
    | none => rfl
    | some b => exact congrArg some (add_sub_cancel_right b _)
  right_inv x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    cases x with
    | none => rfl
    | some b => exact congrArg some (sub_add_cancel b _)

private lemma SL_slash_f_p_eq (i j : Option (Fin p)) (γ A : SL(2, ℤ))
    (hmat : M_p p hp i * (γ : GL (Fin 2) ℝ) = (A : GL (Fin 2) ℝ) * M_p p hp j) :
    (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp j := by
  have hA : ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (A : GL (Fin 2) ℝ)) =
      ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ ⟨A, rfl⟩
  rw [f_p, f_p, SL_smul_slash, SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul, hA]

private lemma M_p_mul_T (i : Option (Fin p)) :
    ∃ A : SL(2, ℤ),
      M_p p hp i * (ModularGroup.T : GL (Fin 2) ℝ) =
        (A : GL (Fin 2) ℝ) * M_p p hp (π_T p hp i) := by
  have helper_T (k : ℤ) :
      ∃ A : SL(2, ℤ), (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] :=
    ⟨⟨(!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ), by
      change Matrix.det (!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
      rw [Matrix.det_fin_two]
      simp⟩, rfl⟩
  have hT_mat : ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 1; 0, 1] := by
    ext r c
    rw [coe_SL_toGL_apply]
    fin_cases r <;> fin_cases c <;> simp [ModularGroup.T]
  cases i with
  | none =>
    obtain ⟨A, hA⟩ := helper_T (p : ℤ)
    refine ⟨A, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp none : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_T p hp none) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(1 : ℝ), (p : ℝ); 0, 1] := by
      ext a b
      rw [coe_SL_toGL_apply, hA]
      fin_cases a <;> fin_cases b <;> simp
    rw [hT_mat, hAr]
    have hπ : π_T p hp none = none := rfl
    rw [hπ, M_p, mkGL2Pos_coe]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | some b =>
    let k : ℕ := (b.val + 1) / p
    obtain ⟨A, hA⟩ := helper_T (k : ℤ)
    refine ⟨A, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_T p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(1 : ℝ), (k : ℝ); 0, 1] := by
      ext a b'
      rw [coe_SL_toGL_apply, hA]
      fin_cases a <;> fin_cases b' <;> simp
    have hmod_eq : b.val + 1 = k * p + (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val := by
      have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      have hfin : (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val = (b.val + 1 % p) % p := rfl
      rw [hfin, h1p]
      have hdiv := Nat.div_add_mod (b.val + 1) p
      rw [mul_comm p] at hdiv
      exact hdiv.symm
    have hmod_real : (b.val : ℝ) + 1 = (k : ℝ) * (p : ℝ) +
        ((b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val : ℝ) := by
      exact_mod_cast hmod_eq
    have hπ : π_T p hp (some b) = some (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩) := rfl
    rw [hT_mat, hAr, hπ, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
    (fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]); linarith

private lemma f_p_T_action (i : Option (Fin p)) :
    (f_p p hp i) ∣[(12 : ℤ)] ModularGroup.T = f_p p hp (π_T p hp i) := by
  obtain ⟨A, hA⟩ := M_p_mul_T p hp i
  exact SL_slash_f_p_eq p hp i (π_T p hp i) ModularGroup.T A hA

private noncomputable def π_S_fun : Option (Fin p) → Option (Fin p)
  | none => some ⟨0, hp.pos⟩
  | some b =>
    if b.val = 0 then none
    else
      let _ : Fact p.Prime := ⟨hp⟩
      some ⟨(-(b.val : ZMod p)⁻¹).val, ZMod.val_lt _⟩

private lemma π_S_involutive : Function.Involutive (π_S_fun p hp) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro x
  cases x with
  | none =>
    simp [π_S_fun]
  | some b =>
    by_cases hb : b.val = 0
    · simp only [π_S_fun, hb, ↓reduceIte]
      congr 1
      exact Fin.ext hb.symm
    · simp only [π_S_fun, hb, ↓reduceIte]
      have hb_ne : (b.val : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ b.val := (ZMod.natCast_eq_zero_iff b.val p).mp h
        exact hb (Nat.eq_zero_of_dvd_of_lt hdvd b.isLt)
      have hcinv_ne : (-(b.val : ZMod p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb_ne)
      have hc0 : (-(b.val : ZMod p)⁻¹).val ≠ 0 := by
        intro h0
        apply hcinv_ne
        rw [← ZMod.natCast_zmod_val (-(b.val : ZMod p)⁻¹), h0, Nat.cast_zero]
      simp only [hc0, ↓reduceIte]
      congr 1
      apply Fin.ext
      change (-(((-(b.val : ZMod p)⁻¹).val : ℕ) : ZMod p)⁻¹).val = b.val
      rw [ZMod.natCast_zmod_val, inv_neg, neg_neg, inv_inv, ZMod.val_natCast,
        Nat.mod_eq_of_lt b.isLt]

private noncomputable def π_S : Option (Fin p) ≃ Option (Fin p) :=
  (π_S_involutive p hp).toPerm (π_S_fun p hp)

private lemma M_p_mul_S (i : Option (Fin p)) :
    ∃ A : SL(2, ℤ),
      M_p p hp i * (ModularGroup.S : GL (Fin 2) ℝ) =
        (A : GL (Fin 2) ℝ) * M_p p hp (π_S p hp i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hS_mat : ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -1; 1, 0] := by
    ext a b
    rw [coe_SL_toGL_apply]
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.S]
  cases i with
  | none =>
    refine ⟨ModularGroup.S, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp none : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_S p hp none) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hπ : π_S p hp none = some ⟨0, hp.pos⟩ := rfl
    rw [hπ, hS_mat, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | some b =>
    by_cases hb : b.val = 0
    · refine ⟨ModularGroup.S, Units.ext (Matrix.ext fun r c => ?_)⟩
      change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
        (((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (M_p p hp (π_S p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r c
      have hπ : π_S p hp (some b) = none := by
        simp [π_S, Function.Involutive.toPerm, π_S_fun, hb]
      rw [hπ, hS_mat, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe, hb]
      fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · let c_fin : Fin p := ⟨(-(b.val : ZMod p)⁻¹).val, ZMod.val_lt _⟩
      have hπ : π_S p hp (some b) = some c_fin := by
        simp [π_S, Function.Involutive.toPerm, π_S_fun, hb, c_fin]
      have hb_ne : (b.val : ZMod p) ≠ 0 := by
        intro h
        exact hb (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff b.val p).mp h) b.isLt)
      have hz : ((b.val * c_fin.val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        change (b.val : ZMod p) * (-(b.val : ZMod p)⁻¹).val + 1 = 0
        rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hb_ne]
        ring
      have hdvd : p ∣ b.val * c_fin.val + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz
      let k : ℕ := (b.val * c_fin.val + 1) / p
      have hk : b.val * c_fin.val + 1 = k * p := by
        exact (Nat.div_mul_cancel hdvd).symm
      have hk_int : (k : ℤ) * (p : ℤ) - (b.val : ℤ) * (c_fin.val : ℤ) = 1 := by
        have hk' : (b.val : ℤ) * (c_fin.val : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
        linarith
      let A : SL(2, ℤ) := ⟨(!![(b.val : ℤ), -(k : ℤ); (p : ℤ), -(c_fin.val : ℤ)] :
        Matrix (Fin 2) (Fin 2) ℤ), by
        change Matrix.det (!![(b.val : ℤ), -(k : ℤ); (p : ℤ), -(c_fin.val : ℤ)] :
          Matrix (Fin 2) (Fin 2) ℤ) = 1
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith⟩
      refine ⟨A, Units.ext (Matrix.ext fun r' c' => ?_)⟩
      change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r' c' =
        (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (M_p p hp (π_S p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r' c'
      have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![(b.val : ℝ), -(k : ℝ); (p : ℝ), -(c_fin.val : ℝ)] := by
        ext x y
        rw [coe_SL_toGL_apply]
        fin_cases x <;> fin_cases y <;> simp [A]
      have hk_real : (b.val : ℝ) * (c_fin.val : ℝ) - (k : ℝ) * (p : ℝ) = -1 := by
        exact_mod_cast (show (b.val : ℤ) * (c_fin.val : ℤ) - (k : ℤ) * (p : ℤ) = -1 by linarith)
      rw [hπ, hS_mat, hAr, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
      fin_cases r' <;> fin_cases c' <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma f_p_S_action (i : Option (Fin p)) :
    (f_p p hp i) ∣[(12 : ℤ)] ModularGroup.S = f_p p hp (π_S p hp i) := by
  obtain ⟨A, hA⟩ := M_p_mul_S p hp i
  exact SL_slash_f_p_eq p hp i (π_S p hp i) ModularGroup.S A hA

private noncomputable def eFun (r : ℕ) (τ : ℍ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, f_p p hp i τ

private lemma prod_slash_SL (s : Finset (Option (Fin p))) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ i, (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp (π i)) :
    (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) ∣[(12 * (s.card : ℤ))] γ =
      fun τ : ℍ => ∏ i ∈ s, f_p p hp (π i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Finset.prod_empty]
    exact ModularForm.is_invariant_one γ
  | @insert a s has ih =>
    have hcard : (12 : ℤ) * ((insert a s).card : ℤ) = (12 : ℤ) + (12 * (s.card : ℤ)) := by
      rw [Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcard]
    have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
        (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
      ext τ; simp [Finset.prod_insert has]
    rw [hfun, SL_slash, ModularForm.mul_slash]
    have hdet : |((γ : GL (Fin 2) ℝ).det : ℝ)| = 1 := by
      change |((Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val)| = 1
      simp
    rw [hdet, one_smul, ← SL_slash, ← SL_slash, hact a, ih]
    ext τ
    simp [Finset.prod_insert has]

private lemma eFun_slash_SL (r : ℕ) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ i, (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp (π i)) :
    (eFun p hp r) ∣[(12 * (r : ℤ))] γ = eFun p hp r := by
  ext τ
  have hsum_eq : eFun p hp r =
      ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
        (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
    ext x; simp [eFun]
  rw [hsum_eq, SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  trans ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
      ∏ i ∈ s, f_p p hp (π i) τ
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hsc : s.card = r := (Finset.mem_powersetCard.mp hs).2
    have hps := congr_fun (prod_slash_SL p hp s γ π hact) τ
    simpa [hsc] using hps
  · refine Finset.sum_bij (fun s _ => s.map π.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective π.toEmbedding h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map π.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, ?_⟩
      ext x; simp
    · intro s _; simp

private lemma eFun_holo (r : ℕ) : MDiff (eFun p hp r) := by
  classical
  have hprod : ∀ s : Finset (Option (Fin p)), MDiff (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact fun _ => mdifferentiableAt_const
    | @insert a s has ih =>
      have hfun : (fun x : ℍ => ∏ i ∈ insert a s, f_p p hp i x) =
          (f_p p hp a) * (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
        ext x; simp [Finset.prod_insert has]
      rw [hfun]
      exact fun τ => (f_p_holo p hp a τ).mul (ih τ)
  have hsum : ∀ S : Finset (Finset (Option (Fin p))),
      MDiff (fun x : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun _ => mdifferentiableAt_const
    | @insert a S haS ih =>
      have hfun : (fun x : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i x) =
          (fun x : ℍ => ∏ i ∈ a, f_p p hp i x) + (fun x : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i x) := by
        ext x; simp [Finset.sum_insert haS]
      rw [hfun]
      exact fun τ => (hprod a τ).add (ih τ)
  exact hsum _

private lemma eFun_isBoundedAtImInfty (r : ℕ) : IsBoundedAtImInfty (eFun p hp r) := by
  have hprod : ∀ s : Finset (Option (Fin p)),
      IsBoundedAtImInfty (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact const_boundedAtFilter atImInfty 1
    | @insert a s has ih =>
      have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
          (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.prod_insert has]
      rw [hfun]
      exact (f_p_isBoundedAtImInfty p hp a).mul ih
  have hsum : ∀ (S : Finset (Finset (Option (Fin p)))),
      IsBoundedAtImInfty (fun τ : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact const_boundedAtFilter atImInfty 0
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i τ) =
          (fun τ : ℍ => ∏ i ∈ a, f_p p hp i τ) +
            (fun τ : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      exact (hprod a).add ih
  exact hsum _

private noncomputable def E_r (r : ℕ) : ModularForm 𝒮ℒ (12 * (r : ℤ)) where
  toFun := eFun p hp r
  slash_action_eq' _ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact slash_action_generators_SL2Z
      (eFun_slash_SL p hp r ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (eFun_slash_SL p hp r ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ
  holo' := eFun_holo p hp r
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z
      (eFun_slash_SL p hp r ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (eFun_slash_SL p hp r ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ]
    exact eFun_isBoundedAtImInfty p hp r

private lemma E_r_zero : (E_r p hp 0 : ℍ → ℂ) = 1 := by
  ext τ
  change eFun p hp 0 τ = 1
  simp [eFun]

/- ## Part D: Period-p q-expansions & Integrality of qExpansion 1 (E_r) -/

private lemma M_p_none_smul (τ : ℍ) : ((M_p p hp none • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [coe_smul_of_det_pos (M_p_det_pos p hp none)]
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
  simp

private lemma M_p_some_smul (b : Fin p) (τ : ℍ) :
    ((M_p p hp (some b) • τ : ℍ) : ℂ) = ((τ : ℂ) + (b.val : ℂ)) / (p : ℂ) := by
  rw [coe_smul_of_det_pos (M_p_det_pos p hp (some b))]
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
  simp

private lemma f_p_none_apply (τ : ℍ) :
    f_p p hp none τ = (p : ℂ) ^ 12 * ModularForm.discriminant (M_p p hp none • τ) := by
  rw [f_p, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : |(M_p p hp none).det.val| = (p : ℝ) := by
    rw [abs_of_pos (M_p_det_pos p hp none)]
    change Matrix.det (!![(p : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = p
    rw [Matrix.det_fin_two]
    simp
  have hpos : 0 < ((M_p p hp none : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    M_p_det_pos p hp none
  have hσ : ∀ x : ℂ, UpperHalfPlane.σ (M_p p hp none) x = x := fun x => by
    simp [UpperHalfPlane.σ, hpos]
  have hdenom : UpperHalfPlane.denom (M_p p hp none) τ = 1 := by
    rw [UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
    simp
  rw [hσ, hdet, hdenom, one_zpow, mul_one]
  have hp11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ 11 := by
    rw [show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.ofReal_natCast]
  rw [hp11]
  ring

private lemma f_p_some_apply (b : Fin p) (τ : ℍ) :
    f_p p hp (some b) τ = ModularForm.discriminant (M_p p hp (some b) • τ) := by
  rw [f_p, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : |(M_p p hp (some b)).det.val| = (p : ℝ) := by
    rw [abs_of_pos (M_p_det_pos p hp (some b))]
    change Matrix.det (!![1, (b.val : ℝ); 0, (p : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) = p
    rw [Matrix.det_fin_two]
    simp
  have hpos : 0 < ((M_p p hp (some b) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    M_p_det_pos p hp (some b)
  have hσ : ∀ x : ℂ, UpperHalfPlane.σ (M_p p hp (some b)) x = x := fun x => by
    simp [UpperHalfPlane.σ, hpos]
  have hdenom : UpperHalfPlane.denom (M_p p hp (some b)) τ = (p : ℂ) := by
    rw [UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
    simp
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hσ, hdet, hdenom]
  have hp11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ 11 := by
    rw [show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.ofReal_natCast]
  have hp12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ 12)⁻¹ := by
    rw [show -(12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [hp11, hp12]
  field_simp [hpne]

private noncomputable def ζ_p : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma ζ_p_pow_p : ζ_p p ^ p = 1 := by
  rw [ζ_p, ← Complex.exp_nat_mul]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mul_div_cancel₀ _ hpne, Complex.exp_two_pi_mul_I]

private lemma ζ_p_pow_eq_one_iff (d : ℕ) : ζ_p p ^ d = 1 ↔ p ∣ d := by
  rw [ζ_p, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul : (d : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℤ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by
      have h' := congr_arg (· * (p : ℂ)) hn
      rw [mul_assoc, div_mul_cancel₀ _ hpne] at h'
      rw [h']
      ring
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcn : (d : ℂ) = (n : ℤ) * (p : ℂ) := mul_right_cancel₀ hpi hmul
    have hzn : (d : ℤ) = n * (p : ℤ) := by exact_mod_cast hcn
    have hzdvd : (p : ℤ) ∣ (d : ℤ) := ⟨n, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hzdvd
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpne]

private lemma f_p_periodic (i : Option (Fin p)) :
    Function.Periodic (f_p p hp i ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
  intro z
  change f_p p hp i (UpperHalfPlane.ofComplex (z + ((p : ℝ) : ℂ))) =
    f_p p hp i (UpperHalfPlane.ofComplex z)
  by_cases hz : 0 < z.im
  · have hzp : 0 < (z + (p : ℝ)).im := by simp [hz]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hzp]
    have hdel : ∀ k : ℕ, ∀ w w' : ℍ, (w' : ℂ) = (w : ℂ) + (k : ℂ) →
        ModularForm.discriminant w' = ModularForm.discriminant w := by
      intro k w w' hww'
      have hq : Periodic.qParam (1 : ℝ) w' = Periodic.qParam (1 : ℝ) w := by
        simp only [Periodic.qParam, Complex.ofReal_one, div_one, hww', mul_add, Complex.exp_add]
        have he : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
          rw [show (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
          exact Complex.exp_nat_mul_two_pi_mul_I k
        rw [he, mul_one]
      have hs1 := delta_hasSum w
      have hs2 := delta_hasSum w'
      simp_rw [hq] at hs2
      exact hs2.unique hs1
    cases i with
    | none =>
      rw [f_p_none_apply, f_p_none_apply]
      refine congrArg ((p : ℂ) ^ 12 * ·) (hdel (p ^ 2) _ _ ?_)
      rw [M_p_none_smul, M_p_none_smul]
      change (p : ℂ) * (z + ((p : ℝ) : ℂ)) = (p : ℂ) * z + ((p ^ 2 : ℕ) : ℂ)
      push_cast
      ring
    | some b =>
      rw [f_p_some_apply, f_p_some_apply]
      refine hdel 1 _ _ ?_
      rw [M_p_some_smul, M_p_some_smul]
      change (z + ((p : ℝ) : ℂ) + (b.val : ℂ)) / (p : ℂ) =
        (z + (b.val : ℂ)) / (p : ℂ) + ((1 : ℕ) : ℂ)
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp [hpne]
      ring
  · have hzp : ¬ 0 < (z + (p : ℝ)).im := by simp [hz]
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hzp)]

private lemma f_p_analytic (i : Option (Fin p)) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (f_p p hp i)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos)
    (f_p_periodic p hp i) (f_p_holo p hp i) (f_p_isBoundedAtImInfty p hp i)

private lemma qParam_one_eq_qParam_p_pow (τ : ℍ) :
    Periodic.qParam (1 : ℝ) τ = Periodic.qParam (p : ℝ) τ ^ p := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul]
  congr 1
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hpne]

private lemma f_p_none_qExpansion :
    qExpansion (p : ℝ) (f_p p hp none) =
      ((p : ℂ) ^ 12) • ((Δℤ.map (Int.castRingHom ℂ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)) := by
  let S : PowerSeries ℂ :=
    ((p : ℂ) ^ 12) • ((Δℤ.map (Int.castRingHom ℂ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n) (f_p p hp none τ) := by
    intro τ
    have hd := (delta_hasSum (M_p p hp none • τ)).mul_left ((p : ℂ) ^ 12)
    rw [← f_p_none_apply p hp τ] at hd
    have hq : Periodic.qParam (1 : ℝ) ((M_p p hp none • τ : ℍ) : ℂ) =
        Periodic.qParam (p : ℝ) τ ^ (p ^ 2) := by
      rw [M_p_none_smul]
      simp only [Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
        ← Complex.exp_nat_mul]
      congr 1
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp [hpne]
    refine hasSum_comp_mul _ (f_p p hp none τ) (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ?_ ?_
    · intro n hndvd
      simp [S, PowerSeries.coeff_expand_of_not_dvd (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hndvd]
    · refine hd.congr_fun fun m => ?_
      simp only [S, PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
        eq_intCast, smul_eq_mul, hq, ← pow_mul]
      ring
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) (f_p_analytic p hp none) hsum

private lemma f_p_some_qExpansion (b : Fin p) :
    qExpansion (p : ℝ) (f_p p hp (some b)) =
      PowerSeries.mk fun n => (Δℤ.coeff n : ℂ) * ζ_p p ^ (b.val * n) := by
  let S : PowerSeries ℂ := PowerSeries.mk fun n => (Δℤ.coeff n : ℂ) * ζ_p p ^ (b.val * n)
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n)
      (f_p p hp (some b) τ) := by
    intro τ
    have hd := delta_hasSum (M_p p hp (some b) • τ)
    rw [← f_p_some_apply p hp b τ] at hd
    have hq : Periodic.qParam (1 : ℝ) ((M_p p hp (some b) • τ : ℍ) : ℂ) =
        Periodic.qParam (p : ℝ) τ * ζ_p p ^ b.val := by
      rw [M_p_some_smul]
      simp only [Periodic.qParam, ζ_p, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpne]
    refine hd.congr_fun fun n => ?_
    simp only [S, PowerSeries.coeff_mk, smul_eq_mul, hq, mul_pow, ← pow_mul]
    ring
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) (f_p_analytic p hp (some b)) hsum

private lemma E_r_qExpansion_p_eq_expand (r : ℕ) :
    qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) = (qExpansion 1 (E_r p hp r : ℍ → ℂ)).expand p hp.ne_zero := by
  have hc : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  have hper1 : Function.Periodic ((E_r p hp r : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (E_r p hp r) one_mem_strictPeriods_SL
  have hperp : Function.Periodic ((E_r p hp r : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
    simpa [nsmul_eq_mul, mul_one] using hper1.nsmul p
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (E_r p hp r : ℍ → ℂ)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hperp
      (E_r p hp r).holo' (ModularFormClass.bdd_at_infty (E_r p hp r))
  let S : PowerSeries ℂ := (qExpansion 1 (E_r p hp r : ℍ → ℂ)).expand p hp.ne_zero
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n) (E_r p hp r τ) := by
    intro τ
    have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hper1 (E_r p hp r).holo'
      (ModularFormClass.bdd_at_infty (E_r p hp r)) τ
    refine hasSum_comp_mul _ (E_r p hp r τ) p hp.ne_zero ?_ ?_
    · intro n hndvd
      rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hndvd, zero_smul]
    · refine h1.congr_fun fun m => ?_
      rw [PowerSeries.coeff_expand_mul, qParam_one_eq_qParam_p_pow p hp τ, ← pow_mul]
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) han hsum

private lemma E_r_qExpansion_p_eq_sum_prod (r : ℕ) :
    qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) =
      ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
  have han_prod : ∀ s : Finset (Option (Fin p)),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => ∏ i ∈ s, f_p p hp i τ)) 0 ∧
      qExpansion (p : ℝ) (fun τ => ∏ i ∈ s, f_p p hp i τ) =
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      constructor
      · have hp1 : Function.Periodic ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
          intro z; rfl
        have hb1 : IsBoundedAtImInfty (1 : ℍ → ℂ) := const_boundedAtFilter atImInfty 1
        have hm1 : MDiff (1 : ℍ → ℂ) := fun _ => mdifferentiableAt_const
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp1 hm1 hb1
      · exact UpperHalfPlane.qExpansion_one (p : ℝ)
    | @insert a s has ih =>
      have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
          (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.prod_insert has]
      rw [hfun]
      have hmul_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ))) 0 := by
        rw [UpperHalfPlane.cuspFunction_mul (f_p_analytic p hp a).continuousAt ih.1.continuousAt]
        exact (f_p_analytic p hp a).mul ih.1
      refine ⟨hmul_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_mul (f_p_analytic p hp a) ih.1, ih.2, Finset.prod_insert has]
  have han_sum : ∀ S : Finset (Finset (Option (Fin p))),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ)) 0 ∧
      qExpansion (p : ℝ) (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) =
        ∑ s ∈ S, ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      constructor
      · have hp0 : Function.Periodic ((0 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
          intro z; rfl
        have hb0 : IsBoundedAtImInfty (0 : ℍ → ℂ) := const_boundedAtFilter atImInfty 0
        have hm0 : MDiff (0 : ℍ → ℂ) := fun _ => mdifferentiableAt_const
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp0 hm0 hb0
      · exact UpperHalfPlane.qExpansion_zero (p : ℝ)
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i τ) =
          (fun τ => ∏ i ∈ a, f_p p hp i τ) + (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      have hadd_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((fun τ => ∏ i ∈ a, f_p p hp i τ) + (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ))) 0 := by
        rw [UpperHalfPlane.cuspFunction_add (han_prod a).1.continuousAt ih.1.continuousAt]
        exact (han_prod a).1.add ih.1
      refine ⟨hadd_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_add (han_prod a).1 ih.1, (han_prod a).2, ih.2,
        Finset.sum_insert haS]
  have he_eq : (E_r p hp r : ℍ → ℂ) =
      fun τ => ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, f_p p hp i τ := by
    ext τ; rfl
  rw [he_eq]
  exact (han_sum _).2

private noncomputable def G_p (i : Option (Fin p)) : PowerSeries (Polynomial ℤ) :=
  match i with
  | none => PowerSeries.C (Polynomial.C ((p : ℤ) ^ 12)) *
      ((Δℤ.map (Polynomial.C : ℤ →+* Polynomial ℤ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
  | some b => PowerSeries.mk fun n =>
      Polynomial.C (Δℤ.coeff n) * (Polynomial.X : Polynomial ℤ) ^ (b.val * n)

private noncomputable def Φ_r (r : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, G_p p hp i

private lemma G_p_eval (u : ℕ) (i : Option (Fin p)) :
    (G_p p hp i).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
      qExpansion (p : ℝ) (f_p p hp (match i with
        | none => none
        | some b => some ⟨(u * b.val) % p, Nat.mod_lt _ hp.pos⟩)) := by
  cases i with
  | none =>
    rw [f_p_none_qExpansion p hp]
    dsimp [G_p]
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_expand]
    ext m
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, RingHom.coe_coe,
      eq_intCast, Int.cast_pow, Int.cast_natCast, PowerSeries.coeff_expand, PowerSeries.coeff_map]
    split_ifs <;> simp
  | some b =>
    rw [f_p_some_qExpansion p hp]
    ext m
    simp only [G_p, PowerSeries.coeff_map, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    congr 1
    rw [← pow_mul]
    have hdiv := Nat.div_add_mod (u * b.val) p
    set q := (u * b.val) / p
    set r := (u * b.val) % p
    have hmul : u * b.val * m = p * (q * m) + r * m := by
      calc u * b.val * m = (p * q + r) * m := by rw [hdiv]
        _ = p * (q * m) + r * m := by ring
    rw [← mul_assoc, hmul, pow_add, pow_mul, ζ_p_pow_p p hp, one_pow, one_mul]

private lemma Φ_r_eval (r u : ℕ) (hu1 : 1 ≤ u) (hup : u < p) :
    (Φ_r p hp r).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
      qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) := by
  rw [Φ_r, E_r_qExpansion_p_eq_sum_prod p hp r, map_sum]
  let mulFin : Fin p ≃ Fin p :=
    let _ : Fact p.Prime := ⟨hp⟩
    have hu_nz : (u : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h
      exact absurd (Nat.le_of_dvd hu1 hdvd) (not_le_of_gt hup)
    { toFun := fun b => ⟨(u * b.val) % p, Nat.mod_lt _ hp.pos⟩
      invFun := fun b => ⟨((u : ZMod p)⁻¹.val * b.val) % p, Nat.mod_lt _ hp.pos⟩
      left_inv := fun b => by
        ext
        change ((u : ZMod p)⁻¹.val * ((u * b.val) % p)) % p = b.val
        have h : (((u : ZMod p)⁻¹.val * ((u * b.val) % p) : ℕ) : ZMod p) = (b.val : ZMod p) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
            inv_mul_cancel₀ hu_nz, one_mul]
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at hv
        exact hv
      right_inv := fun b => by
        ext
        change (u * (((u : ZMod p)⁻¹.val * b.val) % p)) % p = b.val
        have h : ((u * (((u : ZMod p)⁻¹.val * b.val) % p) : ℕ) : ZMod p) = (b.val : ZMod p) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
            mul_inv_cancel₀ hu_nz, one_mul]
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at hv
        exact hv }
  let perm : Option (Fin p) ≃ Option (Fin p) := Equiv.optionCongr mulFin
  have hprod_eval : ∀ s : Finset (Option (Fin p)),
      (∏ i ∈ s, G_p p hp i).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp (perm i)) := by
    intro s
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hG := G_p_eval p hp u i
    cases i with
    | none => simpa [perm] using hG
    | some b => simpa [perm, mulFin] using hG
  refine Finset.sum_bij (fun s _ => s.map perm.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective perm.toEmbedding h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map perm.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, ?_⟩
    ext x; simp
  · intro s _
    rw [hprod_eval s, Finset.prod_map]
    rfl

private lemma cyclotomic_sum_powers (d : ℕ) :
    (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) =
      if p ∣ d then ((p : ℂ) - 1) else -1 := by
  have hsplit : ∑ u ∈ Finset.range p, (ζ_p p ^ d) ^ u =
      1 + ∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d) := by
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← pow_mul, mul_comm d u]
  by_cases hd : p ∣ d
  · rw [if_pos hd]
    have hzd : ζ_p p ^ d = 1 := (ζ_p_pow_eq_one_iff p hp d).mpr hd
    have hsum_all : (∑ u ∈ Finset.range p, (ζ_p p ^ d) ^ u) = (p : ℂ) := by
      simp [hzd]
    rw [hsum_all] at hsplit
    linear_combination -hsplit
  · rw [if_neg hd]
    have hzd : ζ_p p ^ d ≠ 1 := by
      intro h; exact hd ((ζ_p_pow_eq_one_iff p hp d).mp h)
    have hgeom := geom_sum_eq hzd p
    have hzp : (ζ_p p ^ d) ^ p = 1 := by
      rw [← pow_mul, mul_comm d p, pow_mul, ζ_p_pow_p p hp, one_pow]
    rw [hzp, sub_self, zero_div] at hgeom
    linear_combination hgeom - hsplit

private lemma E_r_qExpansion_coeff_int (r m : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (E_r p hp r : ℍ → ℂ)).coeff m = (z : ℂ) := by
  let Q : Polynomial ℤ := (Φ_r p hp r).coeff (p * m)
  let α : ℂ := (qExpansion 1 (E_r p hp r : ℍ → ℂ)).coeff m
  have hval : ∀ u ∈ Finset.Ico 1 p, Polynomial.aeval (ζ_p p ^ u) Q = α := by
    intro u hu
    simp only [Finset.mem_Ico] at hu
    have hΦ := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * m)) (Φ_r_eval p hp r u hu.1 hu.2)
    rw [PowerSeries.coeff_map, E_r_qExpansion_p_eq_expand p hp r, PowerSeries.coeff_expand_mul] at hΦ
    exact hΦ
  have htrace : (((p - 1 : ℕ) : ℂ)) * α =
      ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) := by
    calc (((p - 1 : ℕ) : ℂ)) * α
        = ∑ _u ∈ Finset.Ico 1 p, α := by simp [Nat.card_Ico]
      _ = ∑ u ∈ Finset.Ico 1 p, Polynomial.aeval (ζ_p p ^ u) Q := by
          refine Finset.sum_congr rfl fun u hu => (hval u hu).symm
      _ = ∑ u ∈ Finset.Ico 1 p, ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (ζ_p p ^ u) ^ d := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
          simp [Polynomial.sum_def, eq_intCast]
      _ = ∑ d ∈ Q.support, ∑ u ∈ Finset.Ico 1 p, (Q.coeff d : ℂ) * ζ_p p ^ (u * d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← pow_mul]
      _ = ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) := by
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  let N : ℤ := ∑ d ∈ Q.support, Q.coeff d * (if p ∣ d then (p : ℤ) - 1 else -1)
  have htrace_int : (((p - 1 : ℕ) : ℂ)) * α = (N : ℂ) := by
    rw [htrace]
    simp only [N, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cyclotomic_sum_powers p hp d]
    split_ifs <;> simp
  have hp1_pos : (0 : ℚ) < (p - 1 : ℕ) := by
    have := hp.two_le
    exact_mod_cast (by omega : 0 < p - 1)
  let q : ℚ := (N : ℚ) / ((p - 1 : ℕ) : ℚ)
  have hq : (q : ℂ) = α := by
    have hp1c : (((p - 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hp1_pos.ne'
    have hmul : (((p - 1 : ℕ) : ℂ)) * (q : ℂ) = (((p - 1 : ℕ) : ℂ)) * α := by
      rw [htrace_int]
      have hq' : (((p - 1 : ℕ) : ℚ) * q = N) := mul_div_cancel₀ _ hp1_pos.ne'
      exact_mod_cast hq'
    exact mul_left_cancel₀ hp1c hmul
  have hint_ζ : IsIntegral ℤ (ζ_p p) := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
    simp [ζ_p_pow_p p hp]
  have hint_α : IsIntegral ℤ α := by
    have hu1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩
    have hα_eq : Polynomial.aeval (ζ_p p) Q = α := by
      simpa using hval 1 hu1
    rw [← hα_eq, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_induction _ (fun x : ℂ => IsIntegral ℤ x)
      (fun _ _ ha hb => ha.add hb) isIntegral_zero fun i _ => ?_
    rw [zsmul_eq_mul]
    exact (isIntegral_algebraMap : IsIntegral ℤ ((Q.coeff i : ℤ) : ℂ)).mul (hint_ζ.pow i)
  have hint_qC : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    simpa [hq] using hint_α
  have hint_q : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint_qC
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  refine ⟨z, ?_⟩
  change α = (z : ℂ)
  rw [← hq, ← hz]
  rfl

private noncomputable def E_rℤ (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => Classical.choose (E_r_qExpansion_coeff_int p hp r m)

private lemma E_r_qExpansion_eq (r : ℕ) :
    qExpansion 1 (E_r p hp r : ℍ → ℂ) = (E_rℤ p hp r).map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, eq_intCast, E_rℤ, PowerSeries.coeff_mk]
  exact Classical.choose_spec (E_r_qExpansion_coeff_int p hp r m)

private lemma E_rℤ_zero : E_rℤ p hp 0 = 1 := by
  have hℂ : (E_rℤ p hp 0).map (Int.castRingHom ℂ) = (1 : PowerSeries ℤ).map (Int.castRingHom ℂ) := by
    rw [← E_r_qExpansion_eq p hp 0, E_r_zero p hp, UpperHalfPlane.qExpansion_one, map_one]
  ext m
  have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hℂ
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at hm
  exact_mod_cast hm


/- ## Power-Sum Modular Forms Psum p k and Action of Tp on F₂[J] -/

private lemma pow_slash_SL (i : Option (Fin p)) (k : ℕ) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ j, (f_p p hp j) ∣[(12 : ℤ)] γ = f_p p hp (π j)) :
    (fun τ : ℍ => (f_p p hp i τ) ^ k) ∣[(12 * (k : ℤ))] γ =
      fun τ : ℍ => (f_p p hp (π i) τ) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, pow_zero]
    exact ModularForm.is_invariant_one γ
  | succ k ih =>
    have hcard : (12 : ℤ) * ((k + 1 : ℕ) : ℤ) = (12 : ℤ) + (12 * (k : ℤ)) := by
      push_cast; ring
    rw [hcard]
    have hfun : (fun τ : ℍ => (f_p p hp i τ) ^ (k + 1)) =
        (f_p p hp i) * (fun τ : ℍ => (f_p p hp i τ) ^ k) := by
      ext τ; simp [pow_succ']
    rw [hfun, SL_slash, ModularForm.mul_slash]
    have hdet : |((γ : GL (Fin 2) ℝ).det : ℝ)| = 1 := by
      change |((Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val)| = 1
      simp
    rw [hdet, one_smul, ← SL_slash, ← SL_slash, hact i, ih]
    ext τ; simp [pow_succ']

private noncomputable def psumFun (k : ℕ) (τ : ℍ) : ℂ :=
  ∑ i : Option (Fin p), (f_p p hp i τ) ^ k

private lemma psumFun_slash_SL (k : ℕ) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ i, (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp (π i)) :
    (psumFun p hp k) ∣[(12 * (k : ℤ))] γ = psumFun p hp k := by
  ext τ
  have hsum_eq : psumFun p hp k =
      ∑ i : Option (Fin p), (fun x : ℍ => (f_p p hp i x) ^ k) := by
    ext x; simp [psumFun]
  rw [hsum_eq, SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  trans ∑ i : Option (Fin p), (f_p p hp (π i) τ) ^ k
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congr_fun (pow_slash_SL p hp i k γ π hact) τ
  · refine Finset.sum_bij (fun i _ => π i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => π.injective h)
      (fun j _ => ⟨π.symm j, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)

private lemma psumFun_holo (k : ℕ) : MDiff (psumFun p hp k) := by
  classical
  have hpow : ∀ i : Option (Fin p), MDiff (fun x : ℍ => (f_p p hp i x) ^ k) := by
    intro i
    induction k with
    | zero => simp only [pow_zero]; exact fun _ => mdifferentiableAt_const
    | succ k ih =>
      have hfun : (fun x : ℍ => (f_p p hp i x) ^ (k + 1)) =
          (f_p p hp i) * (fun x : ℍ => (f_p p hp i x) ^ k) := by
        ext x; simp [pow_succ']
      rw [hfun]
      exact fun τ => (f_p_holo p hp i τ).mul (ih τ)
  have hsum : ∀ S : Finset (Option (Fin p)),
      MDiff (fun x : ℍ => ∑ i ∈ S, (f_p p hp i x) ^ k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact fun _ => mdifferentiableAt_const
    | @insert a S haS ih =>
      have hfun : (fun x : ℍ => ∑ i ∈ insert a S, (f_p p hp i x) ^ k) =
          (fun x : ℍ => (f_p p hp a x) ^ k) + (fun x : ℍ => ∑ i ∈ S, (f_p p hp i x) ^ k) := by
        ext x; simp [Finset.sum_insert haS]
      rw [hfun]
      exact fun τ => (hpow a τ).add (ih τ)
  exact hsum Finset.univ

private lemma psumFun_isBoundedAtImInfty (k : ℕ) : IsBoundedAtImInfty (psumFun p hp k) := by
  have hpow : ∀ i : Option (Fin p), IsBoundedAtImInfty (fun τ : ℍ => (f_p p hp i τ) ^ k) := by
    intro i
    induction k with
    | zero => simp only [pow_zero]; exact const_boundedAtFilter atImInfty 1
    | succ k ih =>
      have hfun : (fun τ : ℍ => (f_p p hp i τ) ^ (k + 1)) =
          (f_p p hp i) * (fun τ : ℍ => (f_p p hp i τ) ^ k) := by
        ext τ; simp [pow_succ']
      rw [hfun]
      exact (f_p_isBoundedAtImInfty p hp i).mul ih
  have hsum : ∀ S : Finset (Option (Fin p)),
      IsBoundedAtImInfty (fun τ : ℍ => ∑ i ∈ S, (f_p p hp i τ) ^ k) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact const_boundedAtFilter atImInfty 0
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ i ∈ insert a S, (f_p p hp i τ) ^ k) =
          (fun τ : ℍ => (f_p p hp a τ) ^ k) + (fun τ : ℍ => ∑ i ∈ S, (f_p p hp i τ) ^ k) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      exact (hpow a).add ih
  exact hsum Finset.univ

private noncomputable def Psum (k : ℕ) : ModularForm 𝒮ℒ (12 * (k : ℤ)) where
  toFun := psumFun p hp k
  slash_action_eq' _ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact slash_action_generators_SL2Z
      (psumFun_slash_SL p hp k ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (psumFun_slash_SL p hp k ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ
  holo' := psumFun_holo p hp k
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z
      (psumFun_slash_SL p hp k ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (psumFun_slash_SL p hp k ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ]
    exact psumFun_isBoundedAtImInfty p hp k

private lemma Psum_qExpansion_p_eq_expand (k : ℕ) :
    qExpansion (p : ℝ) (Psum p hp k : ℍ → ℂ) =
      (qExpansion 1 (Psum p hp k : ℍ → ℂ)).expand p hp.ne_zero := by
  have hc : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  have hper1 : Function.Periodic ((Psum p hp k : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (Psum p hp k) one_mem_strictPeriods_SL
  have hperp : Function.Periodic ((Psum p hp k : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
    simpa [nsmul_eq_mul, mul_one] using hper1.nsmul p
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (Psum p hp k : ℍ → ℂ)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hperp
      (Psum p hp k).holo' (ModularFormClass.bdd_at_infty (Psum p hp k))
  let S : PowerSeries ℂ := (qExpansion 1 (Psum p hp k : ℍ → ℂ)).expand p hp.ne_zero
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n)
      (Psum p hp k τ) := by
    intro τ
    have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hper1 (Psum p hp k).holo'
      (ModularFormClass.bdd_at_infty (Psum p hp k)) τ
    refine hasSum_comp_mul _ (Psum p hp k τ) p hp.ne_zero ?_ ?_
    · intro n hndvd
      rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hndvd, zero_smul]
    · refine h1.congr_fun fun m => ?_
      rw [PowerSeries.coeff_expand_mul, qParam_one_eq_qParam_p_pow p hp τ, ← pow_mul]
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) han hsum

private lemma Psum_qExpansion_p_eq_sum_pow (k : ℕ) :
    qExpansion (p : ℝ) (Psum p hp k : ℍ → ℂ) =
      ∑ i : Option (Fin p), (qExpansion (p : ℝ) (f_p p hp i)) ^ k := by
  have han_pow : ∀ i : Option (Fin p),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => (f_p p hp i τ) ^ k)) 0 ∧
      qExpansion (p : ℝ) (fun τ => (f_p p hp i τ) ^ k) =
        (qExpansion (p : ℝ) (f_p p hp i)) ^ k := by
    intro i
    induction k with
    | zero =>
      simp only [pow_zero]
      constructor
      · have hp1 : Function.Periodic ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := fun _ => rfl
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp1
          (fun _ => mdifferentiableAt_const) (const_boundedAtFilter atImInfty 1)
      · exact UpperHalfPlane.qExpansion_one (p : ℝ)
    | succ k ih =>
      have hfun : (fun τ : ℍ => (f_p p hp i τ) ^ (k + 1)) =
          (f_p p hp i) * (fun τ : ℍ => (f_p p hp i τ) ^ k) := by
        ext τ; simp [pow_succ']
      rw [hfun]
      have hmul_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((f_p p hp i) * (fun τ : ℍ => (f_p p hp i τ) ^ k))) 0 := by
        rw [UpperHalfPlane.cuspFunction_mul (f_p_analytic p hp i).continuousAt ih.1.continuousAt]
        exact (f_p_analytic p hp i).mul ih.1
      refine ⟨hmul_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_mul (f_p_analytic p hp i) ih.1, ih.2, pow_succ']
  have han_sum : ∀ S : Finset (Option (Fin p)),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => ∑ i ∈ S, (f_p p hp i τ) ^ k)) 0 ∧
      qExpansion (p : ℝ) (fun τ => ∑ i ∈ S, (f_p p hp i τ) ^ k) =
        ∑ i ∈ S, (qExpansion (p : ℝ) (f_p p hp i)) ^ k := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      constructor
      · have hp0 : Function.Periodic ((0 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := fun _ => rfl
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp0
          (fun _ => mdifferentiableAt_const) (const_boundedAtFilter atImInfty 0)
      · exact UpperHalfPlane.qExpansion_zero (p : ℝ)
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ i ∈ insert a S, (f_p p hp i τ) ^ k) =
          (fun τ => (f_p p hp a τ) ^ k) + (fun τ => ∑ i ∈ S, (f_p p hp i τ) ^ k) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      have hadd_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((fun τ => (f_p p hp a τ) ^ k) + (fun τ => ∑ i ∈ S, (f_p p hp i τ) ^ k))) 0 := by
        rw [UpperHalfPlane.cuspFunction_add (han_pow a).1.continuousAt ih.1.continuousAt]
        exact (han_pow a).1.add ih.1
      refine ⟨hadd_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_add (han_pow a).1 ih.1, (han_pow a).2, ih.2,
        Finset.sum_insert haS]
  have hp_eq : (Psum p hp k : ℍ → ℂ) = fun τ => ∑ i : Option (Fin p), (f_p p hp i τ) ^ k := rfl
  rw [hp_eq]
  exact (han_sum Finset.univ).2

end PrimeSection

private noncomputable def scaleSeries (ζ : ℂ) : PowerSeries ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n => ζ ^ n * f.coeff n
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [← hsum, pow_add]
    ring
  map_zero' := by ext n; simp
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    ring

section PrimeSection2
variable (p : ℕ) (hp : p.Prime)
include hp

private lemma f_p_some_qExpansion_pow (b : Fin p) (k : ℕ) :
    (qExpansion (p : ℝ) (f_p p hp (some b))) ^ k =
      PowerSeries.mk fun n => ((Δℤ ^ k).coeff n : ℂ) * ζ_p p ^ (b.val * n) := by
  have h1 : qExpansion (p : ℝ) (f_p p hp (some b)) =
      scaleSeries (ζ_p p ^ b.val) (Δℤ.map (Int.castRingHom ℂ)) := by
    rw [f_p_some_qExpansion p hp b]
    ext n
    simp only [scaleSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_map, eq_intCast, ← pow_mul]
    ring
  rw [h1, ← map_pow, ← map_pow]
  ext n
  simp only [scaleSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map, eq_intCast, ← pow_mul]
  ring

private lemma f_p_none_qExpansion_pow (k : ℕ) :
    (qExpansion (p : ℝ) (f_p p hp none)) ^ k =
      ((p : ℂ) ^ (12 * k)) •
        (((Δℤ ^ k).map (Int.castRingHom ℂ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_zero, one_smul, map_one]
  | succ k ih =>
    rw [pow_succ _ k, ih, f_p_none_qExpansion p hp, pow_succ _ k, map_mul, map_mul,
      smul_mul_smul_comm, ← pow_add, show 12 * k + 12 = 12 * (k + 1) by ring]

private lemma sum_ζ_p_pow (n : ℕ) :
    ∑ b : Fin p, ζ_p p ^ (b.val * n) = if p ∣ n then (p : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => ζ_p p ^ (b * n))]
  by_cases hpn : p ∣ n
  · rw [if_pos hpn]
    have hterm : ∀ b ∈ Finset.range p, ζ_p p ^ (b * n) = 1 := by
      intro b _
      obtain ⟨k, rfl⟩ := hpn
      rw [show b * (p * k) = p * (b * k) by ring, pow_mul, ζ_p_pow_p p hp, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · rw [if_neg hpn]
    have hne1 : ζ_p p ^ n ≠ 1 := by
      intro heq
      exact hpn ((ζ_p_pow_eq_one_iff p hp n).mp heq)
    have hgeom : (∑ b ∈ Finset.range p, (ζ_p p ^ n) ^ b) * (ζ_p p ^ n - 1) =
        (ζ_p p ^ n) ^ p - 1 := geom_sum_mul (ζ_p p ^ n) p
    have hrhs : (ζ_p p ^ n) ^ p - 1 = 0 := by
      rw [← pow_mul, mul_comm n p, pow_mul, ζ_p_pow_p p hp, one_pow, sub_self]
    rw [hrhs] at hgeom
    have hsum0 : ∑ b ∈ Finset.range p, (ζ_p p ^ n) ^ b = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    rw [← hsum0]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← pow_mul, mul_comm b n]

end PrimeSection2

private noncomputable def PsumDivℤ (p k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    (Δℤ ^ k).coeff (m * p) +
      if p ∣ m then (p : ℤ) ^ (12 * k - 1) * (Δℤ ^ k).coeff (m / p) else 0

private noncomputable def Psumℤ (p k : ℕ) : PowerSeries ℤ :=
  PowerSeries.C (p : ℤ) * PsumDivℤ p k

section PrimeSection2b
variable (p : ℕ) (hp : p.Prime)
include hp

private lemma Psum_qExpansion_eq (k : ℕ) (hk : 1 ≤ k) :
    qExpansion 1 (Psum p hp k : ℍ → ℂ) = (Psumℤ p k).map (Int.castRingHom ℂ) := by
  have hex : (qExpansion (p : ℝ) (Psum p hp k : ℍ → ℂ)) =
      ((Psumℤ p k).map (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    rw [Psum_qExpansion_p_eq_sum_pow p hp k, Fintype.sum_option]
    rw [f_p_none_qExpansion_pow p hp k]
    have hsum_some : (∑ b : Fin p, (qExpansion (p : ℝ) (f_p p hp (some b))) ^ k) =
        PowerSeries.mk fun m => ((Δℤ ^ k).coeff m : ℂ) * if p ∣ m then (p : ℂ) else 0 := by
      simp_rw [f_p_some_qExpansion_pow p hp _ k]
      ext m
      rw [map_sum, PowerSeries.coeff_mk]
      simp_rw [PowerSeries.coeff_mk, ← Finset.mul_sum, sum_ζ_p_pow p hp m]
    rw [hsum_some]
    ext m
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_expand,
      PowerSeries.coeff_map, eq_intCast, PowerSeries.coeff_mk]
    by_cases hpm : p ∣ m
    · rw [if_pos hpm, if_pos hpm]
      obtain ⟨j, rfl⟩ := hpm
      rw [Nat.mul_div_cancel_left j hp.pos]
      by_cases hpj : p ∣ j
      · have hsq : p ^ 2 ∣ p * j := by
          obtain ⟨t, rfl⟩ := hpj
          exact ⟨t, by ring⟩
        rw [if_pos hsq]
        have hdiv : p * j / p ^ 2 = j / p := by
          obtain ⟨t, rfl⟩ := hpj
          rw [show p * (p * t) = p ^ 2 * t by ring,
            Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero (pow_ne_zero 2 hp.ne_zero)),
            Nat.mul_div_cancel_left t hp.pos]
        rw [hdiv]
        have hpow12 : (p : ℂ) ^ (12 * k) = (p : ℂ) * (p : ℂ) ^ (12 * k - 1) := by
          rw [← pow_succ', show 12 * k - 1 + 1 = 12 * k by omega]
        rw [hpow12, Psumℤ, PowerSeries.coeff_C_mul, PsumDivℤ, PowerSeries.coeff_mk,
          Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_ite, Int.cast_mul,
          Int.cast_pow, Int.cast_natCast, Int.cast_zero, if_pos hpj, mul_comm j p]
        ring
      · have hnsq : ¬ p ^ 2 ∣ p * j := by
          intro hsq
          apply hpj
          obtain ⟨t, ht⟩ := hsq
          refine ⟨t, ?_⟩
          have ht' : p * j = p * (p * t) := by rw [ht, sq, mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left hp.pos ht'
        rw [if_neg hnsq, mul_zero, zero_add, Psumℤ, PowerSeries.coeff_C_mul, PsumDivℤ,
          PowerSeries.coeff_mk, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_ite,
          Int.cast_zero, if_neg hpj, add_zero, mul_comm j p]
        ring
    · have hnsq : ¬ p ^ 2 ∣ m := fun h => hpm (dvd_trans ⟨p, sq p⟩ h)
      rw [if_neg hpm, if_neg hnsq, mul_zero, mul_zero, zero_add, if_neg hpm]
  rw [Psum_qExpansion_p_eq_expand p hp k] at hex
  ext m
  have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * m)) hex
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hm
  exact hm

private lemma PsumDiv_qExpansion_eq (k : ℕ) (hk : 1 ≤ k) :
    qExpansion 1 (((p : ℂ)⁻¹ • Psum p hp k : ModularForm 𝒮ℒ (12 * (k : ℤ))) : ℍ → ℂ) =
      (PsumDivℤ p k).map (Int.castRingHom ℂ) := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    Psum_qExpansion_eq p hp k hk, Psumℤ, map_mul, PowerSeries.map_C, eq_intCast, Int.cast_natCast]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  ext m
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hpne, one_mul]

private lemma PsumDivℤ_mod2_eq_Tp (hp2 : p ≠ 2) (k : ℕ) (_hk : 1 ≤ k) :
    (PsumDivℤ p k).map (Int.castRingHom (ZMod 2)) = Tp p (JSeries ^ k) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : ((p : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_natCast]
    exact hp_odd.natCast_zmod_two
  have hpow : (Δℤ ^ k).map (Int.castRingHom (ZMod 2)) = JSeries ^ k := by
    rw [map_pow, Δℤ_mod2_eq_JSeries]
  ext m
  rw [PowerSeries.coeff_map, eq_intCast, PsumDivℤ, PowerSeries.coeff_mk, Tp_coeff,
    Int.cast_add]
  have hc1 : (((Δℤ ^ k).coeff (m * p) : ℤ) : ZMod 2) = (JSeries ^ k).coeff (m * p) := by
    rw [← hpow, PowerSeries.coeff_map, eq_intCast]
  rw [hc1]
  congr 1
  split_ifs with hpm
  · rw [Int.cast_mul, Int.cast_pow, hp_mod2, one_pow, one_mul, ← hpow,
      PowerSeries.coeff_map, eq_intCast]
  · simp

private lemma Tp_JSeries_pow_mem_adjoin_J (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ Q : Polynomial (ZMod 2), Q.natDegree ≤ k ∧ Tp p (JSeries ^ k) = Polynomial.aeval JSeries Q := by
  obtain ⟨Q, hQdeg, hQ⟩ := levelOne_mod2_mem_adjoin_J k
    ((p : ℂ)⁻¹ • Psum p hp k) (PsumDivℤ p k) (PsumDiv_qExpansion_eq p hp k hk)
  refine ⟨Q, hQdeg, ?_⟩
  rw [← PsumDivℤ_mod2_eq_Tp p hp hp2 k hk, hQ]
  rfl

/- ## Part C: Vieta Power-Sum Recurrence, Newton's Identities, Exact E_r(3) & E_r(5), T3_rec & T5_rec -/

private lemma vieta_psumDiv_rec (_hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (p + 2),
      (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * PsumDivℤ p (k + p + 1 - r) = 0 := by
  let x_i (i : Option (Fin p)) : PowerSeries ℂ := qExpansion (p : ℝ) (f_p p hp i)
  have hvieta_i : ∀ i : Option (Fin p),
      (∑ r ∈ Finset.range (p + 2),
        (-1 : PowerSeries ℂ) ^ r *
          (∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ j ∈ s, x_i j) *
          x_i i ^ (p + 1 - r)) = 0 := by
    intro i
    have hv := vieta_prod_sub x_i (x_i i)
    have hlhs : (∏ j : Option (Fin p), (x_i i - x_i j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hcard : Fintype.card (Option (Fin p)) = p + 1 := by simp
    rw [hlhs, hcard] at hv
    exact hv.symm
  have hsum_i : ∑ i : Option (Fin p),
      (∑ r ∈ Finset.range (p + 2),
        (-1 : PowerSeries ℂ) ^ r *
          (∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ j ∈ s, x_i j) *
          x_i i ^ (k + p + 1 - r)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm := congr_arg (· * x_i i ^ k) (hvieta_i i)
    simp only [zero_mul, Finset.sum_mul] at hm
    rw [← hm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_assoc _ (x_i i ^ (p + 1 - r)), ← pow_add, show p + 1 - r + k = k + p + 1 - r by omega]
  rw [Finset.sum_comm] at hsum_i
  have hℤ_rel : ∑ r ∈ Finset.range (p + 2),
      (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * Psumℤ p (k + p + 1 - r) = 0 := by
    have hℂ : ((∑ r ∈ Finset.range (p + 2),
        (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * Psumℤ p (k + p + 1 - r)).map
          (Int.castRingHom ℂ)).expand p hp.ne_zero = 0 := by
      rw [map_sum, map_sum, ← hsum_i]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hge1 : 1 ≤ k + p + 1 - r := by omega
      rw [← Finset.mul_sum, ← E_r_qExpansion_p_eq_sum_prod p hp r, E_r_qExpansion_p_eq_expand p hp r,
        E_r_qExpansion_eq p hp r, ← Psum_qExpansion_p_eq_sum_pow p hp (k + p + 1 - r),
        Psum_qExpansion_p_eq_expand p hp (k + p + 1 - r), Psum_qExpansion_eq p hp (k + p + 1 - r) hge1]
      simp only [map_mul, map_pow, map_neg, map_one]
    ext m
    have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * m)) hℂ
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, eq_intCast] at hm
    simp only [map_zero] at hm
    exact_mod_cast hm
  have hfactor : PowerSeries.C (p : ℤ) * ∑ r ∈ Finset.range (p + 2),
      (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * PsumDivℤ p (k + p + 1 - r) = 0 := by
    rw [Finset.mul_sum, ← hℤ_rel]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Psumℤ]
    ring
  have hCne : (PowerSeries.C (p : ℤ) : PowerSeries ℤ) ≠ 0 := by
    intro hC0
    have h0 := congr_arg (fun s : PowerSeries ℤ => s.coeff 0) hC0
    simp only [PowerSeries.coeff_C, ↓reduceIte, map_zero] at h0
    exact (Int.natCast_ne_zero.mpr hp.ne_zero) h0
  exact (mul_eq_zero.mp hfactor).resolve_left hCne

private lemma Tp_vieta_mod2 (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (p + 2),
      (E_rℤ p hp r).map (Int.castRingHom (ZMod 2)) * Tp p (JSeries ^ (k + p + 1 - r)) = 0 := by
  have h := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 2))) (vieta_psumDiv_rec p hp hp2 k hk)
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hge1 : 1 ≤ k + p + 1 - r := by omega
  have hneg1 : ((-1 : PowerSeries ℤ).map (Int.castRingHom (ZMod 2))) = 1 := by
    rw [map_neg, map_one]
    ext m
    rw [map_neg, PowerSeries.coeff_one]
    split_ifs <;> decide
  rw [map_mul, map_mul, map_pow, hneg1, one_pow, one_mul, PsumDivℤ_mod2_eq_Tp p hp hp2 _ hge1]

omit p hp in
private lemma newton_identity {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (v : ι → R) (r : ℕ) (hr : 1 ≤ r) :
    (r : R) * (∑ s ∈ (Finset.univ : Finset ι).powersetCard r, ∏ i ∈ s, v i) =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : R) ^ (j - 1) *
          (∑ s ∈ (Finset.univ : Finset ι).powersetCard (r - j), ∏ i ∈ s, v i) *
          (∑ i : ι, v i ^ j) := by
  classical
  let e : ℕ → R := fun k => ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, v i
  let A : ℕ → R := fun j => ∑ i : ι, v i ^ j *
    ∑ s ∈ ((Finset.univ : Finset ι).powersetCard (r - j)).filter (fun s => i ∉ s), ∏ x ∈ s, v x
  let B : ℕ → R := fun j => ∑ i : ι, v i ^ j *
    ∑ s ∈ ((Finset.univ : Finset ι).powersetCard (r - j)).filter (fun s => i ∈ s), ∏ x ∈ s, v x
  have hsplit_j : ∀ j ∈ Finset.Icc 1 r,
      e (r - j) * (∑ i : ι, v i ^ j) = A j + B j := by
    intro j _
    dsimp [e, A, B]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (∑ s ∈ _, _) (v i ^ j), ← mul_add]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not _ (fun s => i ∈ s) _).symm.trans (add_comm _ _)
  have hA1 : A 1 = (r : R) * e r := by
    dsimp [A, e]
    simp_rw [pow_one, Finset.mul_sum]
    have hbij : (∑ i : ι, ∑ s ∈ ((Finset.univ : Finset ι).powersetCard (r - 1)).filter (fun s => i ∉ s),
        v i * ∏ x ∈ s, v x) =
        ∑ s' ∈ (Finset.univ : Finset ι).powersetCard r, ∑ _i ∈ s', ∏ x ∈ s', v x := by
      have h1 : ∀ i : ι,
          (∑ s ∈ ((Finset.univ : Finset ι).powersetCard (r - 1)).filter (fun s => i ∉ s),
            v i * ∏ x ∈ s, v x) =
          ∑ s' ∈ ((Finset.univ : Finset ι).powersetCard r).filter (fun s' => i ∈ s'),
            ∏ x ∈ s', v x := by
        intro i
        refine Finset.sum_bij (fun s _ => insert i s) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i s⟩
          rw [Finset.card_insert_of_notMem hs.2, hs.1.2]
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1n := (Finset.mem_filter.mp hs₁).2
          have h2n := (Finset.mem_filter.mp hs₂).2
          ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_insert] at hx
          by_cases hxi : x = i
          · subst hxi; simp [h1n, h2n]
          · simpa [hxi] using hx
        · intro s' hs'
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs'
          refine ⟨s'.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase i s'⟩, Finset.insert_erase hs'.2⟩
          rw [Finset.card_erase_of_mem hs'.2, hs'.1.2]
        · intro s hs
          have hnin := (Finset.mem_filter.mp hs).2
          exact (Finset.prod_insert hnin).symm
      simp_rw [h1]
      trans ∑ i : ι, ∑ s' ∈ (Finset.univ : Finset ι).powersetCard r,
          if i ∈ s' then ∏ x ∈ s', v x else 0
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp
    rw [hbij]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hs').2, nsmul_eq_mul]
  have hB_shift : ∀ j : ℕ, 1 ≤ j → j < r → B j = A (j + 1) := by
    intro j hj1 hjr
    dsimp [B, A]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbij : (∑ s ∈ ((Finset.univ : Finset ι).powersetCard (r - j)).filter (fun s => i ∈ s),
        ∏ x ∈ s, v x) =
        ∑ t ∈ ((Finset.univ : Finset ι).powersetCard (r - (j + 1))).filter (fun t => i ∉ t),
          v i * ∏ x ∈ t, v x := by
      refine Finset.sum_bij (fun s _ => s.erase i) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase i s⟩
        rw [Finset.card_erase_of_mem hs.2, hs.1.2]
        omega
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1m := (Finset.mem_filter.mp hs₁).2
        have h2m := (Finset.mem_filter.mp hs₂).2
        rw [← Finset.insert_erase h1m, ← Finset.insert_erase h2m, heq]
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
        refine ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t⟩, Finset.erase_insert ht.2⟩
        rw [Finset.card_insert_of_notMem ht.2, ht.1.2]
        omega
      · intro s hs
        have hm := (Finset.mem_filter.mp hs).2
        have hp := Finset.mul_prod_erase s v hm
        exact hp.symm
    rw [hbij, ← Finset.mul_sum, ← mul_assoc, ← pow_succ]
  have hBr : B r = 0 := by
    dsimp [B]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hemp : ((Finset.univ : Finset ι).powersetCard (r - r)).filter (fun s => i ∈ s) = ∅ := by
      rw [Nat.sub_self, Finset.powersetCard_zero, Finset.filter_singleton]
      simp
    rw [hemp, Finset.sum_empty, mul_zero]
  change (r : R) * e r = ∑ j ∈ Finset.Icc 1 r, ((-1 : R) ^ (j - 1) * e (r - j)) * ∑ i : ι, v i ^ j
  simp_rw [mul_assoc]
  trans ∑ j ∈ Finset.Icc 1 r, (-1 : R) ^ (j - 1) * (A j + B j)
  · have hsplit_term : (∑ j ∈ Finset.Icc 1 r, (-1 : R) ^ (j - 1) * (A j + B j)) =
        (∑ j ∈ Finset.Icc 1 r, (-1 : R) ^ (j - 1) * A j) +
        (∑ j ∈ Finset.Icc 1 r, (-1 : R) ^ (j - 1) * B j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit_term]
    have hA_split : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB_split : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    nth_rw 1 [hA_split]
    rw [Finset.sum_insert (by simp)]
    rw [hB_split, Finset.sum_insert (by simp; omega)]
    rw [Nat.sub_self, pow_zero, one_mul, hA1, hBr, mul_zero, zero_add]
    have hB_match : (∑ j ∈ Finset.Icc 1 (r - 1), (-1 : R) ^ (j - 1) * B j) =
        -(∑ j ∈ Finset.Icc 2 r, (-1 : R) ^ (j - 1) * A j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [hB_shift j hj.1 (by omega), show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
        ring
    rw [hB_match]
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hsplit_j j hj]

private lemma E_rℤ_newton (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    (r : ℤ) * (E_rℤ p hp r).coeff m =
      ∑ j ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (j - 1) * (E_rℤ p hp (r - j) * Psumℤ p j).coeff m := by
  have hℂ_series : (r : PowerSeries ℂ) * qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) =
      ∑ j ∈ Finset.Icc 1 r, (-1 : PowerSeries ℂ) ^ (j - 1) *
        qExpansion (p : ℝ) (E_r p hp (r - j) : ℍ → ℂ) *
        qExpansion (p : ℝ) (Psum p hp j : ℍ → ℂ) := by
    rw [E_r_qExpansion_p_eq_sum_prod p hp r]
    simp_rw [E_r_qExpansion_p_eq_sum_prod p hp _, Psum_qExpansion_p_eq_sum_pow p hp _]
    have hnewt := newton_identity (R := PowerSeries ℂ) (fun i => qExpansion (p : ℝ) (f_p p hp i)) r hr
    exact_mod_cast hnewt
  have hℤ_series : (PowerSeries.C (r : ℤ)) * E_rℤ p hp r =
      ∑ j ∈ Finset.Icc 1 r, (-1 : PowerSeries ℤ) ^ (j - 1) *
        E_rℤ p hp (r - j) * Psumℤ p j := by
    have hhex : (((PowerSeries.C (r : ℤ) * E_rℤ p hp r).map (Int.castRingHom ℂ)).expand p hp.ne_zero) =
        (((∑ j ∈ Finset.Icc 1 r, (-1 : PowerSeries ℤ) ^ (j - 1) * E_rℤ p hp (r - j) *
            Psumℤ p j).map (Int.castRingHom ℂ)).expand p hp.ne_zero) := by
      rw [map_mul, PowerSeries.map_C, map_mul, PowerSeries.expand_C, eq_intCast,
        Int.cast_natCast, ← E_r_qExpansion_eq p hp r, ← E_r_qExpansion_p_eq_expand p hp r]
      have hlhs_r : PowerSeries.C (r : ℂ) * qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) =
          (r : PowerSeries ℂ) * qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) := by
        simp
      rw [hlhs_r, hℂ_series, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [E_r_qExpansion_p_eq_expand p hp (r - j), E_r_qExpansion_eq p hp (r - j),
        Psum_qExpansion_p_eq_expand p hp j, Psum_qExpansion_eq p hp j hj1]
      simp only [map_mul, map_pow, map_neg, map_one]
    ext t
    have ht := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * t)) hhex
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at ht
    exact Int.cast_injective ht
  have hm := congr_arg (fun s : PowerSeries ℤ => s.coeff m) hℤ_series
  rw [PowerSeries.coeff_C_mul, map_sum] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hneg : ((-1 : PowerSeries ℤ) ^ (j - 1)) = PowerSeries.C ((-1 : ℤ) ^ (j - 1)) := by simp
  rw [mul_assoc, hneg, PowerSeries.coeff_C_mul]

end PrimeSection2b

/- ## Exact Computable Tables for Delta (n ≤ 30), Psum3/Psum5, and E_r(3)/E_r(5) -/

private def divSumAux (k n : ℕ) : ℕ → ℤ
  | 0 => 0
  | d + 1 => (if (d + 1) ∣ n then ((d + 1 : ℕ) : ℤ) ^ k else 0) + divSumAux k n d

private def convL (a b : List ℤ) (n : ℕ) : ℤ :=
  (List.range (n + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (n - i) 0) 0

private def sigma3L : List ℤ := [0, 1, 9, 28, 73, 126, 252, 344, 585, 757, 1134, 1332, 2044, 2198, 3096, 3528, 4681, 4914, 6813, 6860, 9198, 9632, 11988, 12168, 16380, 15751, 19782, 20440, 25112, 24390, 31752]
private def sigma5L : List ℤ := [0, 1, 33, 244, 1057, 3126, 8052, 16808, 33825, 59293, 103158, 161052, 257908, 371294, 554664, 762744, 1082401, 1419858, 1956669, 2476100, 3304182, 4101152, 5314716, 6436344, 8253300, 9768751, 12252702, 14408200, 17766056, 20511150, 25170552]
private def E4L : List ℤ := [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560, 527520, 743040, 846720, 1123440, 1179360, 1635120, 1646400, 2207520, 2311680, 2877120, 2920320, 3931200, 3780240, 4747680, 4905600, 6026880, 5853600, 7620480]
private def E6L : List ℤ := [1, -504, -16632, -122976, -532728, -1575504, -4058208, -8471232, -17047800, -29883672, -51991632, -81170208, -129985632, -187132176, -279550656, -384422976, -545530104, -715608432, -986161176, -1247954400, -1665307728, -2066980608, -2678616864, -3243917376, -4159663200, -4923450504, -6175361808, -7261732800, -8954092224, -10337619600, -12685958208]
private def E42L : List ℤ := [1, 480, 61920, 1050240, 7926240, 37500480, 135480960, 395301120, 1014559200, 2296875360, 4837561920, 9353842560, 17342613120, 30119288640, 50993844480, 82051050240, 129863578080, 196962563520, 296296921440, 429058435200, 619245426240, 864918850560, 1206645690240, 1634316215040, 2219855529600, 2929725000480, 3885388234560, 5023266412800, 6527607394560, 8279940628800, 10584585480960]
private def deltaL : List ℤ := [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840]
private def powDeltaL : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840], [0, 0, 1, -48, 1080, -15040, 143820, -985824, 4857920, -16295040, 28412910, 38671600, -424520544, 1268350272, -1211937160, -4306546080, 18293091840, -23522231424, -26299018683, 137218594320, -150999182320, -134713340160, 449283648132, -106334043808, -362433219840, -1098958060800, 2872963807910, 2592937954080, -13217772238272, 6804021206080, 18863134609320], [0, 0, 0, 1, -72, 2484, -54528, 852426, -10055232, 92389176, -671302656, 3858182955, -17183392736, 55424393460, -98492944896, -138398873682, 1754429566464, -6543407393352, 11399973267456, 9872745919317, -120249696817008, 328342926322544, -252123333707520, -1160877406548546, 4385028066775296, -5245695645374160, -6951417853215744, 34841458485708282, -42717777074276544, -30897215823693852, 154083215690316288], [0, 0, 0, 0, 1, -96, 4464, -133760, 2897880, -48264768, 641207744, -6954435840, 62452035180, -467536231520, 2916146241888, -14993052561792, 61695767581248, -187599812159040, 302907998183040, 676931170946304, -7255673126427378, 28908305661771648, -61348773982345520, -4835096198025600, 561903121129250592, -2144521474142940800, 3546261034268171712, 3095826871020721920, -33842643361650715080, 85281536978719677216, -52201576900169625312], [0, 0, 0, 0, 0, 1, -120, 7020, -266560, 7379190, -158562144, 2748847640, -39443189760, 476711357265, -4910778324400, 43440479153652, -331129448133120, 2173189785854230, -12199334429782080, 57636170473930920, -220943909849546752, 623388743422483500, -812126951793317160, -3523640114226532300, 30320518707908670720, -120973300167097237860, 276579471791640686240, -64684202649816639240, -2424715928472711536640, 11093472816986328406365, -24474145981245872799888], [0, 0, 0, 0, 0, 0, 1, -144, 10152, -466752, 15727140, -413754912, 8840886912, -157563209088, 2386586841210, -31143253089520, 353579854769856, -3516764067625536, 30776805316993176, -237437426670073056, 1613400289468070400, -9612887800803073920, 49716646820528064507, -218662915990351987440, 781993772552050226144, -2005465817609493782400, 1626578418449627344548, 17827565419751992695648, -126908172609653047041792, 492222681149102696452608, -1142664572448883177135650]]
private def P3L : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0], [0, 756, -18144, 190512, -1112832, 3651480, -4572288], [0, -144, 431460, -48885120, -1273561632, -12919638240, 203532480432], [0, 3, -163584, 277167528, -51550178208, -415196621046, 34199919802368], [0, 0, 13392, -144794304, 187356105540, -44979157685376, 908723994549120]]
private def P5L : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0], [0, 24150, -579600, 6085800, -35548800, 116644500, -146059200], [0, -75200, 142064550, -21532730400, -754995911600, -5494790304000, 94315673046600], [0, 12420, -3356513280, -691994368410, -601248484085040, -26228478226870800, 770416078451581440], [0, -480, 3206038720, -74965262808960, -36278365632136890, -10722607370714704000, -261007884500848126560], [0, 5, -792810720, 217202395768260, -1104719549247733760, -604866500835486189300, -122370729906229363999440], [0, 0, 78635700, -155716265447600, 8067001447340352000, -10027329088047468912000, -5713322862244415885678250]]
private def E3L : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0], [0, 756, -18144, 190512, -1112832, 3651480, -4572288], [0, 72, 70038, 10725696, 945410256, 2161868400, -60667086456], [0, 1, -96, 4464, 38130016, 37223960334, 5700026450304], [0, 0, 0, 0, 531441, -51018336, 2372352624]]
private def E5L : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0], [0, 24150, -579600, 6085800, -35548800, 116644500, -146059200], [0, 37600, 220578975, -3230974800, 692438105800, -1638438048000, -5218306548300], [0, 4140, -210797760, 379583371780, -68027189611680, -468943689798600, 44405705695860480], [0, 120, 5351320, 12753714240, 7890714599535, 2024126952326000, 269967771539486640], [0, 1, -144, 10152, -466752, 15727140, 28883120112], [0, 0, 0, 0, 0, 0, 244140625]]

private lemma sigma3L_ok :
    ∀ n : Fin 31, sigma3L.getD n.val 0 = if n.val = 0 then 0 else divSumAux 3 n.val n.val := by
  decide

private lemma sigma5L_ok :
    ∀ n : Fin 31, sigma5L.getD n.val 0 = if n.val = 0 then 0 else divSumAux 5 n.val n.val := by
  decide

private lemma e4L_ok :
    ∀ n : Fin 31, E4L.getD n.val 0 = if n.val = 0 then 1 else 240 * sigma3L.getD n.val 0 := by
  decide

private lemma e6L_ok :
    ∀ n : Fin 31, E6L.getD n.val 0 = if n.val = 0 then 1 else -504 * sigma5L.getD n.val 0 := by
  decide

private lemma e42L_ok : ∀ n : Fin 31, E42L.getD n.val 0 = convL E4L E4L n.val := by decide

private lemma deltaL_ok : ∀ n : Fin 31,
    1728 * deltaL.getD n.val 0 = convL E42L E4L n.val - convL E6L E6L n.val := by
  decide

private lemma powDeltaL_zero_ok : ∀ n : Fin 31,
    (powDeltaL.getD 0 []).getD n.val 0 = if n.val = 0 then 1 else 0 := by
  decide

private lemma powDeltaL_succ_ok : ∀ k : Fin 6, ∀ n : Fin 31,
    (powDeltaL.getD (k.val + 1) []).getD n.val 0 =
      convL (powDeltaL.getD k.val []) deltaL n.val := by
  decide

private lemma P3L_ok : ∀ k : Fin 4, ∀ m : Fin 7,
    (P3L.getD (k.val + 1) []).getD m.val 0 =
      (3 : ℤ) * (powDeltaL.getD (k.val + 1) []).getD (m.val * 3) 0 +
        if 3 ∣ m.val then (3 : ℤ) ^ (12 * (k.val + 1)) *
          (powDeltaL.getD (k.val + 1) []).getD (m.val / 3) 0 else 0 := by
  decide

private lemma P5L_ok : ∀ k : Fin 6, ∀ m : Fin 7,
    (P5L.getD (k.val + 1) []).getD m.val 0 =
      (5 : ℤ) * (powDeltaL.getD (k.val + 1) []).getD (m.val * 5) 0 +
        if 5 ∣ m.val then (5 : ℤ) ^ (12 * (k.val + 1)) *
          (powDeltaL.getD (k.val + 1) []).getD (m.val / 5) 0 else 0 := by
  decide

private lemma E3L_zero_ok : ∀ m : Fin 7, (E3L.getD 0 []).getD m.val 0 = if m.val = 0 then 1 else 0 := by
  decide

private lemma E5L_zero_ok : ∀ m : Fin 7, (E5L.getD 0 []).getD m.val 0 = if m.val = 0 then 1 else 0 := by
  decide

private lemma E3L_newton_ok : ∀ r : Fin 4, ∀ m : Fin 7,
    ((r.val + 1 : ℕ) : ℤ) * (E3L.getD (r.val + 1) []).getD m.val 0 =
      (List.range (r.val + 1)).foldl (fun acc j0 =>
        let j := j0 + 1
        acc + (-1 : ℤ) ^ j0 * convL (E3L.getD (r.val + 1 - j) []) (P3L.getD j []) m.val) 0 := by
  decide

private lemma E5L_newton_ok : ∀ r : Fin 6, ∀ m : Fin 7,
    ((r.val + 1 : ℕ) : ℤ) * (E5L.getD (r.val + 1) []).getD m.val 0 =
      (List.range (r.val + 1)).foldl (fun acc j0 =>
        let j := j0 + 1
        acc + (-1 : ℤ) ^ j0 * convL (E5L.getD (r.val + 1 - j) []) (P5L.getD j []) m.val) 0 := by
  decide

private lemma E3L_mod2_ok : ∀ r : Fin 5, ∀ m : Fin 5, m.val ≤ r.val →
    ((E3L.getD r.val []).getD m.val 0 : ZMod 2) =
      if (r.val = 0 ∧ m.val = 0) ∨ (r.val = 3 ∧ m.val = 1) ∨ (r.val = 4 ∧ m.val = 4)
      then 1 else 0 := by
  decide

private lemma E5L_mod2_ok : ∀ r : Fin 7, ∀ m : Fin 7, m.val ≤ r.val →
    ((E5L.getD r.val []).getD m.val 0 : ZMod 2) =
      if (r.val = 0 ∧ m.val = 0) ∨ (r.val = 2 ∧ m.val = 2) ∨ (r.val = 4 ∧ m.val = 4) ∨
         (r.val = 5 ∧ m.val = 1) ∨ (r.val = 6 ∧ m.val = 6)
      then 1 else 0 := by
  decide

private lemma T3_base_mod2_ok : ∀ k : Fin 4, ∀ m : Fin 5, m.val ≤ k.val + 1 →
    (((powDeltaL.getD (k.val + 1) []).getD (m.val * 3) 0 +
      if 3 ∣ m.val then (3 : ℤ) ^ (12 * (k.val + 1) - 1) *
        (powDeltaL.getD (k.val + 1) []).getD (m.val / 3) 0 else 0 : ℤ) : ZMod 2) =
      if k.val + 1 = 3 ∧ m.val = 1 then 1 else 0 := by
  decide

private lemma T5_base_mod2_ok : ∀ k : Fin 6, ∀ m : Fin 7, m.val ≤ k.val + 1 →
    (((powDeltaL.getD (k.val + 1) []).getD (m.val * 5) 0 +
      if 5 ∣ m.val then (5 : ℤ) ^ (12 * (k.val + 1) - 1) *
        (powDeltaL.getD (k.val + 1) []).getD (m.val / 5) 0 else 0 : ℤ) : ZMod 2) =
      if k.val + 1 = 5 ∧ m.val = 1 then 1 else 0 := by
  decide

private lemma divSumAux_eq_sum (k n d : ℕ) :
    divSumAux k n d = ∑ i ∈ Finset.Icc 1 d, if i ∣ n then (i : ℤ) ^ k else 0 := by
  induction d with
  | zero => simp [divSumAux]
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [divSumAux, hsplit, Finset.sum_insert (by simp), ih]

private lemma divSumAux_eq_sigma (k n : ℕ) (hn : n ≠ 0) :
    divSumAux k n n = (ArithmeticFunction.sigma k n : ℤ) := by
  rw [divSumAux_eq_sum, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun i _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hi⟩; exact ⟨hi, hn⟩
  · rintro ⟨hi, _⟩
    have hpos : 0 < i := Nat.pos_of_dvd_of_pos hi (Nat.pos_of_ne_zero hn)
    have hle : i ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hi
    exact ⟨⟨hpos, hle⟩, hi⟩

private lemma convL_eq_sum (a b : List ℤ) (n : ℕ) :
    convL a b n = ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0 := by
  dsimp [convL]
  have hgen : ∀ (k : ℕ) (acc : ℤ),
      (List.range k).foldl (fun s i => s + a.getD i 0 * b.getD (n - i) 0) acc =
        acc + ∑ i ∈ Finset.range k, a.getD i 0 * b.getD (n - i) 0 := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
      ring
  simpa using hgen (n + 1) 0

private lemma E4L_eq (n : ℕ) (hn : n < 31) : E4L.getD n 0 = E₄ℤ.coeff n := by
  rw [e4L_ok ⟨n, hn⟩, sigma3L_ok ⟨n, hn⟩, E₄ℤ, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, Aℤ_coeff]
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte, zero_add, divSumAux_eq_sigma 3 n hn0]

private lemma E6L_eq (n : ℕ) (hn : n < 31) : E6L.getD n 0 = E₆ℤ.coeff n := by
  rw [e6L_ok ⟨n, hn⟩, sigma5L_ok ⟨n, hn⟩, E₆ℤ, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, Bℤ_coeff]
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte, zero_sub, divSumAux_eq_sigma 5 n hn0]
    ring

private lemma coeff_mul_eq_convL {f g : PowerSeries ℤ} {a b : List ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, a.getD i 0 = f.coeff i) (hg : ∀ i ≤ n, b.getD i 0 = g.coeff i) :
    convL a b n = (f * g).coeff n := by
  rw [convL_eq_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i hle, hg (n - i) (by omega)]

private lemma deltaL_eq (n : ℕ) (hn : n < 31) : deltaL.getD n 0 = Δℤ.coeff n := by
  have h1728 : (1728 : ℤ) * deltaL.getD n 0 = (1728 : ℤ) * Δℤ.coeff n := by
    rw [deltaL_ok ⟨n, hn⟩]
    have hE4_le : ∀ i ≤ n, E4L.getD i 0 = E₄ℤ.coeff i := fun i hi => E4L_eq i (by omega)
    have hE6_le : ∀ i ≤ n, E6L.getD i 0 = E₆ℤ.coeff i := fun i hi => E6L_eq i (by omega)
    have hE42_le : ∀ i ≤ n, E42L.getD i 0 = (E₄ℤ * E₄ℤ).coeff i := fun i hi => by
      rw [e42L_ok ⟨i, by omega⟩]
      exact coeff_mul_eq_convL (fun j hj => E4L_eq j (by simp only at hj; omega))
        (fun j hj => E4L_eq j (by simp only at hj; omega))
    have hc1 : convL E42L E4L n = (E₄ℤ ^ 3).coeff n := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
      exact coeff_mul_eq_convL hE42_le hE4_le
    have hc2 : convL E6L E6L n = (E₆ℤ ^ 2).coeff n := by
      rw [sq]
      exact coeff_mul_eq_convL hE6_le hE6_le
    rw [hc1, hc2, ← map_sub, ← Δℤ_relation, PowerSeries.coeff_C_mul]
  exact mul_left_cancel₀ (by decide : (1728 : ℤ) ≠ 0) h1728

private lemma powDeltaL_eq : ∀ k : ℕ, k ≤ 6 → ∀ n : ℕ, n < 31 →
    (powDeltaL.getD k []).getD n 0 = (Δℤ ^ k).coeff n := by
  intro k
  induction k with
  | zero =>
    intro _ n hn
    rw [powDeltaL_zero_ok ⟨n, hn⟩, pow_zero, PowerSeries.coeff_one]
  | succ k ih =>
    intro hk n hn
    rw [powDeltaL_succ_ok ⟨k, by omega⟩ ⟨n, hn⟩, pow_succ]
    exact coeff_mul_eq_convL (fun i hi => ih (by omega) i (by omega)) (fun i hi => deltaL_eq i (by omega))

private lemma P3L_eq (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (m : ℕ) (hm : m < 7) :
    (P3L.getD k []).getD m 0 = (Psumℤ 3 k).coeff m := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [P3L_ok ⟨k', by omega⟩ ⟨m, hm⟩, Psumℤ, PsumDivℤ, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, mul_add]
  have hp1 : (powDeltaL.getD (k' + 1) []).getD (m * 3) 0 = (Δℤ ^ (k' + 1)).coeff (m * 3) :=
    powDeltaL_eq (k' + 1) (by omega) (m * 3) (by omega)
  rw [hp1]
  split_ifs with hm3
  · have hp2 : (powDeltaL.getD (k' + 1) []).getD (m / 3) 0 = (Δℤ ^ (k' + 1)).coeff (m / 3) :=
      powDeltaL_eq (k' + 1) (by omega) (m / 3) (by omega)
    dsimp only
    push_cast
    rw [hp2, mul_add, ← mul_assoc, ← pow_succ']
  · simp

private lemma P5L_eq (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (m : ℕ) (hm : m < 7) :
    (P5L.getD k []).getD m 0 = (Psumℤ 5 k).coeff m := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [P5L_ok ⟨k', by omega⟩ ⟨m, hm⟩, Psumℤ, PsumDivℤ, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, mul_add]
  have hp1 : (powDeltaL.getD (k' + 1) []).getD (m * 5) 0 = (Δℤ ^ (k' + 1)).coeff (m * 5) :=
    powDeltaL_eq (k' + 1) (by omega) (m * 5) (by omega)
  rw [hp1]
  split_ifs with hm5
  · have hp2 : (powDeltaL.getD (k' + 1) []).getD (m / 5) 0 = (Δℤ ^ (k' + 1)).coeff (m / 5) :=
      powDeltaL_eq (k' + 1) (by omega) (m / 5) (by omega)
    dsimp only
    push_cast
    rw [hp2, mul_add, ← mul_assoc, ← pow_succ']
  · simp

private lemma foldl_range_newton_eq (r : ℕ) (g : ℕ → ℤ) :
    (List.range r).foldl (fun acc j0 => acc + (-1 : ℤ) ^ j0 * g (j0 + 1)) 0 =
      ∑ j ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (j - 1) * g j := by
  have hgen : ∀ (k : ℕ) (acc : ℤ),
      (List.range k).foldl (fun s j0 => s + (-1 : ℤ) ^ j0 * g (j0 + 1)) acc =
        acc + ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (j - 1) * g j := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      ring
  simpa using hgen r 0

private lemma prime_five : Nat.Prime 5 := by decide

private lemma E3L_eq : ∀ r : ℕ, r ≤ 4 → ∀ m : ℕ, m < 7 →
    (E3L.getD r []).getD m 0 = (E_rℤ 3 Nat.prime_three r).coeff m := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr m hm
    cases r with
    | zero =>
      rw [E3L_zero_ok ⟨m, hm⟩, E_rℤ_zero, PowerSeries.coeff_one]
    | succ r =>
      have hr1 : ((r + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hr1
      rw [E3L_newton_ok ⟨r, by omega⟩ ⟨m, hm⟩, E_rℤ_newton 3 Nat.prime_three (r + 1) (by omega) m]
      dsimp only
      rw [foldl_range_newton_eq (r + 1) fun j =>
        convL (E3L.getD (r + 1 - j) []) (P3L.getD j []) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      congr 1
      exact coeff_mul_eq_convL
        (fun i hi => ih (r + 1 - j) (by omega) (by omega) i (by omega))
        (fun i hi => P3L_eq j hj.1 (by omega) i (by omega))

private lemma E5L_eq : ∀ r : ℕ, r ≤ 6 → ∀ m : ℕ, m < 7 →
    (E5L.getD r []).getD m 0 = (E_rℤ 5 prime_five r).coeff m := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr m hm
    cases r with
    | zero =>
      rw [E5L_zero_ok ⟨m, hm⟩, E_rℤ_zero, PowerSeries.coeff_one]
    | succ r =>
      have hr1 : ((r + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hr1
      rw [E5L_newton_ok ⟨r, by omega⟩ ⟨m, hm⟩, E_rℤ_newton 5 prime_five (r + 1) (by omega) m]
      dsimp only
      rw [foldl_range_newton_eq (r + 1) fun j =>
        convL (E5L.getD (r + 1 - j) []) (P5L.getD j []) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      congr 1
      exact coeff_mul_eq_convL
        (fun i hi => ih (r + 1 - j) (by omega) (by omega) i (by omega))
        (fun i hi => P5L_eq j hj.1 (by omega) i (by omega))

private lemma JSeries_coeff_three : JSeries.coeff 3 = 0 := by
  classical
  simp only [JSeries, PowerSeries.coeff_mk]
  rw [if_neg]
  rintro ⟨_, r, hr⟩
  rcases r with _ | _ | r
  · simp at hr
  · simp at hr
  · nlinarith

private lemma JSeries_coeff_five : JSeries.coeff 5 = 0 := by
  classical
  simp only [JSeries, PowerSeries.coeff_mk]
  rw [if_neg]
  rintro ⟨_, r, hr⟩
  rcases r with _ | _ | _ | r
  · simp at hr
  · simp at hr
  · simp at hr
  · nlinarith

private lemma E3_mod2_eq :
    (E_rℤ 3 Nat.prime_three 0).map (Int.castRingHom (ZMod 2)) = 1 ∧
    (E_rℤ 3 Nat.prime_three 1).map (Int.castRingHom (ZMod 2)) = 0 ∧
    (E_rℤ 3 Nat.prime_three 2).map (Int.castRingHom (ZMod 2)) = 0 ∧
    (E_rℤ 3 Nat.prime_three 3).map (Int.castRingHom (ZMod 2)) = JSeries ∧
    (E_rℤ 3 Nat.prime_three 4).map (Int.castRingHom (ZMod 2)) = JSeries ^ 4 := by
  have hgen : ∀ r : ℕ, r ≤ 4 → ∀ Q : Polynomial (ZMod 2), Q.natDegree ≤ r →
      (∀ m : ℕ, m ≤ r → (((E3L.getD r []).getD m 0 : ℤ) : ZMod 2) =
        (Polynomial.aeval JSeries Q).coeff m) →
      (E_rℤ 3 Nat.prime_three r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval JSeries Q := by
    intro r hr Q hQdeg hm
    obtain ⟨A, hAdeg, hA⟩ := levelOne_mod2_mem_adjoin_J r
      (E_r 3 Nat.prime_three r) (E_rℤ 3 Nat.prime_three r) (E_r_qExpansion_eq 3 Nat.prime_three r)
    have hA' : (E_rℤ 3 Nat.prime_three r).map (Int.castRingHom (ZMod 2)) =
        Polynomial.aeval JSeries A := hA
    have hAQ : A = Q := by
      refine aeval_JSeries_eq_of_coeff_le hAdeg hQdeg fun m hmr => ?_
      have hc := congr_arg (fun s : PowerSeries (ZMod 2) => s.coeff m) hA'
      rw [PowerSeries.coeff_map, eq_intCast, ← E3L_eq r hr m (by omega)] at hc
      rw [← hc, hm m hmr]
    rw [hA', hAQ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [E_rℤ_zero, map_one]
  · simpa using hgen 1 (by omega) 0 (by simp) fun m hm => by
      simpa using E3L_mod2_ok 1 ⟨m, by omega⟩ hm
  · simpa using hgen 2 (by omega) 0 (by simp) fun m hm => by
      simpa using E3L_mod2_ok 2 ⟨m, by omega⟩ hm
  · simpa using hgen 3 (by omega) Polynomial.X (by simp) fun m hm => by
      have h := E3L_mod2_ok 3 ⟨m, by omega⟩ hm
      simp only [Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _
      · simpa [JSeries_coeff_zero] using h
      · simpa [JSeries_coeff_one] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 2)] using h
      · simpa [JSeries_coeff_three] using h
      · omega
  · have hres := hgen 4 (by omega) (Polynomial.X ^ 4) (by simp) fun m hm => by
      have h := E3L_mod2_ok 4 ⟨m, by omega⟩ hm
      simp only [map_pow, Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _ | _
      · simpa [pow_JSeries_coeff_lt 4 0] using h
      · simpa [pow_JSeries_coeff_lt 4 1] using h
      · simpa [pow_JSeries_coeff_lt 4 2] using h
      · simpa [pow_JSeries_coeff_lt 4 3] using h
      · simpa [pow_JSeries_coeff_self 4] using h
      · omega
    rwa [map_pow, Polynomial.aeval_X] at hres

private lemma E5_mod2_eq :
    (E_rℤ 5 prime_five 0).map (Int.castRingHom (ZMod 2)) = 1 ∧
    (E_rℤ 5 prime_five 1).map (Int.castRingHom (ZMod 2)) = 0 ∧
    (E_rℤ 5 prime_five 2).map (Int.castRingHom (ZMod 2)) = JSeries ^ 2 ∧
    (E_rℤ 5 prime_five 3).map (Int.castRingHom (ZMod 2)) = 0 ∧
    (E_rℤ 5 prime_five 4).map (Int.castRingHom (ZMod 2)) = JSeries ^ 4 ∧
    (E_rℤ 5 prime_five 5).map (Int.castRingHom (ZMod 2)) = JSeries ∧
    (E_rℤ 5 prime_five 6).map (Int.castRingHom (ZMod 2)) = JSeries ^ 6 := by
  have hgen : ∀ r : ℕ, r ≤ 6 → ∀ Q : Polynomial (ZMod 2), Q.natDegree ≤ r →
      (∀ m : ℕ, m ≤ r → (((E5L.getD r []).getD m 0 : ℤ) : ZMod 2) =
        (Polynomial.aeval JSeries Q).coeff m) →
      (E_rℤ 5 prime_five r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval JSeries Q := by
    intro r hr Q hQdeg hm
    obtain ⟨A, hAdeg, hA⟩ := levelOne_mod2_mem_adjoin_J r
      (E_r 5 prime_five r) (E_rℤ 5 prime_five r) (E_r_qExpansion_eq 5 prime_five r)
    have hA' : (E_rℤ 5 prime_five r).map (Int.castRingHom (ZMod 2)) =
        Polynomial.aeval JSeries A := hA
    have hAQ : A = Q := by
      refine aeval_JSeries_eq_of_coeff_le hAdeg hQdeg fun m hmr => ?_
      have hc := congr_arg (fun s : PowerSeries (ZMod 2) => s.coeff m) hA'
      rw [PowerSeries.coeff_map, eq_intCast, ← E5L_eq r hr m (by omega)] at hc
      rw [← hc, hm m hmr]
    rw [hA', hAQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [E_rℤ_zero, map_one]
  · simpa using hgen 1 (by omega) 0 (by simp) fun m hm => by
      simpa using E5L_mod2_ok 1 ⟨m, by omega⟩ hm
  · have hres := hgen 2 (by omega) (Polynomial.X ^ 2) (by simp) fun m hm => by
      have h := E5L_mod2_ok 2 ⟨m, by omega⟩ hm
      simp only [map_pow, Polynomial.aeval_X]
      rcases m with _ | _ | _ | _
      · simpa [pow_JSeries_coeff_lt 2 0] using h
      · simpa [pow_JSeries_coeff_lt 2 1] using h
      · simpa [pow_JSeries_coeff_self 2] using h
      · omega
    rwa [map_pow, Polynomial.aeval_X] at hres
  · simpa using hgen 3 (by omega) 0 (by simp) fun m hm => by
      simpa using E5L_mod2_ok 3 ⟨m, by omega⟩ hm
  · have hres := hgen 4 (by omega) (Polynomial.X ^ 4) (by simp) fun m hm => by
      have h := E5L_mod2_ok 4 ⟨m, by omega⟩ hm
      simp only [map_pow, Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _ | _
      · simpa [pow_JSeries_coeff_lt 4 0] using h
      · simpa [pow_JSeries_coeff_lt 4 1] using h
      · simpa [pow_JSeries_coeff_lt 4 2] using h
      · simpa [pow_JSeries_coeff_lt 4 3] using h
      · simpa [pow_JSeries_coeff_self 4] using h
      · omega
    rwa [map_pow, Polynomial.aeval_X] at hres
  · simpa using hgen 5 (by omega) Polynomial.X (by simp) fun m hm => by
      have h := E5L_mod2_ok 5 ⟨m, by omega⟩ hm
      simp only [Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _ | _ | _
      · simpa [JSeries_coeff_zero] using h
      · simpa [JSeries_coeff_one] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 2)] using h
      · simpa [JSeries_coeff_three] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 4)] using h
      · simpa [JSeries_coeff_five] using h
      · omega
  · have hres := hgen 6 (by omega) (Polynomial.X ^ 6) (by simp) fun m hm => by
      have h := E5L_mod2_ok 6 ⟨m, by omega⟩ hm
      simp only [map_pow, Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _ | _ | _ | _
      · simpa [pow_JSeries_coeff_lt 6 0] using h
      · simpa [pow_JSeries_coeff_lt 6 1] using h
      · simpa [pow_JSeries_coeff_lt 6 2] using h
      · simpa [pow_JSeries_coeff_lt 6 3] using h
      · simpa [pow_JSeries_coeff_lt 6 4] using h
      · simpa [pow_JSeries_coeff_lt 6 5] using h
      · simpa [pow_JSeries_coeff_self 6] using h
      · omega
    rwa [map_pow, Polynomial.aeval_X] at hres

private lemma T3_base_cases :
    Tp 3 (JSeries ^ 1) = 0 ∧ Tp 3 (JSeries ^ 2) = 0 ∧
    Tp 3 (JSeries ^ 3) = JSeries ∧ Tp 3 (JSeries ^ 4) = 0 := by
  have hgen : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ Q : Polynomial (ZMod 2), Q.natDegree ≤ k →
      (∀ m : ℕ, m ≤ k →
        ((((powDeltaL.getD k []).getD (m * 3) 0 +
          if 3 ∣ m then (3 : ℤ) ^ (12 * k - 1) * (powDeltaL.getD k []).getD (m / 3) 0 else 0 : ℤ) : ZMod 2)) =
          (Polynomial.aeval JSeries Q).coeff m) →
      Tp 3 (JSeries ^ k) = Polynomial.aeval JSeries Q := by
    intro k hk1 hk4 Q hQdeg hm
    obtain ⟨A, hAdeg, hA⟩ := Tp_JSeries_pow_mem_adjoin_J 3 Nat.prime_three (by decide) k hk1
    have hAQ : A = Q := by
      refine aeval_JSeries_eq_of_coeff_le hAdeg hQdeg fun m hmk => ?_
      have hc := congr_arg (fun s : PowerSeries (ZMod 2) => s.coeff m) hA
      rw [← hm m hmk, ← hc, ← PsumDivℤ_mod2_eq_Tp 3 Nat.prime_three (by decide) k hk1,
        PowerSeries.coeff_map, eq_intCast, PsumDivℤ, PowerSeries.coeff_mk,
        powDeltaL_eq k (by omega) (m * 3) (by omega)]
      push_cast
      congr 1
      split_ifs with hm3
      · rw [powDeltaL_eq k (by omega) (m / 3) (by omega)]
      · simp
    rw [hA, hAQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hgen 1 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T3_base_mod2_ok 0 ⟨m, by omega⟩ hm
  · simpa using hgen 2 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T3_base_mod2_ok 1 ⟨m, by omega⟩ hm
  · simpa using hgen 3 (by omega) (by omega) Polynomial.X (by simp) fun m hm => by
      have h := T3_base_mod2_ok 2 ⟨m, by omega⟩ hm
      simp only [Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _
      · simpa [JSeries_coeff_zero] using h
      · simpa [JSeries_coeff_one] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 2)] using h
      · simpa [JSeries_coeff_three] using h
      · omega
  · simpa using hgen 4 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T3_base_mod2_ok 3 ⟨m, by omega⟩ hm

private lemma T5_base_cases :
    Tp 5 (JSeries ^ 1) = 0 ∧ Tp 5 (JSeries ^ 2) = 0 ∧ Tp 5 (JSeries ^ 3) = 0 ∧
    Tp 5 (JSeries ^ 4) = 0 ∧ Tp 5 (JSeries ^ 5) = JSeries ∧ Tp 5 (JSeries ^ 6) = 0 := by
  have hgen : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ Q : Polynomial (ZMod 2), Q.natDegree ≤ k →
      (∀ m : ℕ, m ≤ k →
        ((((powDeltaL.getD k []).getD (m * 5) 0 +
          if 5 ∣ m then (5 : ℤ) ^ (12 * k - 1) * (powDeltaL.getD k []).getD (m / 5) 0 else 0 : ℤ) : ZMod 2)) =
          (Polynomial.aeval JSeries Q).coeff m) →
      Tp 5 (JSeries ^ k) = Polynomial.aeval JSeries Q := by
    intro k hk1 hk6 Q hQdeg hm
    obtain ⟨A, hAdeg, hA⟩ := Tp_JSeries_pow_mem_adjoin_J 5 prime_five (by decide) k hk1
    have hAQ : A = Q := by
      refine aeval_JSeries_eq_of_coeff_le hAdeg hQdeg fun m hmk => ?_
      have hc := congr_arg (fun s : PowerSeries (ZMod 2) => s.coeff m) hA
      rw [← hm m hmk, ← hc, ← PsumDivℤ_mod2_eq_Tp 5 prime_five (by decide) k hk1,
        PowerSeries.coeff_map, eq_intCast, PsumDivℤ, PowerSeries.coeff_mk,
        powDeltaL_eq k hk6 (m * 5) (by omega)]
      push_cast
      congr 1
      split_ifs with hm5
      · rw [powDeltaL_eq k hk6 (m / 5) (by omega)]
      · simp
    rw [hA, hAQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hgen 1 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T5_base_mod2_ok 0 ⟨m, by omega⟩ hm
  · simpa using hgen 2 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T5_base_mod2_ok 1 ⟨m, by omega⟩ hm
  · simpa using hgen 3 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T5_base_mod2_ok 2 ⟨m, by omega⟩ hm
  · simpa using hgen 4 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T5_base_mod2_ok 3 ⟨m, by omega⟩ hm
  · simpa using hgen 5 (by omega) (by omega) Polynomial.X (by simp) fun m hm => by
      have h := T5_base_mod2_ok 4 ⟨m, by omega⟩ hm
      simp only [Polynomial.aeval_X]
      rcases m with _ | _ | _ | _ | _ | _ | _
      · simpa [JSeries_coeff_zero] using h
      · simpa [JSeries_coeff_one] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 2)] using h
      · simpa [JSeries_coeff_three] using h
      · simpa [JSeries_even_coeff_eq_zero (by decide : Even 4)] using h
      · simpa [JSeries_coeff_five] using h
      · omega
  · simpa using hgen 6 (by omega) (by omega) 0 (by simp) fun m hm => by
      simpa using T5_base_mod2_ok 5 ⟨m, by omega⟩ hm

private lemma T3_rec (k : ℕ) (hk : 1 ≤ k) :
    Tp 3 (JSeries ^ (k + 4)) = JSeries * Tp 3 (JSeries ^ (k + 1)) + JSeries ^ 4 * Tp 3 (JSeries ^ k) := by
  have hv := Tp_vieta_mod2 3 Nat.prime_three (by decide) k hk
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hv
  rcases E3_mod2_eq with ⟨hE0, hE1, hE2, hE3, hE4⟩
  rw [hE0, hE1, hE2, hE3, hE4] at hv
  have hz : ∀ x y : PowerSeries (ZMod 2), x + y = 0 → x = y := by
    intro x y hxy
    have hx := congr_arg (· + y) hxy
    simp only [zero_add, add_assoc] at hx
    have hyy : y + y = 0 := by ext n; simp only [map_add, map_zero]; exact zmod2_add_self _
    rwa [hyy, add_zero] at hx
  apply hz
  simpa [show k + 3 + 1 - 0 = k + 4 by omega,
    show k + 3 + 1 - 3 = k + 1 by omega,
    show k + 3 + 1 - 4 = k by omega, add_assoc] using hv

private lemma T5_rec (k : ℕ) (hk : 1 ≤ k) :
    Tp 5 (JSeries ^ (k + 6)) =
      JSeries ^ 2 * Tp 5 (JSeries ^ (k + 4)) + JSeries ^ 4 * Tp 5 (JSeries ^ (k + 2)) +
      JSeries * Tp 5 (JSeries ^ (k + 1)) + JSeries ^ 6 * Tp 5 (JSeries ^ k) := by
  have hv := Tp_vieta_mod2 5 prime_five (by decide) k hk
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hv
  rcases E5_mod2_eq with ⟨hE0, hE1, hE2, hE3, hE4, hE5, hE6⟩
  rw [hE0, hE1, hE2, hE3, hE4, hE5, hE6] at hv
  have hz : ∀ x y : PowerSeries (ZMod 2), x + y = 0 → x = y := by
    intro x y hxy
    have hx := congr_arg (· + y) hxy
    simp only [zero_add, add_assoc] at hx
    have hyy : y + y = 0 := by ext n; simp only [map_add, map_zero]; exact zmod2_add_self _
    rwa [hyy, add_zero] at hx
  apply hz
  simpa [show k + 5 + 1 - 0 = k + 6 by omega,
    show k + 5 + 1 - 2 = k + 4 by omega,
    show k + 5 + 1 - 4 = k + 2 by omega,
    show k + 5 + 1 - 5 = k + 1 by omega,
    show k + 5 + 1 - 6 = k by omega, add_assoc] using hv

/- ## Part D: Explicit Binomial / Lucas Polynomials t3Poly and t5Poly -/

private lemma poly_zmod2_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact zmod2_add_self _

private noncomputable def t3Poly (k : ℕ) : Polynomial (ZMod 2) :=
  ∑ n ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
    if 3 + 3 * n + i = k then ((n.choose i : ℕ) : ZMod 2) • Polynomial.X ^ (1 + n + 3 * i) else 0

private lemma t3Poly_eq_of_le (k N : ℕ) (h : k ≤ N) :
    t3Poly k = ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
      if 3 + 3 * n + i = k then ((n.choose i : ℕ) : ZMod 2) • Polynomial.X ^ (1 + n + 3 * i) else 0 := by
  have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  rw [t3Poly, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_subset hsub fun i _ hi => ?_
    simp only [Finset.mem_range] at hi
    split_ifs with heq
    · exfalso; omega
    · rfl
  · intro n _ hn
    simp only [Finset.mem_range] at hn
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with heq
    · exfalso; omega
    · rfl

private lemma t3Poly_rec (k : ℕ) (hk : 1 ≤ k) :
    t3Poly (k + 4) = Polynomial.X * t3Poly (k + 1) + Polynomial.X ^ 4 * t3Poly k := by
  rw [t3Poly_eq_of_le (k + 4) (k + 5) (by omega),
    t3Poly_eq_of_le (k + 1) (k + 5) (by omega),
    t3Poly_eq_of_le k (k + 5) (by omega),
    Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' _ (k + 5)]
  have hn0 : (∑ i ∈ Finset.range (k + 6),
      if 3 + 3 * 0 + i = k + 4 then
        ((Nat.choose 0 i : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + 0 + 3 * i)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with heq
    · have hi : 2 ≤ i := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i), Nat.cast_zero, zero_smul]
    · rfl
  rw [hn0, add_zero]
  have hdropL : ∀ (P : ℕ → Polynomial (ZMod 2)),
      (∑ m ∈ Finset.range (k + 5), P m) + P (k + 5) = ∑ m ∈ Finset.range (k + 6), P m := by
    intro P; exact (Finset.sum_range_succ P (k + 5)).symm
  have h1top : (Polynomial.X : Polynomial (ZMod 2)) * (∑ i ∈ Finset.range (k + 6),
      if 3 + 3 * (k + 5) + i = k + 1 then
        (((k + 5).choose i : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + (k + 5) + 3 * i) else 0) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by split_ifs <;> [omega; simp]
  have h0top : (Polynomial.X : Polynomial (ZMod 2)) ^ 4 * (∑ j ∈ Finset.range (k + 6),
      if 3 + 3 * (k + 5) + j = k then
        (((k + 5).choose j : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + (k + 5) + 3 * j) else 0) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by split_ifs <;> [omega; simp]
  rw [← hdropL (fun m => Polynomial.X * ∑ i ∈ Finset.range (k + 6), _), h1top, add_zero]
  rw [← hdropL (fun m => Polynomial.X ^ 4 * ∑ j ∈ Finset.range (k + 6), _), h0top, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' _ (k + 5)]
  have hstep : (∑ j ∈ Finset.range (k + 5),
      if 3 + 3 * (m + 1) + (j + 1) = k + 4 then
        ((Nat.choose (m + 1) (j + 1) : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + (m + 1) + 3 * (j + 1)) else 0) =
      (∑ j ∈ Finset.range (k + 5),
        Polynomial.X * (if 3 + 3 * m + (j + 1) = k + 1 then
          ((Nat.choose m (j + 1) : ℕ) : ZMod 2) • Polynomial.X ^ (1 + m + 3 * (j + 1)) else 0)) +
      (∑ j ∈ Finset.range (k + 5),
        Polynomial.X ^ 4 * (if 3 + 3 * m + j = k then
          ((Nat.choose m j : ℕ) : ZMod 2) • Polynomial.X ^ (1 + m + 3 * j) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ m j, add_comm (m.choose j), Nat.cast_add, add_smul]
    by_cases hcond : 3 + 3 * m + j = k
    · have h1 : 3 + 3 * (m + 1) + (j + 1) = k + 4 := by omega
      have h2 : 3 + 3 * m + (j + 1) = k + 1 := by omega
      rw [if_pos h1, if_pos h2, if_pos hcond, mul_smul_comm, mul_smul_comm, ← pow_succ', ← pow_add,
        show (1 + m + 3 * (j + 1)) + 1 = 1 + (m + 1) + 3 * (j + 1) by omega,
        show 4 + (1 + m + 3 * j) = 1 + (m + 1) + 3 * (j + 1) by omega]
    · have h1 : ¬ (3 + 3 * (m + 1) + (j + 1) = k + 4) := by omega
      have h2 : ¬ (3 + 3 * m + (j + 1) = k + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg hcond, mul_zero, mul_zero, add_zero]
  rw [hstep]
  have hi0 : (if 3 + 3 * (m + 1) + 0 = k + 4 then
      ((Nat.choose (m + 1) 0 : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + (m + 1) + 3 * 0) else 0) =
      (Polynomial.X : Polynomial (ZMod 2)) * (if 3 + 3 * m + 0 = k + 1 then
        ((Nat.choose m 0 : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * 0) else 0) := by
    by_cases hcond : 3 + 3 * m + 0 = k + 1
    · have h1 : 3 + 3 * (m + 1) + 0 = k + 4 := by omega
      rw [if_pos h1, if_pos hcond, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one,
        one_smul, one_smul, show 1 + (m + 1) + 3 * 0 = (1 + m + 3 * 0) + 1 by omega, pow_succ']
      simp only [mul_zero, add_zero]
    · have h1 : ¬ (3 + 3 * (m + 1) + 0 = k + 4) := by omega
      rw [if_neg h1, if_neg hcond, mul_zero]
  rw [hi0]
  have hsplit1 : (∑ i ∈ Finset.range (k + 6),
      (Polynomial.X : Polynomial (ZMod 2)) * if 3 + 3 * m + i = k + 1 then
        (↑(m.choose i) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * i) else 0) =
      (∑ j ∈ Finset.range (k + 5),
        (Polynomial.X : Polynomial (ZMod 2)) * if 3 + 3 * m + (j + 1) = k + 1 then
          (↑(m.choose (j + 1)) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * (j + 1)) else 0) +
      (Polynomial.X : Polynomial (ZMod 2)) * if 3 + 3 * m + 0 = k + 1 then
        (↑(m.choose 0) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * 0) else 0 :=
    Finset.sum_range_succ' _ (k + 5)
  have hsplit0 : (∑ j ∈ Finset.range (k + 6),
      (Polynomial.X : Polynomial (ZMod 2)) ^ 4 * if 3 + 3 * m + j = k then
        (↑(m.choose j) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * j) else 0) =
      (∑ j ∈ Finset.range (k + 5),
        (Polynomial.X : Polynomial (ZMod 2)) ^ 4 * if 3 + 3 * m + j = k then
          (↑(m.choose j) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * j) else 0) +
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 4 * if 3 + 3 * m + (k + 5) = k then
        (↑(m.choose (k + 5)) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * (k + 5)) else 0) :=
    Finset.sum_range_succ _ (k + 5)
  have hjlast : ((Polynomial.X : Polynomial (ZMod 2)) ^ 4 * if 3 + 3 * m + (k + 5) = k then
      (↑(m.choose (k + 5)) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + m + 3 * (k + 5)) else 0) = 0 := by
    rw [if_neg (by omega), mul_zero]
  rw [hsplit1, hsplit0, hjlast, add_zero]
  abel

private lemma t3Poly_base :
    t3Poly 1 = 0 ∧ t3Poly 2 = 0 ∧ t3Poly 3 = Polynomial.X ∧ t3Poly 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega)]
  · refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega)]
  · rw [t3Poly, Finset.sum_range_succ']
    have hgt : (∑ m ∈ Finset.range 3, ∑ i ∈ Finset.range 4,
        if 3 + 3 * (m + 1) + i = 3 then
          ((Nat.choose (m + 1) i : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + (m + 1) + 3 * i)
        else 0) = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
    rw [hgt, zero_add, Finset.sum_range_succ']
    have higt : (∑ j ∈ Finset.range 3,
        if 3 + 3 * 0 + (j + 1) = 3 then
          ((Nat.choose 0 (j + 1) : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + 0 + 3 * (j + 1))
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
    rw [higt, zero_add]
    simp
  · rw [t3Poly]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun i _ => ?_
    split_ifs with heq
    · have hn0 : n = 0 ∧ i = 1 := by omega
      rw [hn0.1, hn0.2, Nat.choose_eq_zero_of_lt (by omega : 0 < 1), Nat.cast_zero, zero_smul]
    · rfl

private lemma Tp3_eq_t3Poly : ∀ k : ℕ, 1 ≤ k →
    Tp 3 (JSeries ^ k) = Polynomial.aeval JSeries (t3Poly k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases T3_base_cases with ⟨h1, h2, h3, h4⟩
    rcases t3Poly_base with ⟨p1, p2, p3, p4⟩
    rcases k with _ | _ | _ | _ | _ | k
    · omega
    · rw [h1, p1, map_zero]
    · rw [h2, p2, map_zero]
    · rw [h3, p3, Polynomial.aeval_X]
    · rw [h4, p4, map_zero]
    · have hk' : 1 ≤ k + 1 := by omega
      rw [show k + 1 + 1 + 1 + 1 + 1 = (k + 1) + 4 by omega]
      rw [T3_rec (k + 1) hk', t3Poly_rec (k + 1) hk', map_add, map_mul, map_mul, map_pow,
        Polynomial.aeval_X, ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) hk']

private noncomputable def q5 (d k : ℕ) : Polynomial (ZMod 2) :=
  if 2 ∣ k then (((d + k / 2).choose (k / 2) : ℕ) : ZMod 2) • Polynomial.X ^ k else 0

private noncomputable def q5Shift (d B k : ℕ) : Polynomial (ZMod 2) :=
  if B ≤ k then q5 d (k - B) else 0

private noncomputable def L5 (f : ℕ → Polynomial (ZMod 2)) (k : ℕ) : Polynomial (ZMod 2) :=
  f (k + 2) + Polynomial.X ^ 2 * f k

private lemma L5_q5_succ (d k : ℕ) : L5 (q5 (d + 1)) k = q5 d (k + 2) := by
  rw [L5, q5, q5, q5]
  by_cases hk : 2 ∣ k
  · obtain ⟨s, rfl⟩ := hk
    have hk2 : 2 ∣ 2 * s + 2 := ⟨s + 1, by ring⟩
    rw [if_pos hk2, if_pos ⟨s, rfl⟩, if_pos hk2]
    rw [show (2 * s + 2) / 2 = s + 1 by omega, show (2 * s) / 2 = s by omega]
    rw [show d + 1 + (s + 1) = (d + s + 1) + 1 by omega, Nat.choose_succ_succ (d + s + 1) s,
      Nat.cast_add, add_smul, mul_smul_comm, ← pow_add, show 2 + 2 * s = 2 * s + 2 by ring,
      show d + 1 + s = d + s + 1 by ring]
    have hadd : ∀ a b : Polynomial (ZMod 2), b + a + b = a := fun a b => by
      rw [add_comm b a, add_assoc, poly_zmod2_add_self, add_zero]
    rw [hadd, show d + s + 1 = d + (s + 1) by omega]
  · have hk2 : ¬ 2 ∣ k + 2 := by omega
    rw [if_neg hk2, if_neg hk, if_neg hk2, mul_zero, add_zero]

private lemma L5_q5_zero (k : ℕ) : L5 (q5 0) k = 0 := by
  rw [L5, q5, q5]
  by_cases hk : 2 ∣ k
  · have hk2 : 2 ∣ k + 2 := by omega
    rw [if_pos hk2, if_pos hk, zero_add, zero_add, Nat.choose_self, Nat.choose_self,
      Nat.cast_one, one_smul, one_smul, ← pow_add, show 2 + k = k + 2 by ring, poly_zmod2_add_self]
  · have hk2 : ¬ 2 ∣ k + 2 := by omega
    rw [if_neg hk2, if_neg hk, mul_zero, add_zero]

private lemma L5_q5Shift_succ (d B k : ℕ) :
    L5 (q5Shift (d + 1) B) k = q5Shift d B (k + 2) := by
  rw [L5, q5Shift, q5Shift, q5Shift]
  by_cases h1 : B ≤ k + 2
  · rw [if_pos h1, if_pos h1]
    by_cases h0 : B ≤ k
    · rw [if_pos h0, show k + 2 - B = (k - B) + 2 by omega]
      exact L5_q5_succ d (k - B)
    · rw [if_neg h0, mul_zero, add_zero]
      have hdiff : k + 2 - B = 0 ∨ k + 2 - B = 1 := by omega
      rcases hdiff with hd | hd
      · rw [hd, q5, q5, if_pos (by decide : 2 ∣ 0)]
        simp
      · simp only [hd, q5, if_neg (by decide : ¬ 2 ∣ 1)]
  · have h0 : ¬ B ≤ k := by omega
    rw [if_neg h1, if_neg h0, if_neg h1, mul_zero, add_zero]

private lemma L5_q5Shift_zero (B k : ℕ) :
    L5 (q5Shift 0 B) k = if k + 2 = B then 1 else 0 := by
  rw [L5, q5Shift, q5Shift]
  by_cases h1 : B ≤ k + 2
  · rw [if_pos h1]
    by_cases h0 : B ≤ k
    · rw [if_pos h0, if_neg (by omega), show k + 2 - B = (k - B) + 2 by omega]
      exact L5_q5_zero (k - B)
    · rw [if_neg h0, mul_zero, add_zero]
      by_cases heq : k + 2 = B
      · rw [if_pos heq, heq, Nat.sub_self, q5, if_pos (by decide : 2 ∣ 0)]
        simp
      · rw [if_neg heq, show k + 2 - B = 1 by omega, q5, if_neg (by decide : ¬ 2 ∣ 1)]
  · have h0 : ¬ B ≤ k := by omega
    rw [if_neg h1, if_neg h0, if_neg (by omega), mul_zero, add_zero]

private lemma L5_sq (f : ℕ → Polynomial (ZMod 2)) (k : ℕ) :
    L5 (L5 f) k = f (k + 4) + Polynomial.X ^ 4 * f k := by
  simp only [L5, mul_add]
  have hx : Polynomial.X ^ 2 * f (k + 2) + Polynomial.X ^ 2 * f (k + 2) = 0 := poly_zmod2_add_self _
  rw [show Polynomial.X ^ 2 * (Polynomial.X ^ 2 * f k) = Polynomial.X ^ 4 * f k by ring]
  calc
    f (k + 2 + 2) + Polynomial.X ^ 2 * f (k + 2) + (Polynomial.X ^ 2 * f (k + 2) + Polynomial.X ^ 4 * f k)
        = f (k + 4) + (Polynomial.X ^ 2 * f (k + 2) + Polynomial.X ^ 2 * f (k + 2)) + Polynomial.X ^ 4 * f k := by
          rw [show k + 2 + 2 = k + 4 by ring]; ring
    _ = f (k + 4) + Polynomial.X ^ 4 * f k := by rw [hx, add_zero]

private lemma L5_cube (f : ℕ → Polynomial (ZMod 2)) (k : ℕ) :
    L5 (L5 (L5 f)) k =
      f (k + 6) + Polynomial.X ^ 2 * f (k + 4) + Polynomial.X ^ 4 * f (k + 2) + Polynomial.X ^ 6 * f k := by
  rw [L5, L5_sq f (k + 2), L5_sq f k, show k + 2 + 4 = k + 6 by ring]
  ring

private lemma L5_cube_q5Shift_add3 (d B k : ℕ) :
    L5 (L5 (L5 (q5Shift (d + 3) B))) k = q5Shift d B (k + 6) := by
  have h1 : L5 (q5Shift (d + 3) B) = q5Shift (d + 2) B ∘ (· + 2) := by
    funext j; exact L5_q5Shift_succ (d + 2) B j
  have hcomp : ∀ (g : ℕ → Polynomial (ZMod 2)) j, L5 (g ∘ (· + 2)) j = (L5 g) (j + 2) := by
    intro g j; simp [L5, Function.comp_apply]
  calc
    L5 (L5 (L5 (q5Shift (d + 3) B))) k
        = L5 (L5 (q5Shift (d + 2) B ∘ (· + 2))) k := by rw [h1]
    _ = L5 (fun j => L5 (q5Shift (d + 2) B) (j + 2)) k := rfl
    _ = L5 (fun j => q5Shift (d + 1) B (j + 4)) k := by
        congr 1; funext j; exact L5_q5Shift_succ (d + 1) B (j + 2)
    _ = L5 (q5Shift (d + 1) B) (k + 4) := by
        simp [L5]
    _ = q5Shift d B (k + 6) := L5_q5Shift_succ d B (k + 4)

private lemma L5_cube_q5Shift_two (B k : ℕ) :
    L5 (L5 (L5 (q5Shift 2 B))) k = if k + 6 = B then 1 else 0 := by
  have h1 : L5 (q5Shift 2 B) = q5Shift 1 B ∘ (· + 2) := by
    funext j; exact L5_q5Shift_succ 1 B j
  calc
    L5 (L5 (L5 (q5Shift 2 B))) k
        = L5 (L5 (q5Shift 1 B ∘ (· + 2))) k := by rw [h1]
    _ = L5 (fun j => L5 (q5Shift 1 B) (j + 2)) k := rfl
    _ = L5 (fun j => q5Shift 0 B (j + 4)) k := by
        congr 1; funext j; exact L5_q5Shift_succ 0 B (j + 2)
    _ = L5 (q5Shift 0 B) (k + 4) := by simp [L5]
    _ = if k + 6 = B then 1 else 0 := by
        rw [L5_q5Shift_zero B (k + 4), show k + 4 + 2 = k + 6 by ring]

private noncomputable def t5Term (n k : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ (n + 1) * q5Shift (3 * n + 2) (5 * (n + 1)) k

private noncomputable def t5Poly (k : ℕ) : Polynomial (ZMod 2) :=
  ∑ n ∈ Finset.range (k + 1), t5Term n k

private lemma t5Poly_eq_of_le (k N : ℕ) (h : k ≤ N) :
    t5Poly k = ∑ n ∈ Finset.range (N + 1), t5Term n k := by
  rw [t5Poly, Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1))]
  intro n _ hn
  simp only [Finset.mem_range] at hn
  simp [t5Term, q5Shift, if_neg (by omega : ¬ 5 * (n + 1) ≤ k)]

private lemma L5_mul_const (c : Polynomial (ZMod 2)) (f : ℕ → Polynomial (ZMod 2)) (k : ℕ) :
    L5 (fun j => c * f j) k = c * L5 f k := by
  simp only [L5]
  ring

private lemma L5_cube_mul_const (c : Polynomial (ZMod 2)) (f : ℕ → Polynomial (ZMod 2)) (k : ℕ) :
    L5 (L5 (L5 (fun j => c * f j))) k = c * L5 (L5 (L5 f)) k := by
  have h1 : L5 (fun j => c * f j) = fun j => c * L5 f j := by funext j; exact L5_mul_const c f j
  have h2 : L5 (fun j => c * L5 f j) = fun j => c * L5 (L5 f) j := by funext j; exact L5_mul_const c _ j
  rw [h1, h2]
  exact L5_mul_const c (L5 (L5 f)) k

private lemma q5Shift_add_five (d B k : ℕ) :
    q5Shift d (B + 5) (k + 5) = q5Shift d B k := by
  simp only [q5Shift]
  by_cases h : B ≤ k
  · rw [if_pos (by omega), if_pos h, show k + 5 - (B + 5) = k - B by omega]
  · rw [if_neg (by omega), if_neg h]

private lemma t5Poly_rec (k : ℕ) (hk : 1 ≤ k) :
    t5Poly (k + 6) =
      Polynomial.X ^ 2 * t5Poly (k + 4) + Polynomial.X ^ 4 * t5Poly (k + 2) +
        Polynomial.X * t5Poly (k + 1) + Polynomial.X ^ 6 * t5Poly k := by
  have hz : ∀ a b : Polynomial (ZMod 2), a + b = 0 → a = b := by
    intro a b hab
    have h := congr_arg (· + b) hab
    rwa [zero_add, add_assoc, poly_zmod2_add_self, add_zero] at h
  apply hz
  rw [t5Poly_eq_of_le (k + 6) (k + 6) le_rfl,
    t5Poly_eq_of_le (k + 4) (k + 6) (by omega),
    t5Poly_eq_of_le (k + 2) (k + 6) (by omega),
    t5Poly_eq_of_le (k + 1) (k + 6) (by omega),
    t5Poly_eq_of_le k (k + 6) (by omega),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hsum_L5 : (∑ n ∈ Finset.range (k + 7), L5 (L5 (L5 (t5Term n))) k) =
      ∑ n ∈ Finset.range (k + 7),
        (t5Term n (k + 6) + Polynomial.X ^ 2 * t5Term n (k + 4) +
          Polynomial.X ^ 4 * t5Term n (k + 2) + Polynomial.X ^ 6 * t5Term n k) := by
    refine Finset.sum_congr rfl fun n _ => L5_cube (t5Term n) k
  have hLHS : (∑ n ∈ Finset.range (k + 7), L5 (L5 (L5 (t5Term n))) k) =
      ∑ n ∈ Finset.range (k + 7), Polynomial.X * t5Term n (k + 1) := by
    have ht5 : ∀ n, t5Term n = fun j => Polynomial.X ^ (n + 1) * q5Shift (3 * n + 2) (5 * (n + 1)) j :=
      fun _ => rfl
    rw [Finset.sum_range_succ' _ (k + 6)]
    have hn0 : L5 (L5 (L5 (t5Term 0))) k = 0 := by
      rw [ht5 0, L5_cube_mul_const, L5_cube_q5Shift_two 5 k, if_neg (by omega), mul_zero]
    rw [hn0, add_zero]
    have hdrop : (∑ m ∈ Finset.range (k + 6), Polynomial.X * t5Term m (k + 1)) +
        Polynomial.X * t5Term (k + 6) (k + 1) =
        ∑ n ∈ Finset.range (k + 7), Polynomial.X * t5Term n (k + 1) :=
      (Finset.sum_range_succ (fun m => Polynomial.X * t5Term m (k + 1)) (k + 6)).symm
    have htop : Polynomial.X * t5Term (k + 6) (k + 1) = 0 := by
      simp [t5Term, q5Shift, if_neg (by omega : ¬ 5 * (k + 6 + 1) ≤ k + 1)]
    rw [← hdrop, htop, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ht5 (m + 1), L5_cube_mul_const, show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega,
      L5_cube_q5Shift_add3 (3 * m + 2) (5 * (m + 1 + 1)) k,
      show 5 * (m + 1 + 1) = 5 * (m + 1) + 5 by ring,
      show k + 6 = (k + 1) + 5 by ring,
      q5Shift_add_five]
    rw [ht5 m, show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one, mul_assoc]
  have hcomb : (∑ n ∈ Finset.range (k + 7), t5Term n (k + 6)) +
      ((∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 2 * t5Term n (k + 4)) +
       (∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 4 * t5Term n (k + 2)) +
       (∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 6 * t5Term n k)) =
      ∑ n ∈ Finset.range (k + 7), Polynomial.X * t5Term n (k + 1) := by
    calc
      (∑ n ∈ Finset.range (k + 7), t5Term n (k + 6)) +
          ((∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 2 * t5Term n (k + 4)) +
           (∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 4 * t5Term n (k + 2)) +
           (∑ n ∈ Finset.range (k + 7), Polynomial.X ^ 6 * t5Term n k))
          = ∑ n ∈ Finset.range (k + 7),
              (t5Term n (k + 6) + Polynomial.X ^ 2 * t5Term n (k + 4) +
                Polynomial.X ^ 4 * t5Term n (k + 2) + Polynomial.X ^ 6 * t5Term n k) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            abel
      _ = ∑ n ∈ Finset.range (k + 7), L5 (L5 (L5 (t5Term n))) k := hsum_L5.symm
      _ = ∑ n ∈ Finset.range (k + 7), Polynomial.X * t5Term n (k + 1) := hLHS
  have hr7 : k + 6 + 1 = k + 7 := by omega
  have hrearr : ∀ A B C D E : Polynomial (ZMod 2),
      A + (B + C + D + E) = (A + (B + C + E)) + D := fun _ _ _ _ _ => by abel
  rw [hr7, hrearr, hcomb, poly_zmod2_add_self]

private lemma t5Poly_base :
    t5Poly 1 = 0 ∧ t5Poly 2 = 0 ∧ t5Poly 3 = 0 ∧
    t5Poly 4 = 0 ∧ t5Poly 5 = Polynomial.X ∧ t5Poly 6 = 0 := by
  have hzero : ∀ k : ℕ, k ≤ 4 → t5Poly k = 0 := fun k hk => by
    refine Finset.sum_eq_zero fun n _ => ?_
    simp [t5Term, q5Shift, if_neg (by omega : ¬ 5 * (n + 1) ≤ k)]
  refine ⟨hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega), hzero 4 (by omega), ?_, ?_⟩
  · rw [t5Poly, Finset.sum_range_succ']
    have hgt : (∑ m ∈ Finset.range 5, t5Term (m + 1) 5) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        have hlt : ¬ 5 * (m + 1 + 1) ≤ 5 := by omega
        simp [t5Term, q5Shift, hlt]
    rw [hgt, zero_add]
    simp [t5Term, q5Shift, q5]
  · refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [t5Term, q5Shift, q5]
    · simp [t5Term, q5Shift, if_neg (by omega : ¬ 5 * (n + 1) ≤ 6)]

private lemma Tp5_eq_t5Poly : ∀ k : ℕ, 1 ≤ k →
    Tp 5 (JSeries ^ k) = Polynomial.aeval JSeries (t5Poly k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases T5_base_cases with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases t5Poly_base with ⟨p1, p2, p3, p4, p5, p6⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · omega
    · rw [h1, p1, map_zero]
    · rw [h2, p2, map_zero]
    · rw [h3, p3, map_zero]
    · rw [h4, p4, map_zero]
    · rw [h5, p5, Polynomial.aeval_X]
    · rw [h6, p6, map_zero]
    · have hk' : 1 ≤ k + 1 := by omega
      rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 = (k + 1) + 6 by omega]
      rw [T5_rec (k + 1) hk', t5Poly_rec (k + 1) hk', map_add, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, Polynomial.aeval_X,
        ih (k + 5) (by omega) (by omega),
        ih (k + 3) (by omega) (by omega),
        ih (k + 2) (by omega) (by omega),
        ih (k + 1) (by omega) hk']

private lemma land_div_two (a b : ℕ) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  rw [← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1,
    ← Nat.shiftRight_eq_div_pow (a &&& b) 1, Nat.shiftRight_and_distrib]

private lemma land_mod_two (a b : ℕ) : (a &&& b) % 2 = a % 2 &&& b % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have htb : ∀ z : ℕ, (z % 2).testBit (k + 1) = false := fun z =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt z (by decide))
        (Nat.le_self_pow (Nat.succ_ne_zero k) 2))
    simp only [Nat.testBit_and, htb]
    rfl

private lemma choose_add_zmod2 :
    ∀ n a b : ℕ, a + b = n → (((a + b).choose b : ℕ) : ZMod 2) = if (a &&& b) = 0 then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    subst hab
    by_cases hzero : a + b = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + b) (k := b) (p := 2)
      have hdiv_sum : a / 2 + b / 2 ≤ a + b := by omega
      have hdiv_lt : a / 2 + b / 2 < a + b := by omega
      by_cases hboth : a % 2 = 1 ∧ b % 2 = 1
      · have hm1 : (a + b) % 2 = 0 := by omega
        have hc0 : ((a + b) % 2).choose (b % 2) = 0 := by
          rw [hm1, hboth.2]; decide
        rw [hc0, zero_mul] at hmod
        have hdiv2 : 2 ∣ (a + b).choose b := Nat.dvd_of_mod_eq_zero hmod
        have hz0 : (((a + b).choose b : ℕ) : ZMod 2) = 0 := by
          obtain ⟨q, hq⟩ := hdiv2
          rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        have hland1 : (a &&& b) % 2 = 1 := by
          rw [land_mod_two, hboth.1, hboth.2]; decide
        have hland_ne : (a &&& b) ≠ 0 := by omega
        rw [hz0, if_neg hland_ne]
      · have hsum_lt2 : a % 2 + b % 2 ≤ 1 := by omega
        have hm_sum : (a + b) % 2 = a % 2 + b % 2 := by omega
        have hd_sum : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hcm1 : ((a + b) % 2).choose (b % 2) = 1 := by
          rw [hm_sum]
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;> simp_all
        rw [hcm1, one_mul, hd_sum] at hmod
        have hzeq : (((a + b).choose b : ℕ) : ZMod 2) = (((a / 2 + b / 2).choose (b / 2) : ℕ) : ZMod 2) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod
        have hland_m : (a &&& b) % 2 = 0 := by
          rw [land_mod_two]
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;> simp_all
        have hland_iff : (a &&& b) = 0 ↔ ((a / 2) &&& (b / 2)) = 0 := by
          rw [← land_div_two]
          omega
        rw [hzeq, ih (a / 2 + b / 2) hdiv_lt (a / 2) (b / 2) rfl]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (hland_iff.mpr h1)
        · exfalso; exact h1 (hland_iff.mp h2)
        · rfl

private lemma choose_add_zmod2' (a b : ℕ) :
    (((a + b).choose b : ℕ) : ZMod 2) = if (a &&& b) = 0 then 1 else 0 :=
  choose_add_zmod2 (a + b) a b rfl

private lemma t3Poly_odd (x : ℕ) :
    t3Poly (2 * x + 1) =
      ∑ v ∈ Finset.range (x + 1), ∑ i ∈ Finset.range (x + 1),
        if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
          Polynomial.X ^ (2 * (2 * i + v) + 1)
        else 0 := by
  rw [t3Poly_eq_of_le (2 * x + 1) (2 * x + 1) le_rfl]
  rw [Finset.sum_comm]
  have hreidx : (∑ i ∈ Finset.range (2 * x + 2), ∑ n ∈ Finset.range (2 * x + 2),
      if 3 + 3 * n + i = 2 * x + 1 then
        ((n.choose i : ℕ) : ZMod 2) • (Polynomial.X : Polynomial (ZMod 2)) ^ (1 + n + 3 * i) else 0) =
      ∑ i ∈ Finset.range (x + 1), ∑ v ∈ Finset.range (x + 1),
        if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
          Polynomial.X ^ (2 * (2 * i + v) + 1) else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : x + 1 ≤ 2 * x + 2))
      (fun i _ hi => Finset.sum_eq_zero fun n _ => by
        simp only [Finset.mem_range] at hi
        split_ifs with heq
        · by_cases hni : i ≤ n
          · omega
          · rw [Nat.choose_eq_zero_of_lt (by omega : n < i), Nat.cast_zero, zero_smul]
        · rfl)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    let f₁ : ℕ → Polynomial (ZMod 2) := fun n =>
      if 3 + 3 * n + i = 2 * x + 1 then
        ((n.choose i : ℕ) : ZMod 2) • Polynomial.X ^ (1 + n + 3 * i) else 0
    let f₂ : ℕ → Polynomial (ZMod 2) := fun v =>
      if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
        Polynomial.X ^ (2 * (2 * i + v) + 1) else 0
    have hs1 : (∑ n ∈ Finset.range (2 * x + 2), f₁ n) =
        ∑ n ∈ (Finset.range (2 * x + 2)).filter (fun n => 3 + 3 * n + i = 2 * x + 1 ∧ i ≤ n), f₁ n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * x + 2))
        (fun n => 3 + 3 * n + i = 2 * x + 1 ∧ i ≤ n) f₁]
      have h0 : (∑ n ∈ (Finset.range (2 * x + 2)).filter
          (fun n => ¬ (3 + 3 * n + i = 2 * x + 1 ∧ i ≤ n)), f₁ n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        simp only [Finset.mem_filter, not_and_or, not_le] at hn
        dsimp only [f₁]
        split_ifs with heq
        · rcases hn.2 with hne | hlt
          · exact absurd heq hne
          · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
        · rfl
      rw [h0, add_zero]
    have hs2 : (∑ v ∈ Finset.range (x + 1), f₂ v) =
        ∑ v ∈ (Finset.range (x + 1)).filter (fun v => 1 + 2 * i + 3 * v = x), f₂ v := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (x + 1))
        (fun v => 1 + 2 * i + 3 * v = x) f₂]
      have h0 : (∑ v ∈ (Finset.range (x + 1)).filter (fun v => ¬ 1 + 2 * i + 3 * v = x), f₂ v) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have hne := (Finset.mem_filter.mp hv).2
          dsimp only [f₂]; rw [if_neg (fun h => hne h.2)]
      rw [h0, add_zero]
    rw [hs1, hs2]
    refine Finset.sum_bij (fun n _ => (n - i) / 2) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨i + 2 * v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      have hveq : 1 + 2 * i + 3 * ((n - i) / 2) = x := by omega
      have hch : n = 2 * ((n - i) / 2) + i := by omega
      have hch_eq : n.choose i = (2 * ((n - i) / 2) + i).choose i :=
        congr_arg (·.choose i) hch
      dsimp only [f₁, f₂]
      rw [if_pos hn.2.1, hch_eq, choose_add_zmod2' (2 * ((n - i) / 2)) i, Nat.land_comm]
      by_cases hband : (i &&& (2 * ((n - i) / 2))) = 0
      · rw [if_pos hband, if_pos ⟨hband, hveq⟩, one_smul]
        congr 1; omega
      · rw [if_neg hband, if_neg (fun h => hband h.1), zero_smul]
  exact hreidx.trans Finset.sum_comm

private lemma t5Poly_odd (x : ℕ) :
    t5Poly (2 * x + 1) =
      ∑ m ∈ Finset.range (x + 1),
        if 5 * m + 2 ≤ x ∧ ((x - 5 * m - 2) &&& (6 * m + 2)) = 0 then
          Polynomial.X ^ (2 * (x - 4 * m - 2) + 1)
        else 0 := by
  rw [t5Poly_eq_of_le (2 * x + 1) (2 * x + 1) le_rfl]
  let g₁ : ℕ → Polynomial (ZMod 2) := fun n => t5Term n (2 * x + 1)
  let g₂ : ℕ → Polynomial (ZMod 2) := fun m =>
    if 5 * m + 2 ≤ x ∧ ((x - 5 * m - 2) &&& (6 * m + 2)) = 0 then
      Polynomial.X ^ (2 * (x - 4 * m - 2) + 1) else 0
  have hs1 : (∑ n ∈ Finset.range (2 * x + 2), g₁ n) =
      ∑ n ∈ (Finset.range (2 * x + 2)).filter
        (fun n => 5 * (n + 1) ≤ 2 * x + 1 ∧ 2 ∣ n), g₁ n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * x + 2))
      (fun n => 5 * (n + 1) ≤ 2 * x + 1 ∧ 2 ∣ n) g₁]
    have h0 : (∑ n ∈ (Finset.range (2 * x + 2)).filter
        (fun n => ¬ (5 * (n + 1) ≤ 2 * x + 1 ∧ 2 ∣ n)), g₁ n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_filter] at hn
      dsimp only [g₁, t5Term, q5Shift, q5]
      by_cases hle : 5 * (n + 1) ≤ 2 * x + 1
      · have hnd2 : ¬ 2 ∣ n := by tauto
        have hnd : ¬ 2 ∣ (2 * x + 1 - 5 * (n + 1)) := by omega
        rw [if_pos hle, if_neg hnd, mul_zero]
      · rw [if_neg hle, mul_zero]
    rw [h0, add_zero]
  have hs2 : (∑ m ∈ Finset.range (x + 1), g₂ m) =
      ∑ m ∈ (Finset.range (x + 1)).filter (fun m => 5 * m + 2 ≤ x), g₂ m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (x + 1))
      (fun m => 5 * m + 2 ≤ x) g₂]
    have h0 : (∑ m ∈ (Finset.range (x + 1)).filter (fun m => ¬ 5 * m + 2 ≤ x), g₂ m) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        dsimp only [g₂]; rw [if_neg (fun h => (Finset.mem_filter.mp hm).2 h.1)]
    rw [h0, add_zero]
  rw [hs1, hs2]
  refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter] at hn₁ hn₂
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨m, rfl⟩⟩, by omega⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨m, rfl⟩ := hn.2.2
    have hdiv2 : 2 * m / 2 = m := by omega
    have hle : 5 * m + 2 ≤ x := by omega
    have hsub : 2 * x + 1 - 5 * (2 * m + 1) = 2 * (x - 5 * m - 2) := by omega
    have hdiv : (2 * x + 1 - 5 * (2 * m + 1)) / 2 = x - 5 * m - 2 := by omega
    have hd2 : 2 ∣ (2 * x + 1 - 5 * (2 * m + 1)) := ⟨x - 5 * m - 2, hsub⟩
    dsimp only [g₁, g₂, t5Term, q5Shift, q5]
    rw [if_pos hn.2.1, if_pos hd2, hdiv, hdiv2, show 3 * (2 * m) + 2 = 6 * m + 2 by omega,
      choose_add_zmod2' (6 * m + 2) (x - 5 * m - 2), Nat.land_comm]
    by_cases hband : ((x - 5 * m - 2) &&& (6 * m + 2)) = 0
    · rw [if_pos hband, if_pos ⟨hle, hband⟩, one_smul, ← pow_add]
      congr 1; omega
    · rw [if_neg hband, if_neg (fun h => hband h.2), zero_smul, mul_zero]

/- ## Part E: Base-4 Bitwise Coding, Lex DPs, Filtration Nilpotency, and Main Theorem -/

private lemma land_div_four (a b : ℕ) : (a &&& b) / 4 = (a / 4) &&& (b / 4) := by
  rw [← Nat.shiftRight_eq_div_pow a 2, ← Nat.shiftRight_eq_div_pow b 2,
    ← Nat.shiftRight_eq_div_pow (a &&& b) 2, Nat.shiftRight_and_distrib]

private lemma land_mod_four (a b : ℕ) : (a &&& b) % 4 = (a % 4) &&& (b % 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases i with _ | _ | k
  · simp [Nat.testBit_zero]
  · have htb1 : ∀ z : ℕ, (z % 4).testBit 1 = z.testBit 1 := fun z => by
      simp only [Nat.testBit_succ, Nat.testBit_zero]
      have hd : (z % 4) / 2 % 2 = (z / 2) % 2 := by omega
      rw [hd]
    simp only [Nat.testBit_and, htb1]
  · have htb : ∀ z : ℕ, (z % 4).testBit (k + 2) = false := fun z =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt z (by decide))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + 2)))
    simp only [Nat.testBit_and, htb]
    rfl

private lemma land_eq_zero_iff_mod4_div4 (a b : ℕ) :
    (a &&& b) = 0 ↔ ((a % 4) &&& (b % 4)) = 0 ∧ ((a / 4) &&& (b / 4)) = 0 := by
  rw [← land_mod_four, ← land_div_four]
  omega

private def eCode (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + 2 * eCode (n / 4)
termination_by n
decreasing_by omega

private def oCode (n : ℕ) : ℕ := eCode (n / 2)

private def wCode (n : ℕ) : ℕ := eCode n + oCode n

private lemma eCode_zero : eCode 0 = 0 := by rw [eCode]; simp

private lemma eCode_div4 (n : ℕ) : eCode n = n % 2 + 2 * eCode (n / 4) := by
  by_cases hn : n = 0
  · subst hn; simp [eCode_zero]
  · conv_lhs => rw [eCode]
    simp [hn]

private lemma oCode_div4 (n : ℕ) : oCode n = (n / 2) % 2 + 2 * oCode (n / 4) := by
  rw [oCode, eCode_div4 (n / 2), oCode, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 4]

private lemma wCode_div4 (n : ℕ) : wCode n = n % 2 + (n / 2) % 2 + 2 * wCode (n / 4) := by
  rw [wCode, eCode_div4 n, oCode_div4 n, wCode]
  omega

private lemma oCode_zero : oCode 0 = 0 := by simp [oCode, eCode_zero]

private lemma wCode_zero : wCode 0 = 0 := by simp [wCode, eCode_zero, oCode_zero]

private lemma eCode_mod4 (n : ℕ) : eCode n = eCode (n % 4) + 2 * eCode (n / 4) := by
  have h1 : (n % 4) % 2 = n % 2 := by omega
  have h2 : (n % 4) / 4 = 0 := by omega
  conv_rhs => rw [eCode_div4 (n % 4), h1, h2, eCode_zero, mul_zero, add_zero]
  exact eCode_div4 n

private lemma oCode_mod4 (n : ℕ) : oCode n = oCode (n % 4) + 2 * oCode (n / 4) := by
  have h1 : ((n % 4) / 2) % 2 = (n / 2) % 2 := by omega
  have h2 : (n % 4) / 4 = 0 := by omega
  conv_rhs => rw [oCode_div4 (n % 4), h1, h2, oCode_zero, mul_zero, add_zero]
  exact oCode_div4 n

private lemma wCode_mod4 (n : ℕ) : wCode n = wCode (n % 4) + 2 * wCode (n / 4) := by
  simp only [wCode]
  rw [eCode_mod4, oCode_mod4]
  omega

private def fromCode (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 then 0 else a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2)
termination_by a + b
decreasing_by
  have hpos : 0 < a ∨ 0 < b := by omega
  rcases hpos with ha | hb <;> omega

private lemma eCode_fromCode : ∀ s a b : ℕ, a + b = s → eCode (fromCode a b) = a := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab
    subst hab
    by_cases h0 : a = 0 ∧ b = 0
    · rw [h0.1, h0.2, fromCode]; simp [eCode_zero]
    · have hfc : fromCode a b = a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2) := by
        conv_lhs => rw [fromCode]
        simp [h0]
      have hdiv : (a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2)) / 4 = fromCode (a / 2) (b / 2) := by
        omega
      have hmod : (a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2)) % 2 = a % 2 := by
        omega
      have hlt : a / 2 + b / 2 < a + b := by omega
      rw [hfc, eCode_div4, hdiv, hmod, ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      omega

private lemma oCode_fromCode : ∀ s a b : ℕ, a + b = s → oCode (fromCode a b) = b := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab
    subst hab
    by_cases h0 : a = 0 ∧ b = 0
    · rw [h0.1, h0.2, fromCode]; simp [oCode_zero]
    · have hfc : fromCode a b = a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2) := by
        conv_lhs => rw [fromCode]
        simp [h0]
      have hdiv4 : (a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2)) / 4 = fromCode (a / 2) (b / 2) := by
        omega
      have hmod2 : ((a % 2 + 2 * (b % 2) + 4 * fromCode (a / 2) (b / 2)) / 2) % 2 = b % 2 := by
        omega
      have hlt : a / 2 + b / 2 < a + b := by omega
      rw [hfc, oCode_div4, hdiv4, hmod2, ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      omega

private lemma fromCode_eCode_oCode : ∀ x : ℕ, fromCode (eCode x) (oCode x) = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rw [eCode_zero, oCode_zero, fromCode]; simp
    · have he : eCode x % 2 = x % 2 := by rw [eCode_div4]; omega
      have hed : eCode x / 2 = eCode (x / 4) := by rw [eCode_div4]; omega
      have ho : oCode x % 2 = (x / 2) % 2 := by rw [oCode_div4]; omega
      have hod : oCode x / 2 = oCode (x / 4) := by rw [oCode_div4]; omega
      by_cases hfc0 : eCode x = 0 ∧ oCode x = 0
      · have hx1 : x % 2 = 0 := by rw [← he, hfc0.1]
        have hx2 : (x / 2) % 2 = 0 := by rw [← ho, hfc0.2]
        have he4 : eCode (x / 4) = 0 := by rw [← hed, hfc0.1]
        have ho4 : oCode (x / 4) = 0 := by rw [← hod, hfc0.2]
        have hih := ih (x / 4) (by omega)
        rw [he4, ho4, fromCode] at hih
        simp at hih
        omega
      · conv_lhs => rw [fromCode]
        simp only [hfc0, ↓reduceIte]
        rw [he, ho, hed, hod, ih (x / 4) (by omega)]
        omega

private lemma eCode_oCode_injective {x y : ℕ} (he : eCode x = eCode y) (ho : oCode x = oCode y) :
    x = y := by
  rw [← fromCode_eCode_oCode x, ← fromCode_eCode_oCode y, he, ho]

private lemma wCode_eq_zero_iff (x : ℕ) : wCode x = 0 ↔ x = 0 := by
  constructor
  · intro hw
    have he : eCode x = 0 := by rw [wCode] at hw; omega
    have ho : oCode x = 0 := by rw [wCode] at hw; omega
    exact eCode_oCode_injective (he.trans eCode_zero.symm) (ho.trans oCode_zero.symm)
  · rintro rfl; exact wCode_zero

private def lexLE (p q : ℤ × ℤ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private def lexLEb (p q : ℤ × ℤ) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 ≤ q.2))

private lemma lexLEb_eq_true (p q : ℤ × ℤ) : lexLEb p q = true ↔ lexLE p q := by
  simp [lexLEb, lexLE]

private lemma lexLE_refl (p : ℤ × ℤ) : lexLE p p := Or.inr ⟨rfl, le_rfl⟩

private lemma lexLE_trans {p q r : ℤ × ℤ} (h1 : lexLE p q) (h2 : lexLE q r) : lexLE p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩

private lemma lexLE_antisymm {p q : ℤ × ℤ} (h1 : lexLE p q) (h2 : lexLE q p) : p = q := by
  rcases h1 with hlt1 | ⟨heq1, hle1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hle2⟩
  · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
  · exact absurd (heq2 ▸ hlt1) (lt_irrefl _)
  · exact absurd (heq1 ▸ hlt2) (lt_irrefl _)
  · ext <;> [exact heq1; exact le_antisymm hle1 hle2]

private def eCodeSmall (n : ℕ) : ℕ := n % 2 + 2 * ((n / 4) % 2)
private def oCodeSmall (n : ℕ) : ℕ := (n / 2) % 2 + 2 * (((n / 4) / 2) % 2)
private def wCodeSmall (n : ℕ) : ℕ := eCodeSmall n + oCodeSmall n

private lemma eCode_lt16 (n : ℕ) (hn : n < 16) : eCode n = eCodeSmall n := by
  rw [eCode_div4, eCode_div4 (n / 4)]
  have hz : (n / 4) / 4 = 0 := by omega
  rw [hz, eCode_zero, mul_zero, add_zero, eCodeSmall]

private lemma oCode_lt16 (n : ℕ) (hn : n < 16) : oCode n = oCodeSmall n := by
  rw [oCode_div4, oCode_div4 (n / 4)]
  have hz : (n / 4) / 4 = 0 := by omega
  rw [hz, oCode_zero, mul_zero, add_zero, oCodeSmall]

private lemma wCode_lt16 (n : ℕ) (hn : n < 16) : wCode n = wCodeSmall n := by
  rw [wCode, wCodeSmall, eCode_lt16 n hn, oCode_lt16 n hn]

private lemma lexLE_add_two_mul (dw do_ : ℤ) {a b : ℤ × ℤ} (h : lexLE a b) :
    lexLE (dw + 2 * a.1, do_ + 2 * a.2) (dw + 2 * b.1, do_ + 2 * b.2) := by
  rcases h with hlt | ⟨heq, hle⟩
  · left; omega
  · right; exact ⟨by omega, by omega⟩

private def dW4 (d : ℕ) : ℤ := ((d % 2 : ℕ) : ℤ) + (((d / 2) % 2 : ℕ) : ℤ)

private def dO4 (d : ℕ) : ℤ := (((d / 2) % 2 : ℕ) : ℤ)

private lemma wCode_mod4_int (n : ℕ) :
    (wCode n : ℤ) = dW4 (n % 4) + 2 * (wCode (n / 4) : ℤ) := by
  rw [wCode_mod4, Nat.cast_add, Nat.cast_mul, wCode, eCode_div4 (n % 4), oCode_div4 (n % 4)]
  have hz1 : (n % 4) / 4 = 0 := by omega
  rw [hz1, eCode_zero, oCode_zero, mul_zero, add_zero]
  simp [dW4]

private lemma oCode_mod4_int (n : ℕ) :
    (oCode n : ℤ) = dO4 (n % 4) + 2 * (oCode (n / 4) : ℤ) := by
  rw [oCode_mod4, Nat.cast_add, Nat.cast_mul, oCode_div4 (n % 4)]
  have hz1 : (n % 4) / 4 = 0 := by omega
  rw [hz1, oCode_zero, mul_zero, add_zero]
  simp [dO4]

/- ### 8-state T3 Base-4 Lex DP -/

private def t3Reach (cx : Fin 5) (cy : Fin 3) (b : Fin 2) : Bool :=
  match cx.val, cy.val, b.val with
  | 0, 0, 0 => true
  | 1, 0, 0 => true
  | 1, 0, 1 => true
  | 1, 1, 0 => true
  | 2, 0, 1 => true
  | 2, 1, 1 => true
  | 3, 1, 1 => true
  | 3, 2, 1 => true
  | _, _, _ => false

private def t3DP (cx : Fin 5) (cy : Fin 3) (b : Fin 2) : ℤ × ℤ :=
  match cx.val, cy.val, b.val with
  | 0, 0, 0 => (0, 0)
  | 1, 0, 0 => (1, 0)
  | 1, 0, 1 => (1, 0)
  | 1, 1, 0 => (0, 0)
  | 2, 0, 1 => (1, 1)
  | 2, 1, 1 => (0, 1)
  | 3, 1, 1 => (1, 1)
  | 3, 2, 1 => (1, 0)
  | _, _, _ => (0, 0)

private def t3Step (cx : Fin 5) (cy : Fin 3) (b : Fin 2) (dv di : Fin 4) :
    Option ((Fin 5 × Fin 3 × Fin 2) × ℤ × ℤ) :=
  let klo := 2 * (dv.val % 2) + b.val
  if (di.val &&& klo) != 0 then none
  else
    let sx := 2 * di.val + 3 * dv.val + cx.val
    let sy := 2 * di.val + dv.val + cy.val
    let ncx := sx / 4
    let ncy := sy / 4
    let nb := dv.val / 2
    if h : ncx < 5 ∧ ncy < 3 ∧ nb < 2 then
      let dw := dW4 (sx % 4) - dW4 (sy % 4)
      let do_ := dO4 (sx % 4) - dO4 (sy % 4)
      some ((⟨ncx, h.1⟩, ⟨ncy, h.2.1⟩, ⟨nb, h.2.2⟩), dw, do_)
    else none

private def t3CheckState (cx : Fin 5) (cy : Fin 3) (b : Fin 2) : Bool :=
  if !t3Reach cx cy b then true
  else
    let baseOk := lexLEb (t3DP cx cy b) ((wCodeSmall cx.val : ℤ) - (wCodeSmall cy.val : ℤ), (oCodeSmall cx.val : ℤ) - (oCodeSmall cy.val : ℤ))
    let stepOk := (List.finRange 4).all fun dv =>
      (List.finRange 4).all fun di =>
        match t3Step cx cy b dv di with
        | none => true
        | some ((ncx, ncy, nb), dw, do_) =>
            t3Reach ncx ncy nb &&
            lexLEb (t3DP cx cy b) (dw + 2 * (t3DP ncx ncy nb).1, do_ + 2 * (t3DP ncx ncy nb).2)
    baseOk && stepOk

private lemma t3DP_ok :
    (List.finRange 5).all (fun cx =>
      (List.finRange 3).all (fun cy =>
        (List.finRange 2).all (fun b => t3CheckState cx cy b))) = true := by
  decide

private def t3Tight000b : Bool :=
  (List.finRange 4).all fun dv => (List.finRange 4).all fun di =>
    match t3Step ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dv di with
    | none => true
    | some ((ncx, ncy, nb), dw, do_) =>
        !((dw + 2 * (t3DP ncx ncy nb).1 == 0) && (do_ + 2 * (t3DP ncx ncy nb).2 == 0)) ||
          ((dv.val == 0) && ((ncx.val == 0 && (ncy.val == 0 && nb.val == 0)) ||
            (ncx.val == 1 && (ncy.val == 1 && nb.val == 0))))

private lemma t3Tight000_ok : t3Tight000b = true := by decide

private lemma t3Tight_000 (dv di : Fin 4)
    {ncx : Fin 5} {ncy : Fin 3} {nb : Fin 2} {dw do_ : ℤ}
    (hstep : t3Step ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dv di = some ((ncx, ncy, nb), dw, do_))
    (hcand : (dw + 2 * (t3DP ncx ncy nb).1, do_ + 2 * (t3DP ncx ncy nb).2) = (0, 0)) :
    dv.val = 0 ∧ ((ncx.val = 0 ∧ ncy.val = 0 ∧ nb.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1 ∧ nb.val = 0)) := by
  have h := t3Tight000_ok
  simp only [t3Tight000b, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h dv di
  rw [hstep] at h1
  have hf : dw + 2 * (t3DP ncx ncy nb).1 = 0 := congr_arg Prod.fst hcand
  have hs : do_ + 2 * (t3DP ncx ncy nb).2 = 0 := congr_arg Prod.snd hcand
  simp only [hf, hs, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  exact h1

private def t3Tight110b : Bool :=
  (List.finRange 4).all fun dv => (List.finRange 4).all fun di =>
    match t3Step ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ dv di with
    | none => true
    | some ((ncx, ncy, nb), dw, do_) =>
        !((dw + 2 * (t3DP ncx ncy nb).1 == 0) && (do_ + 2 * (t3DP ncx ncy nb).2 == 0)) ||
          ((dv.val == 0) && ((ncx.val == 0 && (ncy.val == 0 && nb.val == 0)) ||
            (ncx.val == 1 && (ncy.val == 1 && nb.val == 0))))

private lemma t3Tight110_ok : t3Tight110b = true := by decide

private lemma t3Tight_110 (dv di : Fin 4)
    {ncx : Fin 5} {ncy : Fin 3} {nb : Fin 2} {dw do_ : ℤ}
    (hstep : t3Step ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ dv di = some ((ncx, ncy, nb), dw, do_))
    (hcand : (dw + 2 * (t3DP ncx ncy nb).1, do_ + 2 * (t3DP ncx ncy nb).2) = (0, 0)) :
    dv.val = 0 ∧ ((ncx.val = 0 ∧ ncy.val = 0 ∧ nb.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1 ∧ nb.val = 0)) := by
  have h := t3Tight110_ok
  simp only [t3Tight110b, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h dv di
  rw [hstep] at h1
  have hf : dw + 2 * (t3DP ncx ncy nb).1 = 0 := congr_arg Prod.fst hcand
  have hs : do_ + 2 * (t3DP ncx ncy nb).2 = 0 := congr_arg Prod.snd hcand
  simp only [hf, hs, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  exact h1

private def t3Tight100b : Bool :=
  (List.finRange 4).all fun dv => (List.finRange 4).all fun di =>
    match t3Step ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dv di with
    | none => true
    | some ((ncx, ncy, nb), dw, do_) =>
        !((dw + 2 * (t3DP ncx ncy nb).1 == 1) && (do_ + 2 * (t3DP ncx ncy nb).2 == 0)) ||
          let dx := (2 * di.val + 3 * dv.val + 1) % 4
          ((!(dx == 0) || (dv.val == 1 && (di.val == 0 && (ncx.val == 1 && (ncy.val == 0 && nb.val == 0))))) &&
           ((!(dx == 2) || (dv.val == 1 && (di.val == 1 && (ncx.val == 1 && (ncy.val == 0 && nb.val == 0))))) &&
            (!(dx == 1 || dx == 3) || (dv.val == 0 &&
              ((ncx.val == 0 && (ncy.val == 0 && nb.val == 0)) ||
               (ncx.val == 1 && (ncy.val == 1 && nb.val == 0)))))))

private lemma t3Tight100_ok : t3Tight100b = true := by decide

private lemma t3Tight_100 (dv di : Fin 4)
    {ncx : Fin 5} {ncy : Fin 3} {nb : Fin 2} {dw do_ : ℤ}
    (hstep : t3Step ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dv di = some ((ncx, ncy, nb), dw, do_))
    (hcand : (dw + 2 * (t3DP ncx ncy nb).1, do_ + 2 * (t3DP ncx ncy nb).2) = (1, 0)) :
    let dx := (2 * di.val + 3 * dv.val + 1) % 4
    (dx = 0 → dv.val = 1 ∧ di.val = 0 ∧ ncx.val = 1 ∧ ncy.val = 0 ∧ nb.val = 0) ∧
    (dx = 2 → dv.val = 1 ∧ di.val = 1 ∧ ncx.val = 1 ∧ ncy.val = 0 ∧ nb.val = 0) ∧
    ((dx = 1 ∨ dx = 3) → dv.val = 0 ∧ ((ncx.val = 0 ∧ ncy.val = 0 ∧ nb.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1 ∧ nb.val = 0))) := by
  have h := t3Tight100_ok
  simp only [t3Tight100b, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h dv di
  rw [hstep] at h1
  have hf : dw + 2 * (t3DP ncx ncy nb).1 = 1 := congr_arg Prod.fst hcand
  have hs : do_ + 2 * (t3DP ncx ncy nb).2 = 0 := congr_arg Prod.snd hcand
  simp only [hf, hs, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨fun hdx => ?_, fun hdx => ?_, fun hdx => ?_⟩
  · have hA := h1.1
    simp only [hdx, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hA
    exact hA
  · have hB := h1.2.1
    simp only [hdx, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hB
    exact hB
  · have hC := h1.2.2
    rcases hdx with hdx | hdx <;>
      simp only [hdx, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC <;>
      exact hC

private lemma t3Step_of_valid (cx : Fin 5) (cy : Fin 3) (b : Fin 2)
    (v i : ℕ) (hreach : t3Reach cx cy b = true)
    (hand : (i &&& (2 * v + b.val)) = 0) :
    let dv : Fin 4 := ⟨v % 4, Nat.mod_lt _ (by decide)⟩
    let di : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    let sx := 2 * di.val + 3 * dv.val + cx.val
    let sy := 2 * di.val + dv.val + cy.val
    ∃ (ncx : Fin 5) (ncy : Fin 3) (nb : Fin 2),
      t3Step cx cy b dv di = some ((ncx, ncy, nb), dW4 (sx % 4) - dW4 (sy % 4), dO4 (sx % 4) - dO4 (sy % 4)) ∧
      ncx.val = sx / 4 ∧ ncy.val = sy / 4 ∧ nb.val = dv.val / 2 ∧
      t3Reach ncx ncy nb = true ∧
      ((i / 4) &&& (2 * (v / 4) + nb.val)) = 0 ∧
      2 * i + 3 * v + cx.val = 4 * (2 * (i / 4) + 3 * (v / 4) + ncx.val) + sx % 4 ∧
      2 * i + v + cy.val = 4 * (2 * (i / 4) + (v / 4) + ncy.val) + sy % 4 := by
  intro dv di sx sy
  have hmod : (2 * v + b.val) % 4 = 2 * (dv.val % 2) + b.val := by
    have hb2 : b.val < 2 := b.isLt
    dsimp only [dv]; omega
  have hdiv : (2 * v + b.val) / 4 = 2 * (v / 4) + dv.val / 2 := by
    have hb2 : b.val < 2 := b.isLt
    dsimp only [dv]; omega
  have hand4 := (land_eq_zero_iff_mod4_div4 i (2 * v + b.val)).mp hand
  have hand_mod : (di.val &&& (2 * (dv.val % 2) + b.val)) = 0 := by
    rw [← hmod]; exact hand4.1
  have hlt1 : sx / 4 < 5 := by
    have h1 : di.val < 4 := di.isLt
    have h2 : dv.val < 4 := dv.isLt
    have h3 : cx.val < 5 := cx.isLt
    dsimp only [sx]; omega
  have hlt2 : sy / 4 < 3 := by
    have h1 : di.val < 4 := di.isLt
    have h2 : dv.val < 4 := dv.isLt
    have h3 : cy.val < 3 := cy.isLt
    dsimp only [sy]; omega
  have hlt3 : dv.val / 2 < 2 := by
    have h2 : dv.val < 4 := dv.isLt; omega
  let ncx : Fin 5 := ⟨sx / 4, hlt1⟩
  let ncy : Fin 3 := ⟨sy / 4, hlt2⟩
  let nb : Fin 2 := ⟨dv.val / 2, hlt3⟩
  have hstep : t3Step cx cy b dv di =
      some ((ncx, ncy, nb), dW4 (sx % 4) - dW4 (sy % 4), dO4 (sx % 4) - dO4 (sy % 4)) := by
    dsimp only [t3Step]
    rw [if_neg (by simp [hand_mod]), dif_pos ⟨hlt1, hlt2, hlt3⟩]
  have hchk := t3DP_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hcs := hchk cx cy b
  simp only [t3CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hcs
  have hst := hcs.2 dv di
  rw [hstep] at hst
  simp only [Bool.and_eq_true] at hst
  refine ⟨ncx, ncy, nb, hstep, rfl, rfl, rfl, hst.1, ?_, ?_, ?_⟩
  · rw [← hdiv]; exact hand4.2
  · dsimp only [sx, dv, di, ncx]; omega
  · dsimp only [sy, dv, di, ncy]; omega

private lemma t3_lex_bound_gen :
    ∀ s cx cy b v i : ℕ, (hcx : cx < 5) → (hcy : cy < 3) → (hb : b < 2) →
      v + i = s → t3Reach ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨b, hb⟩ = true →
      (i &&& (2 * v + b)) = 0 →
      lexLE (t3DP ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨b, hb⟩)
        ((wCode (2 * i + 3 * v + cx) : ℤ) - (wCode (2 * i + v + cy) : ℤ),
         (oCode (2 * i + 3 * v + cx) : ℤ) - (oCode (2 * i + v + cy) : ℤ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro cx cy b v i hcx hcy hb hsum hreach hand
    subst hsum
    by_cases hv0 : v = 0 ∧ i = 0
    · simp only [hv0.1, hv0.2, mul_zero, zero_add]
      have hchk := t3DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨b, hb⟩
      simp only [t3CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, lexLEb_eq_true] at hcs
      rw [wCode_lt16 cx (by omega), wCode_lt16 cy (by omega), oCode_lt16 cx (by omega), oCode_lt16 cy (by omega)]
      exact hcs.1
    · obtain ⟨ncx, ncy, nb, hstep, hncx, hncy, hnb, hnr, hnhand, hxq, hyq⟩ :=
        t3Step_of_valid ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨b, hb⟩ v i hreach hand
      have hchk := t3DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨b, hb⟩
      simp only [t3CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
      have hloc := hcs.2 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩
      rw [hstep] at hloc
      simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
      have hlt : v / 4 + i / 4 < v + i := by omega
      have hih := ih (v / 4 + i / 4) hlt ncx.val ncy.val nb.val (v / 4) (i / 4)
        ncx.isLt ncy.isLt nb.isLt rfl (by simpa using hnr) (by simpa using hnhand)
      have hstep_lift := lexLE_add_two_mul
        (dW4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dW4 ((2 * (i % 4) + (v % 4) + cy) % 4))
        (dO4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dO4 ((2 * (i % 4) + (v % 4) + cy) % 4))
        hih
      dsimp only at hncx hncy
      have hx_mod4 : (2 * i + 3 * v + cx) % 4 = (2 * (i % 4) + 3 * (v % 4) + cx) % 4 := by omega
      have hx_div4 : (2 * i + 3 * v + cx) / 4 = 2 * (i / 4) + 3 * (v / 4) + ncx.val := by rw [hncx]; omega
      have hy_mod4 : (2 * i + v + cy) % 4 = (2 * (i % 4) + (v % 4) + cy) % 4 := by omega
      have hy_div4 : (2 * i + v + cy) / 4 = 2 * (i / 4) + (v / 4) + ncy.val := by rw [hncy]; omega
      have hcomb := lexLE_trans hloc.2 hstep_lift
      have heq : (dW4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dW4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * ((wCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (wCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ)),
           dO4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dO4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * ((oCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (oCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ))) =
          ((wCode (2 * i + 3 * v + cx) : ℤ) - (wCode (2 * i + v + cy) : ℤ),
           (oCode (2 * i + 3 * v + cx) : ℤ) - (oCode (2 * i + v + cy) : ℤ)) := by
        rw [wCode_mod4_int (2 * i + 3 * v + cx), wCode_mod4_int (2 * i + v + cy),
          oCode_mod4_int (2 * i + 3 * v + cx), oCode_mod4_int (2 * i + v + cy),
          hx_mod4, hx_div4, hy_mod4, hy_div4]
        ext <;> simp <;> ring
      rw [heq] at hcomb
      exact hcomb

private lemma t3_lex_bound {v i : ℕ} (hand : (i &&& (2 * v)) = 0) :
    lexLE (1, 0)
      ((wCode (1 + 2 * i + 3 * v) : ℤ) - (wCode (2 * i + v) : ℤ),
       (oCode (1 + 2 * i + 3 * v) : ℤ) - (oCode (2 * i + v) : ℤ)) := by
  have h := t3_lex_bound_gen (v + i) 1 0 0 v i (by decide) (by decide) (by decide) rfl
    (by decide) (by simpa using hand)
  have ht : t3DP ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = (1, 0) := rfl
  have hx : 2 * i + 3 * v + 1 = 1 + 2 * i + 3 * v := by omega
  rw [ht, add_zero, hx] at h
  exact h

private lemma t3_zero_v :
    ∀ s cx cy v i : ℕ, (hcx : cx < 5) → (hcy : cy < 3) → v + i = s →
      ((cx = 0 ∧ cy = 0) ∨ (cx = 1 ∧ cy = 1)) →
      (i &&& (2 * v)) = 0 →
      ((wCode (2 * i + 3 * v + cx) : ℤ) - (wCode (2 * i + v + cy) : ℤ),
       (oCode (2 * i + 3 * v + cx) : ℤ) - (oCode (2 * i + v + cy) : ℤ)) = (0, 0) →
      v = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro cx cy v i hcx hcy hsum hst hand htight
    subst hsum
    by_cases hv0 : v = 0 ∧ i = 0
    · exact hv0.1
    · have hreach : t3Reach ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨0, by decide⟩ = true := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      obtain ⟨ncx, ncy, nb, hstep, hncx, hncy, hnb, hnr, hnhand, _, _⟩ :=
        t3Step_of_valid ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨0, by decide⟩ v i hreach (by simpa using hand)
      have hih_le := t3_lex_bound_gen (v / 4 + i / 4) ncx.val ncy.val nb.val (v / 4) (i / 4)
        ncx.isLt ncy.isLt nb.isLt rfl (by simpa using hnr) (by simpa using hnhand)
      have hchk := t3DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨0, by decide⟩
      simp only [t3CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
      have hloc := hcs.2 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩
      rw [hstep] at hloc
      simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
      have hdp0 : t3DP ⟨cx, hcx⟩ ⟨cy, hcy⟩ ⟨0, by decide⟩ = (0, 0) := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [hdp0] at hloc
      dsimp only at hncx hncy
      have hx_mod4 : (2 * i + 3 * v + cx) % 4 = (2 * (i % 4) + 3 * (v % 4) + cx) % 4 := by omega
      have hx_div4 : (2 * i + 3 * v + cx) / 4 = 2 * (i / 4) + 3 * (v / 4) + ncx.val := by rw [hncx]; omega
      have hy_mod4 : (2 * i + v + cy) % 4 = (2 * (i % 4) + (v % 4) + cy) % 4 := by omega
      have hy_div4 : (2 * i + v + cy) / 4 = 2 * (i / 4) + (v / 4) + ncy.val := by rw [hncy]; omega
      have hdecomp :
          (dW4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dW4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * ((wCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (wCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ)),
           dO4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dO4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * ((oCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (oCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ))) =
          (0, 0) := by
        rw [← htight, wCode_mod4_int (2 * i + 3 * v + cx), wCode_mod4_int (2 * i + v + cy),
          oCode_mod4_int (2 * i + 3 * v + cx), oCode_mod4_int (2 * i + v + cy),
          hx_mod4, hx_div4, hy_mod4, hy_div4]
        ext <;> simp <;> ring
      have hstep_lift := lexLE_add_two_mul
        (dW4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dW4 ((2 * (i % 4) + (v % 4) + cy) % 4))
        (dO4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dO4 ((2 * (i % 4) + (v % 4) + cy) % 4))
        hih_le
      rw [hdecomp] at hstep_lift
      have hcand_zero :
          (dW4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dW4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * (t3DP ncx ncy nb).1,
           dO4 ((2 * (i % 4) + 3 * (v % 4) + cx) % 4) - dO4 ((2 * (i % 4) + (v % 4) + cy) % 4) +
            2 * (t3DP ncx ncy nb).2) = (0, 0) :=
        (lexLE_antisymm hloc.2 hstep_lift).symm
      have hndp : t3DP ncx ncy nb =
          ((wCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (wCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ),
           (oCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (oCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ)) := by
        have h1 := hcand_zero
        have h2 := hdecomp
        ext <;> [ (have := congr_arg Prod.fst h1; have := congr_arg Prod.fst h2; simp at *; omega);
                  (have := congr_arg Prod.snd h1; have := congr_arg Prod.snd h2; simp at *; omega) ]
      have ht : v % 4 = 0 ∧ ((ncx.val = 0 ∧ ncy.val = 0 ∧ nb.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1 ∧ nb.val = 0)) := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact t3Tight_000 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩ hstep hcand_zero
        · exact t3Tight_110 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩ hstep hcand_zero
      rcases ht with ⟨hdv0, hnext⟩
      have hnb0 : nb.val = 0 := by rcases hnext with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
      have hnst : (ncx.val = 0 ∧ ncy.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1) := by
        rcases hnext with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> [left; right] <;> exact ⟨h1, h2⟩
      have hndp0 : t3DP ncx ncy nb = (0, 0) := by
        rcases hnst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : ncx = ⟨0, by decide⟩ := Fin.ext h1
          have : ncy = ⟨0, by decide⟩ := Fin.ext h2
          have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
          subst this; simp [t3DP, ‹ncx = _›, ‹ncy = _›]
        · have : ncx = ⟨1, by decide⟩ := Fin.ext h1
          have : ncy = ⟨1, by decide⟩ := Fin.ext h2
          have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
          subst this; simp [t3DP, ‹ncx = _›, ‹ncy = _›]
      have hvdiv : v / 4 = 0 := ih (v / 4 + i / 4) (by omega) ncx.val ncy.val (v / 4) (i / 4)
        ncx.isLt ncy.isLt rfl hnst (by simpa [hnb0] using hnhand) (hndp.symm.trans hndp0)
      omega

private lemma t3_tight_info : ∀ v i : ℕ, (i &&& (2 * v)) = 0 →
    ((wCode (1 + 2 * i + 3 * v) : ℤ) - (wCode (2 * i + v) : ℤ),
     (oCode (1 + 2 * i + 3 * v) : ℤ) - (oCode (2 * i + v) : ℤ)) = (1, 0) →
    (((2 * (i % 4) + 3 * (v % 4) + 1) % 4 = 0 → v % 4 = 1 ∧ i % 4 = 0 ∧
        ((i / 4) &&& (2 * (v / 4))) = 0 ∧
        ((wCode (1 + 2 * (i / 4) + 3 * (v / 4)) : ℤ) - (wCode (2 * (i / 4) + v / 4) : ℤ),
         (oCode (1 + 2 * (i / 4) + 3 * (v / 4)) : ℤ) - (oCode (2 * (i / 4) + v / 4) : ℤ)) = (1, 0)) ∧
     ((2 * (i % 4) + 3 * (v % 4) + 1) % 4 = 2 → v % 4 = 1 ∧ i % 4 = 1 ∧
        ((i / 4) &&& (2 * (v / 4))) = 0 ∧
        ((wCode (1 + 2 * (i / 4) + 3 * (v / 4)) : ℤ) - (wCode (2 * (i / 4) + v / 4) : ℤ),
         (oCode (1 + 2 * (i / 4) + 3 * (v / 4)) : ℤ) - (oCode (2 * (i / 4) + v / 4) : ℤ)) = (1, 0)) ∧
     (((2 * (i % 4) + 3 * (v % 4) + 1) % 4 = 1 ∨ (2 * (i % 4) + 3 * (v % 4) + 1) % 4 = 3) → v = 0)) := by
  intro v i hand ht
  obtain ⟨ncx, ncy, nb, hstep, hncx, hncy, hnb, hnr, hnhand, _, _⟩ :=
    t3Step_of_valid ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ v i (by decide) (by simpa using hand)
  have hih_le := t3_lex_bound_gen (v / 4 + i / 4) ncx.val ncy.val nb.val (v / 4) (i / 4)
    ncx.isLt ncy.isLt nb.isLt rfl (by simpa using hnr) (by simpa using hnhand)
  have hchk := t3DP_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hcs := hchk ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  simp only [t3CheckState, show t3Reach ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = true by decide,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
  have hloc := hcs.2 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  rw [hstep] at hloc
  simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
  have hdp10 : t3DP ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = (1, 0) := rfl
  rw [hdp10] at hloc
  dsimp only at hncx hncy
  have hx_mod4 : (1 + 2 * i + 3 * v) % 4 = (2 * (i % 4) + 3 * (v % 4) + 1) % 4 := by omega
  have hx_div4 : (1 + 2 * i + 3 * v) / 4 = 2 * (i / 4) + 3 * (v / 4) + ncx.val := by rw [hncx]; omega
  have hy_mod4 : (2 * i + v) % 4 = (2 * (i % 4) + (v % 4) + 0) % 4 := by omega
  have hy_div4 : (2 * i + v) / 4 = 2 * (i / 4) + (v / 4) + ncy.val := by rw [hncy]; omega
  have hdecomp :
      (dW4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dW4 ((2 * (i % 4) + (v % 4) + 0) % 4) +
        2 * ((wCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (wCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ)),
       dO4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dO4 ((2 * (i % 4) + (v % 4) + 0) % 4) +
        2 * ((oCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (oCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ))) =
      (1, 0) := by
    rw [← ht, wCode_mod4_int (1 + 2 * i + 3 * v), wCode_mod4_int (2 * i + v),
      oCode_mod4_int (1 + 2 * i + 3 * v), oCode_mod4_int (2 * i + v),
      hx_mod4, hx_div4, hy_mod4, hy_div4]
    ext <;> simp <;> ring
  have hstep_lift := lexLE_add_two_mul
    (dW4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dW4 ((2 * (i % 4) + (v % 4) + 0) % 4))
    (dO4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dO4 ((2 * (i % 4) + (v % 4) + 0) % 4))
    hih_le
  rw [hdecomp] at hstep_lift
  have hcand10 :
      (dW4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dW4 ((2 * (i % 4) + (v % 4) + 0) % 4) +
        2 * (t3DP ncx ncy nb).1,
       dO4 ((2 * (i % 4) + 3 * (v % 4) + 1) % 4) - dO4 ((2 * (i % 4) + (v % 4) + 0) % 4) +
        2 * (t3DP ncx ncy nb).2) = (1, 0) :=
    (lexLE_antisymm hloc.2 hstep_lift).symm
  have hndp : t3DP ncx ncy nb =
      ((wCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (wCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ),
       (oCode (2 * (i / 4) + 3 * (v / 4) + ncx.val) : ℤ) - (oCode (2 * (i / 4) + (v / 4) + ncy.val) : ℤ)) := by
    have h1 := hcand10
    have h2 := hdecomp
    ext <;> [ (have hf1 := congr_arg Prod.fst h1; have hf2 := congr_arg Prod.fst h2; dsimp only at hf1 hf2; omega);
              (have hs1 := congr_arg Prod.snd h1; have hs2 := congr_arg Prod.snd h2; dsimp only at hs1 hs2; omega) ]
  have hti' := t3Tight_100 ⟨v % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 4, Nat.mod_lt _ (by decide)⟩ hstep hcand10
  dsimp only at hti'
  refine ⟨?_, ?_, ?_⟩
  · intro hdx0
    have ha := hti'.1 hdx0
    have hnb0 : nb.val = 0 := ha.2.2.2.2
    have hnc1 : ncx.val = 1 := ha.2.2.1
    have hnc0 : ncy.val = 0 := ha.2.2.2.1
    have hndp10 : t3DP ncx ncy nb = (1, 0) := by
      have : ncx = ⟨1, by decide⟩ := Fin.ext hnc1
      have : ncy = ⟨0, by decide⟩ := Fin.ext hnc0
      have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
      simp [t3DP, ‹ncx = _›, ‹ncy = _›, ‹nb = _›]
    refine ⟨ha.1, ha.2.1, by simpa [hnb0] using hnhand, ?_⟩
    have hadd : 2 * (i / 4) + 3 * (v / 4) + 1 = 1 + 2 * (i / 4) + 3 * (v / 4) := by omega
    rw [hnc1, hnc0, add_zero, hadd] at hndp
    exact hndp.symm.trans hndp10
  · intro hdx2
    have ha := hti'.2.1 hdx2
    have hnb0 : nb.val = 0 := ha.2.2.2.2
    have hnc1 : ncx.val = 1 := ha.2.2.1
    have hnc0 : ncy.val = 0 := ha.2.2.2.1
    have hndp10 : t3DP ncx ncy nb = (1, 0) := by
      have : ncx = ⟨1, by decide⟩ := Fin.ext hnc1
      have : ncy = ⟨0, by decide⟩ := Fin.ext hnc0
      have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
      simp [t3DP, ‹ncx = _›, ‹ncy = _›, ‹nb = _›]
    refine ⟨ha.1, ha.2.1, by simpa [hnb0] using hnhand, ?_⟩
    have hadd : 2 * (i / 4) + 3 * (v / 4) + 1 = 1 + 2 * (i / 4) + 3 * (v / 4) := by omega
    rw [hnc1, hnc0, add_zero, hadd] at hndp
    exact hndp.symm.trans hndp10
  · intro hdx13
    have ha := hti'.2.2 hdx13
    have hnb0 : nb.val = 0 := by
      rcases ha.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have hnst : (ncx.val = 0 ∧ ncy.val = 0) ∨ (ncx.val = 1 ∧ ncy.val = 1) := by
      rcases ha.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> [left; right] <;> exact ⟨h1, h2⟩
    have hndp0 : t3DP ncx ncy nb = (0, 0) := by
      rcases hnst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : ncx = ⟨0, by decide⟩ := Fin.ext h1
        have : ncy = ⟨0, by decide⟩ := Fin.ext h2
        have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
        simp [t3DP, ‹ncx = _›, ‹ncy = _›, ‹nb = _›]
      · have : ncx = ⟨1, by decide⟩ := Fin.ext h1
        have : ncy = ⟨1, by decide⟩ := Fin.ext h2
        have : nb = ⟨0, by decide⟩ := Fin.ext hnb0
        simp [t3DP, ‹ncx = _›, ‹ncy = _›, ‹nb = _›]
    have hvdiv := t3_zero_v (v / 4 + i / 4) ncx.val ncy.val (v / 4) (i / 4)
      ncx.isLt ncy.isLt rfl hnst (by simpa [hnb0] using hnhand) (hndp.symm.trans hndp0)
    omega

private lemma t3_tight_unique :
    ∀ s v₁ i₁ v₂ i₂ : ℕ, v₁ + i₁ = s →
      (i₁ &&& (2 * v₁)) = 0 → (i₂ &&& (2 * v₂)) = 0 →
      1 + 2 * i₁ + 3 * v₁ = 1 + 2 * i₂ + 3 * v₂ →
      ((wCode (1 + 2 * i₁ + 3 * v₁) : ℤ) - (wCode (2 * i₁ + v₁) : ℤ),
       (oCode (1 + 2 * i₁ + 3 * v₁) : ℤ) - (oCode (2 * i₁ + v₁) : ℤ)) = (1, 0) →
      ((wCode (1 + 2 * i₂ + 3 * v₂) : ℤ) - (wCode (2 * i₂ + v₂) : ℤ),
       (oCode (1 + 2 * i₂ + 3 * v₂) : ℤ) - (oCode (2 * i₂ + v₂) : ℤ)) = (1, 0) →
      v₁ = v₂ ∧ i₁ = i₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro v₁ i₁ v₂ i₂ hsum hand1 hand2 heqx ht1 ht2
    subst hsum
    have hin1 := t3_tight_info v₁ i₁ hand1 ht1
    have hin2 := t3_tight_info v₂ i₂ hand2 ht2
    have hdx_eq : (1 + 2 * i₁ + 3 * v₁) % 4 = (1 + 2 * i₂ + 3 * v₂) % 4 := congr_arg (· % 4) heqx
    have hdx1_eq : (2 * (i₁ % 4) + 3 * (v₁ % 4) + 1) % 4 = (1 + 2 * i₁ + 3 * v₁) % 4 := by omega
    have hdx2_eq : (2 * (i₂ % 4) + 3 * (v₂ % 4) + 1) % 4 = (1 + 2 * i₂ + 3 * v₂) % 4 := by omega
    clear hand1 hand2 ht1 ht2
    rcases show (1 + 2 * i₁ + 3 * v₁) % 4 = 0 ∨ (1 + 2 * i₁ + 3 * v₁) % 4 = 1 ∨
        (1 + 2 * i₁ + 3 * v₁) % 4 = 2 ∨ (1 + 2 * i₁ + 3 * v₁) % 4 = 3 by omega with
      hm | hm | hm | hm
    · have ha := hin1.1 (hdx1_eq.trans hm)
      have hb := hin2.1 ((hdx2_eq.trans hdx_eq.symm).trans hm)
      clear hin1 hin2 hdx_eq hdx1_eq hdx2_eq hm
      have hv₁ : v₁ % 4 = 1 := ha.1
      have hi₁ : i₁ % 4 = 0 := ha.2.1
      have hv₂ : v₂ % 4 = 1 := hb.1
      have hi₂ : i₂ % 4 = 0 := hb.2.1
      have hdivx : 1 + 2 * (i₁ / 4) + 3 * (v₁ / 4) = 1 + 2 * (i₂ / 4) + 3 * (v₂ / 4) := by omega
      have hlt : v₁ / 4 + i₁ / 4 < v₁ + i₁ := by omega
      have hrec := ih (v₁ / 4 + i₁ / 4) hlt (v₁ / 4) (i₁ / 4) (v₂ / 4) (i₂ / 4)
        rfl ha.2.2.1 hb.2.2.1 hdivx ha.2.2.2 hb.2.2.2
      exact ⟨by rw [← Nat.div_add_mod v₁ 4, ← Nat.div_add_mod v₂ 4, hrec.1, hv₁, hv₂],
             by rw [← Nat.div_add_mod i₁ 4, ← Nat.div_add_mod i₂ 4, hrec.2, hi₁, hi₂]⟩
    · have hv1z := hin1.2.2 (Or.inl (hdx1_eq.trans hm))
      have hv2z := hin2.2.2 (Or.inl ((hdx2_eq.trans hdx_eq.symm).trans hm))
      clear hin1 hin2 ih hdx_eq hdx1_eq hdx2_eq hm
      omega
    · have ha := hin1.2.1 (hdx1_eq.trans hm)
      have hb := hin2.2.1 ((hdx2_eq.trans hdx_eq.symm).trans hm)
      clear hin1 hin2 hdx_eq hdx1_eq hdx2_eq hm
      have hv₁ : v₁ % 4 = 1 := ha.1
      have hi₁ : i₁ % 4 = 1 := ha.2.1
      have hv₂ : v₂ % 4 = 1 := hb.1
      have hi₂ : i₂ % 4 = 1 := hb.2.1
      have hdivx : 1 + 2 * (i₁ / 4) + 3 * (v₁ / 4) = 1 + 2 * (i₂ / 4) + 3 * (v₂ / 4) := by omega
      have hlt : v₁ / 4 + i₁ / 4 < v₁ + i₁ := by omega
      have hrec := ih (v₁ / 4 + i₁ / 4) hlt (v₁ / 4) (i₁ / 4) (v₂ / 4) (i₂ / 4)
        rfl ha.2.2.1 hb.2.2.1 hdivx ha.2.2.2 hb.2.2.2
      exact ⟨by rw [← Nat.div_add_mod v₁ 4, ← Nat.div_add_mod v₂ 4, hrec.1, hv₁, hv₂],
             by rw [← Nat.div_add_mod i₁ 4, ← Nat.div_add_mod i₂ 4, hrec.2, hi₁, hi₂]⟩
    · have hv1z := hin1.2.2 (Or.inr (hdx1_eq.trans hm))
      have hv2z := hin2.2.2 (Or.inr ((hdx2_eq.trans hdx_eq.symm).trans hm))
      clear hin1 hin2 ih hdx_eq hdx1_eq hdx2_eq hm
      omega

private def t3Wit (x : ℕ) : ℕ × ℕ :=
  if x % 2 = 1 then (0, x / 2)
  else if x = 0 then (0, 0)
  else
    let p := t3Wit (x / 4)
    (4 * p.1 + 1, 4 * p.2 + (x % 4) / 2)
termination_by x
decreasing_by omega

private lemma t3Wit_spec : ∀ x : ℕ, 0 < eCode x →
    let p := t3Wit x
    p.1 ≤ x ∧ p.2 ≤ x ∧ (p.2 &&& (2 * p.1)) = 0 ∧
      1 + 2 * p.2 + 3 * p.1 = x ∧ 2 * p.2 + p.1 = fromCode (eCode x - 1) (oCode x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have hxne : x ≠ 0 := by rintro rfl; rw [eCode_zero] at hx; omega
    by_cases hodd : x % 2 = 1
    · have htw : t3Wit x = (0, x / 2) := by rw [t3Wit]; simp [hodd]
      rw [htw]
      have he_eq : eCode x = 2 * eCode (x / 4) + 1 := by rw [eCode_div4, hodd]; omega
      have hed : eCode x - 1 = 2 * eCode (x / 4) := by omega
      have ho_eq : oCode x = (x / 2) % 2 + 2 * oCode (x / 4) := oCode_div4 x
      have hx2_lt : x / 2 ≤ x := by omega
      have hfcr : fromCode (2 * eCode (x / 4)) ((x / 2) % 2 + 2 * oCode (x / 4)) = x / 2 * 2 := by
        -- Wait: 2 * (x / 2) = x - 1, we want 2 * (x / 2) + 0 = x - 1 = 2 * (x/2)
        -- Actually fromCode (2 * e4) ((x/2)%2 + 2 * o4):
        -- LSBs are 0 and (x/2)%2, so = 2 * ((x/2)%2) + 4 * fromCode e4 o4 = 2 * ((x/2)%2) + 4 * (x/4) = 2 * (x/2)!
        by_cases h0 : 2 * eCode (x / 4) = 0 ∧ (x / 2) % 2 + 2 * oCode (x / 4) = 0
        · have hx4_e : eCode (x / 4) = 0 := by omega
          have hx4_o : oCode (x / 4) = 0 := by omega
          have hx4_0 : x / 4 = 0 := eCode_oCode_injective (hx4_e.trans eCode_zero.symm) (hx4_o.trans oCode_zero.symm)
          have hfm : fromCode 0 0 = 0 := by rw [fromCode]; simp
          rw [h0.1, h0.2, hfm]
          omega
        · conv_lhs => rw [fromCode]
          simp only [h0, ↓reduceIte]
          have hm1 : (2 * eCode (x / 4)) % 2 = 0 := by omega
          have hm2 : ((x / 2) % 2 + 2 * oCode (x / 4)) % 2 = (x / 2) % 2 := by omega
          have hd1 : (2 * eCode (x / 4)) / 2 = eCode (x / 4) := by omega
          have hd2 : ((x / 2) % 2 + 2 * oCode (x / 4)) / 2 = oCode (x / 4) := by omega
          rw [hm1, hm2, hd1, hd2, fromCode_eCode_oCode]
          omega
      refine ⟨by omega, hx2_lt, by simp, by omega, ?_⟩
      rw [hed, ho_eq, hfcr]
      omega
    · have htw : t3Wit x = (4 * (t3Wit (x / 4)).1 + 1, 4 * (t3Wit (x / 4)).2 + (x % 4) / 2) := by
        conv_lhs => rw [t3Wit]
        simp [hodd, hxne]
      have hx_div4_e : 0 < eCode (x / 4) := by
        rw [eCode_div4] at hx
        omega
      have hih := ih (x / 4) (by omega) hx_div4_e
      dsimp only at hih
      rw [htw]
      have hx2 : x % 2 = 0 := by omega
      have he_eq : eCode x = 2 * eCode (x / 4) := by rw [eCode_div4, hx2, zero_add]
      have he1 : eCode x - 1 = 2 * (eCode (x / 4) - 1) + 1 := by omega
      have ho_eq : oCode x = (x / 2) % 2 + 2 * oCode (x / 4) := oCode_div4 x
      have hfc0 : ¬ (2 * (eCode (x / 4) - 1) + 1 = 0 ∧ (x / 2) % 2 + 2 * oCode (x / 4) = 0) := by omega
      have hfc : fromCode (eCode x - 1) (oCode x) =
          1 + 2 * ((x / 2) % 2) + 4 * fromCode (eCode (x / 4) - 1) (oCode (x / 4)) := by
        rw [he1, ho_eq]
        conv_lhs => rw [fromCode]
        simp only [hfc0, ↓reduceIte]
        have hm1 : (2 * (eCode (x / 4) - 1) + 1) % 2 = 1 := by omega
        have hm2 : ((x / 2) % 2 + 2 * oCode (x / 4)) % 2 = (x / 2) % 2 := by omega
        have hd1 : (2 * (eCode (x / 4) - 1) + 1) / 2 = eCode (x / 4) - 1 := by omega
        have hd2 : ((x / 2) % 2 + 2 * oCode (x / 4)) / 2 = oCode (x / 4) := by omega
        rw [hm1, hm2, hd1, hd2]
      have hland : ((4 * (t3Wit (x / 4)).2 + (x % 4) / 2) &&& (2 * (4 * (t3Wit (x / 4)).1 + 1))) = 0 := by
        rw [land_eq_zero_iff_mod4_div4]
        have hm1 : (4 * (t3Wit (x / 4)).2 + (x % 4) / 2) % 4 = (x % 4) / 2 := by omega
        have hd1 : (4 * (t3Wit (x / 4)).2 + (x % 4) / 2) / 4 = (t3Wit (x / 4)).2 := by omega
        have hm2 : (2 * (4 * (t3Wit (x / 4)).1 + 1)) % 4 = 2 := by omega
        have hd2 : (2 * (4 * (t3Wit (x / 4)).1 + 1)) / 4 = 2 * (t3Wit (x / 4)).1 := by omega
        rw [hm1, hm2, hd1, hd2]
        refine ⟨?_, hih.2.2.1⟩
        have hq : (x % 4) / 2 = 0 ∨ (x % 4) / 2 = 1 := by omega
        rcases hq with hq | hq <;> rw [hq] <;> decide
      have h1 : 4 * (t3Wit (x / 4)).1 + 1 ≤ x := by omega
      have h2 : 4 * (t3Wit (x / 4)).2 + (x % 4) / 2 ≤ x := by omega
      have h4 : 1 + 2 * (4 * (t3Wit (x / 4)).2 + (x % 4) / 2) + 3 * (4 * (t3Wit (x / 4)).1 + 1) = x := by omega
      have h5 : 2 * (4 * (t3Wit (x / 4)).2 + (x % 4) / 2) + (4 * (t3Wit (x / 4)).1 + 1) =
          fromCode (eCode x - 1) (oCode x) := by
        rw [hfc, ← hih.2.2.2.2]
        omega
      exact ⟨h1, h2, hland, h4, h5⟩

/- ### 17-state T5 Base-4 Lex DP -/

private def t5Reach (cx ck : Fin 6) (cy : Fin 2) : Bool :=
  match cx.val, ck.val, cy.val with
  | 0, 0, 0 => true
  | 0, 1, 0 => true
  | 1, 1, 0 => true
  | 1, 1, 1 => true
  | 1, 2, 0 => true
  | 2, 2, 0 => true
  | 2, 2, 1 => true
  | 2, 3, 0 => true
  | 3, 3, 0 => true
  | 3, 3, 1 => true
  | 3, 4, 0 => true
  | 3, 4, 1 => true
  | 4, 4, 0 => true
  | 4, 4, 1 => true
  | 4, 5, 0 => true
  | 4, 5, 1 => true
  | 5, 5, 1 => true
  | _, _, _ => false

private def t5DP (cx ck : Fin 6) (cy : Fin 2) : ℤ × ℤ :=
  match cx.val, ck.val, cy.val with
  | 0, 0, 0 => (0, 0)
  | 0, 1, 0 => (0, 0)
  | 1, 1, 0 => (1, 0)
  | 1, 1, 1 => (0, 0)
  | 1, 2, 0 => (0, 1)
  | 2, 2, 0 => (1, 1)
  | 2, 2, 1 => (0, 1)
  | 2, 3, 0 => (1, 1)
  | 3, 3, 0 => (1, 2)
  | 3, 3, 1 => (1, 1)
  | 3, 4, 0 => (1, 0)
  | 3, 4, 1 => (1, -1)
  | 4, 4, 0 => (2, 0)
  | 4, 4, 1 => (1, 0)
  | 4, 5, 0 => (2, 0)
  | 4, 5, 1 => (1, 0)
  | 5, 5, 1 => (2, 0)
  | _, _, _ => (0, 0)

private def t5Step (cx ck : Fin 6) (cy : Fin 2) (dm ds : Fin 4) :
    Option ((Fin 6 × Fin 6 × Fin 2) × ℤ × ℤ) :=
  let sk := 6 * dm.val + ck.val
  let dk := sk % 4
  if (ds.val &&& dk) != 0 then none
  else
    let sx := 5 * dm.val + ds.val + cx.val
    let sy := dm.val + ds.val + cy.val
    let ncx := sx / 4
    let nck := sk / 4
    let ncy := sy / 4
    if h : ncx < 6 ∧ nck < 6 ∧ ncy < 2 then
      let dw := dW4 (sx % 4) - dW4 (sy % 4)
      let do_ := dO4 (sx % 4) - dO4 (sy % 4)
      some ((⟨ncx, h.1⟩, ⟨nck, h.2.1⟩, ⟨ncy, h.2.2⟩), dw, do_)
    else none

private def t5CheckState (cx ck : Fin 6) (cy : Fin 2) : Bool :=
  if !t5Reach cx ck cy then true
  else
    let baseOk := lexLEb (t5DP cx ck cy) ((wCodeSmall cx.val : ℤ) - (wCodeSmall cy.val : ℤ), (oCodeSmall cx.val : ℤ) - (oCodeSmall cy.val : ℤ))
    let stepOk := (List.finRange 4).all fun dm =>
      (List.finRange 4).all fun ds =>
        match t5Step cx ck cy dm ds with
        | none => true
        | some ((ncx, nck, ncy), dw, do_) =>
            t5Reach ncx nck ncy &&
            lexLEb (t5DP cx ck cy) (dw + 2 * (t5DP ncx nck ncy).1, do_ + 2 * (t5DP ncx nck ncy).2)
    baseOk && stepOk

private lemma t5DP_ok :
    (List.finRange 6).all (fun cx =>
      (List.finRange 6).all (fun ck =>
        (List.finRange 2).all (fun cy => t5CheckState cx ck cy))) = true := by
  decide

private def t5Tight000b : Bool :=
  (List.finRange 4).all fun dm => (List.finRange 4).all fun ds =>
    match t5Step ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dm ds with
    | none => true
    | some ((ncx, nck, ncy), dw, do_) =>
        !((dw + 2 * (t5DP ncx nck ncy).1 == 0) && (do_ + 2 * (t5DP ncx nck ncy).2 == 0)) ||
          (dm.val == 0 && (ncx.val == 0 && (nck.val == 0 && ncy.val == 0)))

private lemma t5Tight000_ok : t5Tight000b = true := by decide

private lemma t5Tight_000 (dm ds : Fin 4)
    {ncx nck : Fin 6} {ncy : Fin 2} {dw do_ : ℤ}
    (hstep : t5Step ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ dm ds = some ((ncx, nck, ncy), dw, do_))
    (hcand : (dw + 2 * (t5DP ncx nck ncy).1, do_ + 2 * (t5DP ncx nck ncy).2) = (0, 0)) :
    dm.val = 0 ∧ ncx.val = 0 ∧ nck.val = 0 ∧ ncy.val = 0 := by
  have h := t5Tight000_ok
  simp only [t5Tight000b, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h dm ds
  rw [hstep] at h1
  have hf : dw + 2 * (t5DP ncx nck ncy).1 = 0 := congr_arg Prod.fst hcand
  have hs : do_ + 2 * (t5DP ncx nck ncy).2 = 0 := congr_arg Prod.snd hcand
  simp only [hf, hs, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

private def t5Tight220b : Bool :=
  (List.finRange 4).all fun dm => (List.finRange 4).all fun ds =>
    match t5Step ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ dm ds with
    | none => true
    | some ((ncx, nck, ncy), dw, do_) =>
        !((dw + 2 * (t5DP ncx nck ncy).1 == 1) && (do_ + 2 * (t5DP ncx nck ncy).2 == 1)) ||
          let dx := (5 * dm.val + ds.val + 2) % 4
          ((!(dx == 0) || (dm.val == 1 && (ds.val == 1 && (ncx.val == 2 && (nck.val == 2 && ncy.val == 0))))) &&
           ((!(dx == 1) || (dm.val == 1 && (ds.val == 2 && (ncx.val == 2 && (nck.val == 2 && ncy.val == 0))))) &&
            (!(dx == 2 || dx == 3) || (dm.val == 0 && (ncx.val == 0 && (nck.val == 0 && ncy.val == 0))))))

private lemma t5Tight220_ok : t5Tight220b = true := by decide

private lemma t5Tight_220 (dm ds : Fin 4)
    {ncx nck : Fin 6} {ncy : Fin 2} {dw do_ : ℤ}
    (hstep : t5Step ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ dm ds = some ((ncx, nck, ncy), dw, do_))
    (hcand : (dw + 2 * (t5DP ncx nck ncy).1, do_ + 2 * (t5DP ncx nck ncy).2) = (1, 1)) :
    let dx := (5 * dm.val + ds.val + 2) % 4
    (dx = 0 → dm.val = 1 ∧ ds.val = 1 ∧ ncx.val = 2 ∧ nck.val = 2 ∧ ncy.val = 0) ∧
    (dx = 1 → dm.val = 1 ∧ ds.val = 2 ∧ ncx.val = 2 ∧ nck.val = 2 ∧ ncy.val = 0) ∧
    ((dx = 2 ∨ dx = 3) → dm.val = 0 ∧ ncx.val = 0 ∧ nck.val = 0 ∧ ncy.val = 0) := by
  have h := t5Tight220_ok
  simp only [t5Tight220b, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h dm ds
  rw [hstep] at h1
  have hf : dw + 2 * (t5DP ncx nck ncy).1 = 1 := congr_arg Prod.fst hcand
  have hs : do_ + 2 * (t5DP ncx nck ncy).2 = 1 := congr_arg Prod.snd hcand
  simp only [hf, hs, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨fun hdx => ?_, fun hdx => ?_, fun hdx => ?_⟩
  · have hA := h1.1
    simp only [hdx, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hA
    exact hA
  · have hB := h1.2.1
    simp only [hdx, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hB
    exact hB
  · have hC := h1.2.2
    rcases hdx with hdx | hdx <;>
      simp only [hdx, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at hC <;>
      exact hC

private lemma t5Step_of_valid (cx ck : Fin 6) (cy : Fin 2)
    (m s : ℕ) (hreach : t5Reach cx ck cy = true)
    (hand : (s &&& (6 * m + ck.val)) = 0) :
    let dm : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩
    let ds : Fin 4 := ⟨s % 4, Nat.mod_lt _ (by decide)⟩
    let sx := 5 * dm.val + ds.val + cx.val
    let sy := dm.val + ds.val + cy.val
    let sk := 6 * dm.val + ck.val
    ∃ (ncx nck : Fin 6) (ncy : Fin 2),
      t5Step cx ck cy dm ds = some ((ncx, nck, ncy), dW4 (sx % 4) - dW4 (sy % 4), dO4 (sx % 4) - dO4 (sy % 4)) ∧
      ncx.val = sx / 4 ∧ nck.val = sk / 4 ∧ ncy.val = sy / 4 ∧
      t5Reach ncx nck ncy = true ∧
      ((s / 4) &&& (6 * (m / 4) + nck.val)) = 0 ∧
      5 * m + s + cx.val = 4 * (5 * (m / 4) + (s / 4) + ncx.val) + sx % 4 ∧
      m + s + cy.val = 4 * ((m / 4) + (s / 4) + ncy.val) + sy % 4 := by
  intro dm ds sx sy sk
  have hmod : (6 * m + ck.val) % 4 = sk % 4 := by
    have h1 : ck.val < 6 := ck.isLt
    dsimp only [sk, dm]; omega
  have hdiv : (6 * m + ck.val) / 4 = 6 * (m / 4) + sk / 4 := by
    have h1 : ck.val < 6 := ck.isLt
    dsimp only [sk, dm]; omega
  have hand4 := (land_eq_zero_iff_mod4_div4 s (6 * m + ck.val)).mp hand
  have hand_mod : (ds.val &&& (sk % 4)) = 0 := by
    rw [← hmod]; exact hand4.1
  have hlt1 : sx / 4 < 6 := by
    have h1 : dm.val < 4 := dm.isLt
    have h2 : ds.val < 4 := ds.isLt
    have h3 : cx.val < 6 := cx.isLt
    dsimp only [sx]; omega
  have hlt2 : sk / 4 < 6 := by
    have h1 : dm.val < 4 := dm.isLt
    have h3 : ck.val < 6 := ck.isLt
    dsimp only [sk]; omega
  have hlt3 : sy / 4 < 2 := by
    have h1 : dm.val < 4 := dm.isLt
    have h2 : ds.val < 4 := ds.isLt
    have h3 : cy.val < 2 := cy.isLt
    dsimp only [sy]; omega
  let ncx : Fin 6 := ⟨sx / 4, hlt1⟩
  let nck : Fin 6 := ⟨sk / 4, hlt2⟩
  let ncy : Fin 2 := ⟨sy / 4, hlt3⟩
  have hstep : t5Step cx ck cy dm ds =
      some ((ncx, nck, ncy), dW4 (sx % 4) - dW4 (sy % 4), dO4 (sx % 4) - dO4 (sy % 4)) := by
    dsimp only [t5Step]
    have hne : ¬ ((ds.val &&& (6 * dm.val + ck.val) % 4 != 0) = true) := by
      rw [bne_iff_ne, ne_eq, not_not]
      exact hand_mod
    rw [if_neg hne, dif_pos ⟨hlt1, hlt2, hlt3⟩]
  have hchk := t5DP_ok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hcs := hchk cx ck cy
  simp only [t5CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hcs
  have hst := hcs.2 dm ds
  rw [hstep] at hst
  simp only [Bool.and_eq_true] at hst
  refine ⟨ncx, nck, ncy, hstep, rfl, rfl, rfl, hst.1, ?_, ?_, ?_⟩
  · rw [← hdiv]; exact hand4.2
  · dsimp only [sx, dm, ds, ncx]; omega
  · dsimp only [sy, dm, ds, ncy]; omega

private lemma t5_lex_bound_gen :
    ∀ t cx ck cy m s : ℕ, (hcx : cx < 6) → (hck : ck < 6) → (hcy : cy < 2) →
      m + s = t → t5Reach ⟨cx, hcx⟩ ⟨ck, hck⟩ ⟨cy, hcy⟩ = true →
      (s &&& (6 * m + ck)) = 0 →
      lexLE (t5DP ⟨cx, hcx⟩ ⟨ck, hck⟩ ⟨cy, hcy⟩)
        ((wCode (5 * m + s + cx) : ℤ) - (wCode (m + s + cy) : ℤ),
         (oCode (5 * m + s + cx) : ℤ) - (oCode (m + s + cy) : ℤ)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro cx ck cy m s hcx hck hcy hsum hreach hand
    subst hsum
    by_cases hm0 : m = 0 ∧ s = 0
    · simp only [hm0.1, hm0.2, mul_zero, zero_add]
      have hchk := t5DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨cx, hcx⟩ ⟨ck, hck⟩ ⟨cy, hcy⟩
      simp only [t5CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, lexLEb_eq_true] at hcs
      rw [wCode_lt16 cx (by omega), wCode_lt16 cy (by omega), oCode_lt16 cx (by omega), oCode_lt16 cy (by omega)]
      exact hcs.1
    · obtain ⟨ncx, nck, ncy, hstep, hncx, hckx, hncy, hnr, hnhand, _, _⟩ :=
        t5Step_of_valid ⟨cx, hcx⟩ ⟨ck, hck⟩ ⟨cy, hcy⟩ m s hreach hand
      have hchk := t5DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨cx, hcx⟩ ⟨ck, hck⟩ ⟨cy, hcy⟩
      simp only [t5CheckState, hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
      have hloc := hcs.2 ⟨m % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩
      rw [hstep] at hloc
      simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
      have hlt : m / 4 + s / 4 < m + s := by omega
      have hih := ih (m / 4 + s / 4) hlt ncx.val nck.val ncy.val (m / 4) (s / 4)
        ncx.isLt nck.isLt ncy.isLt rfl (by simpa using hnr) (by simpa using hnhand)
      have hstep_lift := lexLE_add_two_mul
        (dW4 ((5 * (m % 4) + (s % 4) + cx) % 4) - dW4 (((m % 4) + (s % 4) + cy) % 4))
        (dO4 ((5 * (m % 4) + (s % 4) + cx) % 4) - dO4 (((m % 4) + (s % 4) + cy) % 4))
        hih
      dsimp only at hncx hncy
      have hx_mod4 : (5 * m + s + cx) % 4 = (5 * (m % 4) + (s % 4) + cx) % 4 := by omega
      have hx_div4 : (5 * m + s + cx) / 4 = 5 * (m / 4) + (s / 4) + ncx.val := by rw [hncx]; omega
      have hy_mod4 : (m + s + cy) % 4 = ((m % 4) + (s % 4) + cy) % 4 := by omega
      have hy_div4 : (m + s + cy) / 4 = (m / 4) + (s / 4) + ncy.val := by rw [hncy]; omega
      have hcomb := lexLE_trans hloc.2 hstep_lift
      have heq : (dW4 ((5 * (m % 4) + (s % 4) + cx) % 4) - dW4 (((m % 4) + (s % 4) + cy) % 4) +
            2 * ((wCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (wCode ((m / 4) + (s / 4) + ncy.val) : ℤ)),
           dO4 ((5 * (m % 4) + (s % 4) + cx) % 4) - dO4 (((m % 4) + (s % 4) + cy) % 4) +
            2 * ((oCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (oCode ((m / 4) + (s / 4) + ncy.val) : ℤ))) =
          ((wCode (5 * m + s + cx) : ℤ) - (wCode (m + s + cy) : ℤ),
           (oCode (5 * m + s + cx) : ℤ) - (oCode (m + s + cy) : ℤ)) := by
        rw [wCode_mod4_int (5 * m + s + cx), wCode_mod4_int (m + s + cy),
          oCode_mod4_int (5 * m + s + cx), oCode_mod4_int (m + s + cy),
          hx_mod4, hx_div4, hy_mod4, hy_div4]
        ext <;> simp <;> ring
      rw [heq] at hcomb
      exact hcomb

private lemma t5_lex_bound {m s : ℕ} (hand : (s &&& (6 * m + 2)) = 0) :
    lexLE (1, 1)
      ((wCode (5 * m + s + 2) : ℤ) - (wCode (m + s) : ℤ),
       (oCode (5 * m + s + 2) : ℤ) - (oCode (m + s) : ℤ)) := by
  have h := t5_lex_bound_gen (m + s) 2 2 0 m s (by decide) (by decide) (by decide) rfl (by decide) hand
  have ht : t5DP ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = (1, 1) := rfl
  rw [ht, add_zero] at h
  exact h

private lemma t5_zero_m :
    ∀ t m s : ℕ, m + s = t → (s &&& (6 * m)) = 0 →
      ((wCode (5 * m + s) : ℤ) - (wCode (m + s) : ℤ),
       (oCode (5 * m + s) : ℤ) - (oCode (m + s) : ℤ)) = (0, 0) →
      m = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro m s hsum hand htight
    subst hsum
    by_cases hm0 : m = 0 ∧ s = 0
    · exact hm0.1
    · obtain ⟨ncx, nck, ncy, hstep, hncx, _, hncy, hnr, hnhand, _, _⟩ :=
        t5Step_of_valid ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ m s (by decide) (by simpa using hand)
      have hih_le := t5_lex_bound_gen (m / 4 + s / 4) ncx.val nck.val ncy.val (m / 4) (s / 4)
        ncx.isLt nck.isLt ncy.isLt rfl (by simpa using hnr) (by simpa using hnhand)
      have hchk := t5DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      simp only [t5CheckState, show t5Reach ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = true by decide,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
      have hloc := hcs.2 ⟨m % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩
      rw [hstep] at hloc
      simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
      have hdp0 : t5DP ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = (0, 0) := rfl
      rw [hdp0] at hloc
      dsimp only at hncx hncy
      have hx_mod4 : (5 * m + s + 0) % 4 = (5 * (m % 4) + (s % 4) + 0) % 4 := by omega
      have hx_div4 : (5 * m + s + 0) / 4 = 5 * (m / 4) + (s / 4) + ncx.val := by rw [hncx]; omega
      have hy_mod4 : (m + s + 0) % 4 = ((m % 4) + (s % 4) + 0) % 4 := by omega
      have hy_div4 : (m + s + 0) / 4 = (m / 4) + (s / 4) + ncy.val := by rw [hncy]; omega
      have hdecomp :
          (dW4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * ((wCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (wCode ((m / 4) + (s / 4) + ncy.val) : ℤ)),
           dO4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * ((oCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (oCode ((m / 4) + (s / 4) + ncy.val) : ℤ))) =
          (0, 0) := by
        rw [← htight, wCode_mod4_int (5 * m + s), wCode_mod4_int (m + s),
          oCode_mod4_int (5 * m + s), oCode_mod4_int (m + s)]
        have hx1 : (5 * m + s) % 4 = (5 * (m % 4) + (s % 4) + 0) % 4 := by omega
        have hx2 : (5 * m + s) / 4 = 5 * (m / 4) + (s / 4) + ncx.val := by simpa using hx_div4
        have hy1 : (m + s) % 4 = ((m % 4) + (s % 4) + 0) % 4 := by omega
        have hy2 : (m + s) / 4 = (m / 4) + (s / 4) + ncy.val := by simpa using hy_div4
        rw [hx1, hx2, hy1, hy2]
        ext <;> simp <;> ring
      have hstep_lift := lexLE_add_two_mul
        (dW4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4))
        (dO4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4))
        hih_le
      rw [hdecomp] at hstep_lift
      have hcand0 :
          (dW4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * (t5DP ncx nck ncy).1,
           dO4 ((5 * (m % 4) + (s % 4) + 0) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * (t5DP ncx nck ncy).2) = (0, 0) :=
        (lexLE_antisymm hloc.2 hstep_lift).symm
      have hndp : t5DP ncx nck ncy =
          ((wCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (wCode ((m / 4) + (s / 4) + ncy.val) : ℤ),
           (oCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (oCode ((m / 4) + (s / 4) + ncy.val) : ℤ)) := by
        have h1 := hcand0
        have h2 := hdecomp
        ext <;> [ (have := congr_arg Prod.fst h1; have := congr_arg Prod.fst h2; simp at *; omega);
                  (have := congr_arg Prod.snd h1; have := congr_arg Prod.snd h2; simp at *; omega) ]
      have ht' := t5Tight_000 ⟨m % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩ hstep hcand0
      have hnc0 : ncx.val = 0 := ht'.2.1
      have hnk0 : nck.val = 0 := ht'.2.2.1
      have hny0 : ncy.val = 0 := ht'.2.2.2
      have hndp0 : t5DP ncx nck ncy = (0, 0) := by
        have : ncx = ⟨0, by decide⟩ := Fin.ext hnc0
        have : nck = ⟨0, by decide⟩ := Fin.ext hnk0
        have : ncy = ⟨0, by decide⟩ := Fin.ext hny0
        simp [t5DP, ‹ncx = _›, ‹nck = _›, ‹ncy = _›]
      rw [hnc0, hny0, add_zero, add_zero] at hndp
      have hmdiv := ih (m / 4 + s / 4) (by omega) (m / 4) (s / 4) rfl
        (by simpa [hnk0] using hnhand) (hndp.symm.trans hndp0)
      omega

private lemma t5_tight_unique :
    ∀ t m₁ s₁ m₂ s₂ : ℕ, m₁ + s₁ = t →
      (s₁ &&& (6 * m₁ + 2)) = 0 → (s₂ &&& (6 * m₂ + 2)) = 0 →
      5 * m₁ + s₁ + 2 = 5 * m₂ + s₂ + 2 →
      ((wCode (5 * m₁ + s₁ + 2) : ℤ) - (wCode (m₁ + s₁) : ℤ),
       (oCode (5 * m₁ + s₁ + 2) : ℤ) - (oCode (m₁ + s₁) : ℤ)) = (1, 1) →
      ((wCode (5 * m₂ + s₂ + 2) : ℤ) - (wCode (m₂ + s₂) : ℤ),
       (oCode (5 * m₂ + s₂ + 2) : ℤ) - (oCode (m₂ + s₂) : ℤ)) = (1, 1) →
      m₁ = m₂ := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro m₁ s₁ m₂ s₂ hsum hand1 hand2 heqx ht1 ht2
    subst hsum
    have htight_info : ∀ m s : ℕ, (s &&& (6 * m + 2)) = 0 →
        ((wCode (5 * m + s + 2) : ℤ) - (wCode (m + s) : ℤ),
         (oCode (5 * m + s + 2) : ℤ) - (oCode (m + s) : ℤ)) = (1, 1) →
        (((5 * (m % 4) + (s % 4) + 2) % 4 = 0 → m % 4 = 1 ∧ s % 4 = 1 ∧
            ((s / 4) &&& (6 * (m / 4) + 2)) = 0 ∧
            ((wCode (5 * (m / 4) + (s / 4) + 2) : ℤ) - (wCode (m / 4 + s / 4) : ℤ),
             (oCode (5 * (m / 4) + (s / 4) + 2) : ℤ) - (oCode (m / 4 + s / 4) : ℤ)) = (1, 1)) ∧
         ((5 * (m % 4) + (s % 4) + 2) % 4 = 1 → m % 4 = 1 ∧ s % 4 = 2 ∧
            ((s / 4) &&& (6 * (m / 4) + 2)) = 0 ∧
            ((wCode (5 * (m / 4) + (s / 4) + 2) : ℤ) - (wCode (m / 4 + s / 4) : ℤ),
             (oCode (5 * (m / 4) + (s / 4) + 2) : ℤ) - (oCode (m / 4 + s / 4) : ℤ)) = (1, 1)) ∧
         (((5 * (m % 4) + (s % 4) + 2) % 4 = 2 ∨ (5 * (m % 4) + (s % 4) + 2) % 4 = 3) → m = 0)) := by
      intro m s hand ht
      obtain ⟨ncx, nck, ncy, hstep, hncx, _, hncy, hnr, hnhand, _, _⟩ :=
        t5Step_of_valid ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ m s (by decide) hand
      have hih_le := t5_lex_bound_gen (m / 4 + s / 4) ncx.val nck.val ncy.val (m / 4) (s / 4)
        ncx.isLt nck.isLt ncy.isLt rfl (by simpa using hnr) (by simpa using hnhand)
      have hchk := t5DP_ok
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
      have hcs := hchk ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      simp only [t5CheckState, show t5Reach ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = true by decide,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, lexLEb_eq_true] at hcs
      have hloc := hcs.2 ⟨m % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩
      rw [hstep] at hloc
      simp only [Bool.and_eq_true, lexLEb_eq_true] at hloc
      have hdp22 : t5DP ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = (1, 1) := rfl
      rw [hdp22] at hloc
      dsimp only at hncx hncy
      have hx_mod4 : (5 * m + s + 2) % 4 = (5 * (m % 4) + (s % 4) + 2) % 4 := by omega
      have hx_div4 : (5 * m + s + 2) / 4 = 5 * (m / 4) + (s / 4) + ncx.val := by rw [hncx]; omega
      have hy_mod4 : (m + s) % 4 = ((m % 4) + (s % 4) + 0) % 4 := by omega
      have hy_div4 : (m + s) / 4 = (m / 4) + (s / 4) + ncy.val := by rw [hncy]; omega
      have hdecomp :
          (dW4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * ((wCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (wCode ((m / 4) + (s / 4) + ncy.val) : ℤ)),
           dO4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * ((oCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (oCode ((m / 4) + (s / 4) + ncy.val) : ℤ))) =
          (1, 1) := by
        rw [← ht, wCode_mod4_int (5 * m + s + 2), wCode_mod4_int (m + s),
          oCode_mod4_int (5 * m + s + 2), oCode_mod4_int (m + s),
          hx_mod4, hx_div4, hy_mod4, hy_div4]
        ext <;> simp <;> ring
      have hstep_lift := lexLE_add_two_mul
        (dW4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4))
        (dO4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4))
        hih_le
      rw [hdecomp] at hstep_lift
      have hcand11 :
          (dW4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dW4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * (t5DP ncx nck ncy).1,
           dO4 ((5 * (m % 4) + (s % 4) + 2) % 4) - dO4 (((m % 4) + (s % 4) + 0) % 4) +
            2 * (t5DP ncx nck ncy).2) = (1, 1) :=
        (lexLE_antisymm hloc.2 hstep_lift).symm
      have hndp : t5DP ncx nck ncy =
          ((wCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (wCode ((m / 4) + (s / 4) + ncy.val) : ℤ),
           (oCode (5 * (m / 4) + (s / 4) + ncx.val) : ℤ) - (oCode ((m / 4) + (s / 4) + ncy.val) : ℤ)) := by
        have h1 := hcand11
        have h2 := hdecomp
        ext <;> [ (have := congr_arg Prod.fst h1; have := congr_arg Prod.fst h2; simp at *; omega);
                  (have := congr_arg Prod.snd h1; have := congr_arg Prod.snd h2; simp at *; omega) ]
      have hti' := t5Tight_220 ⟨m % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩ hstep hcand11
      dsimp only at hti'
      refine ⟨?_, ?_, ?_⟩
      · intro hdx0
        have ha := hti'.1 hdx0
        have hnc2 : ncx.val = 2 := ha.2.2.1
        have hnk2 : nck.val = 2 := ha.2.2.2.1
        have hny0 : ncy.val = 0 := ha.2.2.2.2
        have hndp11 : t5DP ncx nck ncy = (1, 1) := by
          have : ncx = ⟨2, by decide⟩ := Fin.ext hnc2
          have : nck = ⟨2, by decide⟩ := Fin.ext hnk2
          have : ncy = ⟨0, by decide⟩ := Fin.ext hny0
          simp [t5DP, ‹ncx = _›, ‹nck = _›, ‹ncy = _›]
        refine ⟨ha.1, ha.2.1, by simpa [hnk2] using hnhand, ?_⟩
        rw [hnc2, hny0, add_zero] at hndp
        exact hndp.symm.trans hndp11
      · intro hdx1
        have ha := hti'.2.1 hdx1
        have hnc2 : ncx.val = 2 := ha.2.2.1
        have hnk2 : nck.val = 2 := ha.2.2.2.1
        have hny0 : ncy.val = 0 := ha.2.2.2.2
        have hndp11 : t5DP ncx nck ncy = (1, 1) := by
          have : ncx = ⟨2, by decide⟩ := Fin.ext hnc2
          have : nck = ⟨2, by decide⟩ := Fin.ext hnk2
          have : ncy = ⟨0, by decide⟩ := Fin.ext hny0
          simp [t5DP, ‹ncx = _›, ‹nck = _›, ‹ncy = _›]
        refine ⟨ha.1, ha.2.1, by simpa [hnk2] using hnhand, ?_⟩
        rw [hnc2, hny0, add_zero] at hndp
        exact hndp.symm.trans hndp11
      · intro hdx23
        have hfin := hti'.2.2 hdx23
        have hndp0 : t5DP ncx nck ncy = (0, 0) := by
          have : ncx = ⟨0, by decide⟩ := Fin.ext hfin.2.1
          have : nck = ⟨0, by decide⟩ := Fin.ext hfin.2.2.1
          have : ncy = ⟨0, by decide⟩ := Fin.ext hfin.2.2.2
          simp [t5DP, ‹ncx = _›, ‹nck = _›, ‹ncy = _›]
        rw [hfin.2.1, hfin.2.2.2, add_zero, add_zero] at hndp
        have hmdiv := t5_zero_m (m / 4 + s / 4) (m / 4) (s / 4) rfl
          (by simpa [hfin.2.2.1] using hnhand) (hndp.symm.trans hndp0)
        omega
    have hin1 := htight_info m₁ s₁ hand1 ht1
    have hin2 := htight_info m₂ s₂ hand2 ht2
    have hdx_eq : (5 * m₁ + s₁ + 2) % 4 = (5 * m₂ + s₂ + 2) % 4 := congr_arg (· % 4) heqx
    have hdx1_eq : (5 * (m₁ % 4) + (s₁ % 4) + 2) % 4 = (5 * m₁ + s₁ + 2) % 4 := by omega
    have hdx2_eq : (5 * (m₂ % 4) + (s₂ % 4) + 2) % 4 = (5 * m₂ + s₂ + 2) % 4 := by omega
    rcases show (5 * m₁ + s₁ + 2) % 4 = 0 ∨ (5 * m₁ + s₁ + 2) % 4 = 1 ∨
        (5 * m₁ + s₁ + 2) % 4 = 2 ∨ (5 * m₁ + s₁ + 2) % 4 = 3 by omega with
      hm | hm | hm | hm
    · have ha := hin1.1 (by omega)
      have hb := hin2.1 (by omega)
      have hdivx : 5 * (m₁ / 4) + (s₁ / 4) + 2 = 5 * (m₂ / 4) + (s₂ / 4) + 2 := by omega
      have hlt : m₁ / 4 + s₁ / 4 < m₁ + s₁ := by omega
      have hrec := ih (m₁ / 4 + s₁ / 4) hlt (m₁ / 4) (s₁ / 4) (m₂ / 4) (s₂ / 4)
        rfl ha.2.2.1 hb.2.2.1 hdivx ha.2.2.2 hb.2.2.2
      omega
    · have ha := hin1.2.1 (by omega)
      have hb := hin2.2.1 (by omega)
      have hdivx : 5 * (m₁ / 4) + (s₁ / 4) + 2 = 5 * (m₂ / 4) + (s₂ / 4) + 2 := by omega
      have hlt : m₁ / 4 + s₁ / 4 < m₁ + s₁ := by omega
      have hrec := ih (m₁ / 4 + s₁ / 4) hlt (m₁ / 4) (s₁ / 4) (m₂ / 4) (s₂ / 4)
        rfl ha.2.2.1 hb.2.2.1 hdivx ha.2.2.2 hb.2.2.2
      omega
    · have hm1z := hin1.2.2 (Or.inl (by omega))
      have hm2z := hin2.2.2 (Or.inl (by omega))
      omega
    · have hm1z := hin1.2.2 (Or.inr (by omega))
      have hm2z := hin2.2.2 (Or.inr (by omega))
      omega

private def t5Wit (x : ℕ) : ℕ :=
  if 2 ≤ x % 4 then 0
  else if x = 0 then 0
  else 4 * t5Wit (x / 4) + 1
termination_by x
decreasing_by omega

private lemma t5Wit_spec : ∀ x : ℕ, 0 < oCode x →
    let m := t5Wit x
    5 * m + 2 ≤ x ∧ ((x - 5 * m - 2) &&& (6 * m + 2)) = 0 ∧
      x - 4 * m - 2 = fromCode (eCode x) (oCode x - 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have hxne : x ≠ 0 := by rintro rfl; rw [oCode_zero] at hx; omega
    by_cases hge2 : 2 ≤ x % 4
    · have htw : t5Wit x = 0 := by rw [t5Wit]; simp [hge2]
      rw [htw]; dsimp only; rw [mul_zero, zero_add]
      have hle : 2 ≤ x := by omega
      have hx2d : (x / 2) % 2 = 1 := by omega
      have he_eq : eCode x = x % 2 + 2 * eCode (x / 4) := eCode_div4 x
      have ho_eq : oCode x = 2 * oCode (x / 4) + 1 := by rw [oCode_div4, hx2d]; omega
      have ho1 : oCode x - 1 = 2 * oCode (x / 4) := by omega
      have hfc : fromCode (x % 2 + 2 * eCode (x / 4)) (2 * oCode (x / 4)) = x - 2 := by
        by_cases h0 : x % 2 + 2 * eCode (x / 4) = 0 ∧ 2 * oCode (x / 4) = 0
        · have hx4_e : eCode (x / 4) = 0 := by omega
          have hx4_o : oCode (x / 4) = 0 := by omega
          have hx4_0 : x / 4 = 0 := eCode_oCode_injective (hx4_e.trans eCode_zero.symm) (hx4_o.trans oCode_zero.symm)
          have hfm : fromCode 0 0 = 0 := by rw [fromCode]; simp
          rw [h0.1, h0.2, hfm]
          omega
        · conv_lhs => rw [fromCode]
          simp only [h0, ↓reduceIte]
          have hm1 : (x % 2 + 2 * eCode (x / 4)) % 2 = x % 2 := by omega
          have hm2 : (2 * oCode (x / 4)) % 2 = 0 := by omega
          have hd1 : (x % 2 + 2 * eCode (x / 4)) / 2 = eCode (x / 4) := by omega
          have hd2 : (2 * oCode (x / 4)) / 2 = oCode (x / 4) := by omega
          rw [hm1, hm2, hd1, hd2, fromCode_eCode_oCode]
          omega
      have hland : ((x - 2) &&& 2) = 0 := by
        rw [land_eq_zero_iff_mod4_div4]
        have h4 : (2 : ℕ) / 4 = 0 := rfl
        rw [h4, Nat.and_zero]
        refine ⟨?_, rfl⟩
        have hm : (x - 2) % 4 = 0 ∨ (x - 2) % 4 = 1 := by omega
        rcases hm with h | h <;> rw [h] <;> decide
      refine ⟨hle, hland, ?_⟩
      rw [he_eq, ho1, hfc]
      omega
    · have htw : t5Wit x = 4 * t5Wit (x / 4) + 1 := by
        conv_lhs => rw [t5Wit]
        simp [hge2, hxne]
      have hx_div4_o : 0 < oCode (x / 4) := by
        rw [oCode_div4] at hx
        have hx2d : (x / 2) % 2 = 0 := by omega
        rw [hx2d] at hx
        omega
      have hih := ih (x / 4) (by omega) hx_div4_o
      dsimp only at hih
      rw [htw]
      have h5m : 5 * (4 * t5Wit (x / 4) + 1) + 2 ≤ x := by omega
      have hx2d : (x / 2) % 2 = 0 := by omega
      have he_eq : eCode x = x % 2 + 2 * eCode (x / 4) := eCode_div4 x
      have ho_eq : oCode x = 2 * oCode (x / 4) := by rw [oCode_div4, hx2d, zero_add]
      have ho1 : oCode x - 1 = 2 * (oCode (x / 4) - 1) + 1 := by omega
      have hfc0 : ¬ (x % 2 + 2 * eCode (x / 4) = 0 ∧ 2 * (oCode (x / 4) - 1) + 1 = 0) := by omega
      have hfc : fromCode (eCode x) (oCode x - 1) =
          x % 2 + 2 + 4 * fromCode (eCode (x / 4)) (oCode (x / 4) - 1) := by
        rw [he_eq, ho1]
        conv_lhs => rw [fromCode]
        simp only [hfc0, ↓reduceIte]
        have hm1 : (x % 2 + 2 * eCode (x / 4)) % 2 = x % 2 := by omega
        have hm2 : (2 * (oCode (x / 4) - 1) + 1) % 2 = 1 := by omega
        have hd1 : (x % 2 + 2 * eCode (x / 4)) / 2 = eCode (x / 4) := by omega
        have hd2 : (2 * (oCode (x / 4) - 1) + 1) / 2 = oCode (x / 4) - 1 := by omega
        rw [hm1, hm2, hd1, hd2]
      have hland : ((x - 5 * (4 * t5Wit (x / 4) + 1) - 2) &&& (6 * (4 * t5Wit (x / 4) + 1) + 2)) = 0 := by
        rw [land_eq_zero_iff_mod4_div4]
        have hm1 : (x - 5 * (4 * t5Wit (x / 4) + 1) - 2) % 4 = (x % 4 + 1) % 4 := by omega
        have hd1 : (x - 5 * (4 * t5Wit (x / 4) + 1) - 2) / 4 = x / 4 - 5 * t5Wit (x / 4) - 2 := by omega
        have hm2 : (6 * (4 * t5Wit (x / 4) + 1) + 2) % 4 = 0 := by omega
        have hd2 : (6 * (4 * t5Wit (x / 4) + 1) + 2) / 4 = 6 * t5Wit (x / 4) + 2 := by omega
        rw [hm1, hm2, hd1, hd2, Nat.and_zero]
        exact ⟨rfl, hih.2.1⟩
      have hres : x - 4 * (4 * t5Wit (x / 4) + 1) - 2 = fromCode (eCode x) (oCode x - 1) := by
        rw [hfc, ← hih.2.2]
        omega
      exact ⟨h5m, hland, hres⟩

/- ### Filtration, heckePoly, and Annihilation -/

private def OddPoly (P : Polynomial (ZMod 2)) : Prop := ∀ n, Even n → P.coeff n = 0

private def InFilt (n : ℕ) (P : Polynomial (ZMod 2)) : Prop :=
  OddPoly P ∧ ∀ x, P.coeff (2 * x + 1) ≠ 0 → wCode x < n

private lemma OddPoly_zero : OddPoly 0 := fun _ _ => Polynomial.coeff_zero _

private lemma OddPoly_add {P Q : Polynomial (ZMod 2)} (hP : OddPoly P) (hQ : OddPoly Q) :
    OddPoly (P + Q) := fun n hn => by rw [Polynomial.coeff_add, hP n hn, hQ n hn, add_zero]

private lemma OddPoly_X_pow_odd (x : ℕ) : OddPoly (Polynomial.X ^ (2 * x + 1)) := by
  intro n hn
  rw [Polynomial.coeff_X_pow]
  rw [if_neg]
  rintro rfl
  exact Nat.not_even_iff_odd.mpr ⟨x, rfl⟩ hn

private lemma InFilt_zero_iff (P : Polynomial (ZMod 2)) : InFilt 0 P ↔ P = 0 := by
  constructor
  · rintro ⟨hodd, hflt⟩
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : Even n
    · exact hodd n hn
    · have hno : Odd n := Nat.not_even_iff_odd.mp hn
      obtain ⟨x, rfl⟩ := hno
      by_contra hne
      exact Nat.not_lt_zero _ (hflt x hne)
  · rintro rfl
    exact ⟨OddPoly_zero, fun x hx => by simp at hx⟩

private lemma InFilt_mono {n m : ℕ} (hnm : n ≤ m) {P : Polynomial (ZMod 2)} (hP : InFilt n P) :
    InFilt m P :=
  ⟨hP.1, fun x hx => lt_of_lt_of_le (hP.2 x hx) hnm⟩

private lemma InFilt_add {n : ℕ} {P Q : Polynomial (ZMod 2)} (hP : InFilt n P) (hQ : InFilt n Q) :
    InFilt n (P + Q) := by
  refine ⟨OddPoly_add hP.1 hQ.1, fun x hx => ?_⟩
  rw [Polynomial.coeff_add] at hx
  by_cases h1 : P.coeff (2 * x + 1) = 0
  · rw [h1, zero_add] at hx; exact hQ.2 x hx
  · exact hP.2 x h1

private lemma t3Poly_odd_poly (x : ℕ) : OddPoly (t3Poly (2 * x + 1)) := by
  rw [t3Poly_odd]
  intro n hn
  simp only [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun i _ => ?_
  split_ifs
  · rw [Polynomial.coeff_X_pow, if_neg]
    rintro rfl
    have he := Nat.even_iff.mp hn
    omega
  · simp

private lemma t5Poly_odd_poly (x : ℕ) : OddPoly (t5Poly (2 * x + 1)) := by
  rw [t5Poly_odd]
  intro n hn
  simp only [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs
  · rw [Polynomial.coeff_X_pow, if_neg]
    rintro rfl
    have he := Nat.even_iff.mp hn
    omega
  · simp

private lemma t3Poly_coeff_bounds (x y : ℕ) (hy : (t3Poly (2 * x + 1)).coeff (2 * y + 1) ≠ 0) :
    wCode y + 1 ≤ wCode x ∧ (wCode y + 1 = wCode x → oCode y ≤ oCode x) := by
  rw [t3Poly_odd, Polynomial.finsetSum_coeff] at hy
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [Polynomial.finsetSum_coeff] at hv
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  split_ifs at hi with hcond
  · rw [Polynomial.coeff_X_pow] at hi
    split_ifs at hi with hpow
    · have hyeq : y = 2 * i + v := by omega
      have hxeq : x = 1 + 2 * i + 3 * v := hcond.2.symm
      rw [hyeq, hxeq]
      have hlex := t3_lex_bound hcond.1
      rcases hlex with hlt | ⟨heq, hle⟩
      · constructor <;> omega
      · constructor <;> omega
    · exact absurd rfl hi
  · simp at hi

private lemma t3Poly_coeff_top (x : ℕ) (hx : 0 < eCode x) :
    (t3Poly (2 * x + 1)).coeff (2 * fromCode (eCode x - 1) (oCode x) + 1) = 1 := by
  have hws := t3Wit_spec x hx
  set v0 := (t3Wit x).1
  set i0 := (t3Wit x).2
  have hmem_v : v0 ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
  have hmem_i : i0 ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
  rw [t3Poly_odd, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  have hy_top : ((wCode (1 + 2 * i0 + 3 * v0) : ℤ) - (wCode (2 * i0 + v0) : ℤ),
      (oCode (1 + 2 * i0 + 3 * v0) : ℤ) - (oCode (2 * i0 + v0) : ℤ)) = (1, 0) := by
    rw [hws.2.2.2.1, hws.2.2.2.2, wCode, wCode,
      eCode_fromCode _ (eCode x - 1) (oCode x) rfl,
      oCode_fromCode _ (eCode x - 1) (oCode x) rfl]
    ext <;> (simp; try omega)
  have huniq : ∀ v i : ℕ, v ∈ Finset.range (x + 1) → i ∈ Finset.range (x + 1) →
      (if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
        (Polynomial.X ^ (2 * (2 * i + v) + 1) : Polynomial (ZMod 2)).coeff (2 * (2 * i0 + v0) + 1)
      else 0) = if v = v0 ∧ i = i0 then 1 else 0 := by
    intro v i _ _
    split_ifs with h1 h2 h2
    · rw [Polynomial.coeff_X_pow, if_pos (by omega)]
    · by_cases hpow : 2 * (2 * i + v) + 1 = 2 * (2 * i0 + v0) + 1
      · have hy_eq : 2 * i + v = 2 * i0 + v0 := by omega
        have hy_top2 : ((wCode (1 + 2 * i + 3 * v) : ℤ) - (wCode (2 * i + v) : ℤ),
            (oCode (1 + 2 * i + 3 * v) : ℤ) - (oCode (2 * i + v) : ℤ)) = (1, 0) := by
          rw [h1.2, ← hws.2.2.2.1, hy_eq]; exact hy_top
        have heq := t3_tight_unique (v0 + i0) v0 i0 v i rfl hws.2.2.1 h1.1
          (hws.2.2.2.1.trans h1.2.symm) hy_top hy_top2
        exfalso; exact h2 ⟨heq.1.symm, heq.2.symm⟩
      · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    · exfalso; exact h1 ⟨by rw [h2.1, h2.2]; exact hws.2.2.1, by rw [h2.1, h2.2]; exact hws.2.2.2.1⟩
    · rfl
  rw [← hws.2.2.2.2]
  have hsum : (∑ v ∈ Finset.range (x + 1), ∑ i ∈ Finset.range (x + 1),
      (if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
        (Polynomial.X ^ (2 * (2 * i + v) + 1) : Polynomial (ZMod 2))
      else 0).coeff (2 * (2 * i0 + v0) + 1)) = 1 := by
    calc
      (∑ v ∈ Finset.range (x + 1), ∑ i ∈ Finset.range (x + 1),
          (if (i &&& (2 * v)) = 0 ∧ 1 + 2 * i + 3 * v = x then
            (Polynomial.X ^ (2 * (2 * i + v) + 1) : Polynomial (ZMod 2))
          else 0).coeff (2 * (2 * i0 + v0) + 1))
          = ∑ v ∈ Finset.range (x + 1), ∑ i ∈ Finset.range (x + 1),
              if v = v0 ∧ i = i0 then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i hi => ?_
            rw [apply_ite (fun p : Polynomial (ZMod 2) => p.coeff (2 * (2 * i0 + v0) + 1)), Polynomial.coeff_zero]
            exact huniq v i hv hi
      _ = ∑ v ∈ Finset.range (x + 1), if v = v0 then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v = v0
            · subst hv; simp [hmem_i]
            · simp [hv]
      _ = 1 := by simp [hmem_v]
  simpa using hsum

private lemma t5Poly_coeff_bounds (x y : ℕ) (hy : (t5Poly (2 * x + 1)).coeff (2 * y + 1) ≠ 0) :
    wCode y + 1 ≤ wCode x ∧ (wCode y + 1 = wCode x → oCode y + 1 ≤ oCode x) := by
  rw [t5Poly_odd, Polynomial.finsetSum_coeff] at hy
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  split_ifs at hm with hcond
  · rw [Polynomial.coeff_X_pow] at hm
    split_ifs at hm with hpow
    · set s := x - 5 * m - 2
      have hxeq : x = 5 * m + s + 2 := by omega
      have hyeq : y = m + s := by omega
      rw [hxeq, hyeq]
      have hlex := t5_lex_bound hcond.2
      rcases hlex with hlt | ⟨heq, hle⟩
      · constructor <;> omega
      · constructor <;> omega
    · exact absurd rfl hm
  · simp at hm

private lemma t5Poly_coeff_top (x : ℕ) (hx : 0 < oCode x) :
    (t5Poly (2 * x + 1)).coeff (2 * fromCode (eCode x) (oCode x - 1) + 1) = 1 := by
  have hws := t5Wit_spec x hx
  set m0 := t5Wit x
  set s0 := x - 5 * m0 - 2
  have hmem_m : m0 ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
  rw [t5Poly_odd, Polynomial.finsetSum_coeff]
  have hy_top : ((wCode (5 * m0 + s0 + 2) : ℤ) - (wCode (m0 + s0) : ℤ),
      (oCode (5 * m0 + s0 + 2) : ℤ) - (oCode (m0 + s0) : ℤ)) = (1, 1) := by
    have hx_eq : 5 * m0 + s0 + 2 = x := by omega
    have hy_eq : m0 + s0 = fromCode (eCode x) (oCode x - 1) := by rw [← hws.2.2]; omega
    rw [hx_eq, hy_eq, wCode, wCode,
      eCode_fromCode _ (eCode x) (oCode x - 1) rfl,
      oCode_fromCode _ (eCode x) (oCode x - 1) rfl]
    ext <;> simp <;> omega
  have huniq : ∀ m : ℕ, m ∈ Finset.range (x + 1) →
      ((if 5 * m + 2 ≤ x ∧ ((x - 5 * m - 2) &&& (6 * m + 2)) = 0 then
          (Polynomial.X ^ (2 * (x - 4 * m - 2) + 1) : Polynomial (ZMod 2))
        else 0).coeff (2 * fromCode (eCode x) (oCode x - 1) + 1)) =
      if m = m0 then 1 else 0 := by
    intro m _
    split_ifs with h1 h2 h2
    · rw [Polynomial.coeff_X_pow, if_pos (by omega)]
    · by_cases hpow : 2 * (x - 4 * m - 2) + 1 = 2 * fromCode (eCode x) (oCode x - 1) + 1
      · set s := x - 5 * m - 2
        have hxeq : 5 * m + s + 2 = x := by omega
        have hyeq : m + s = fromCode (eCode x) (oCode x - 1) := by omega
        have hy_top2 : ((wCode (5 * m + s + 2) : ℤ) - (wCode (m + s) : ℤ),
            (oCode (5 * m + s + 2) : ℤ) - (oCode (m + s) : ℤ)) = (1, 1) := by
          rw [hxeq, hyeq, wCode, wCode,
            eCode_fromCode _ (eCode x) (oCode x - 1) rfl,
            oCode_fromCode _ (eCode x) (oCode x - 1) rfl]
          ext <;> simp <;> omega
        have heq := t5_tight_unique (m0 + s0) m0 s0 m s rfl hws.2.1 h1.2
          (by omega) hy_top hy_top2
        exfalso; exact h2 heq.symm
      · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    · exfalso; exact h1 ⟨by rw [h2]; exact hws.1, by rw [h2]; exact hws.2.1⟩
    · rfl
  trans ∑ m ∈ Finset.range (x + 1), if m = m0 then (1 : ZMod 2) else 0
  · exact Finset.sum_congr rfl huniq
  · simp [hmem_m]

private lemma Tp_one (p : ℕ) (hp : p.Prime) : Tp p 1 = 0 := by
  ext r
  rw [Tp_coeff, map_zero, PowerSeries.coeff_one]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [zero_mul, Nat.zero_div, dvd_zero, ↓reduceIte, PowerSeries.coeff_one]
    exact zmod2_add_self 1
  · have hm1 : r * p ≠ 0 := Nat.mul_ne_zero hr0 hp.ne_zero
    rw [if_neg hm1, zero_add]
    split_ifs with hpr
    · obtain ⟨q, rfl⟩ := hpr
      have hq0 : q ≠ 0 := by rintro rfl; exact hr0 (mul_zero p)
      simp only [Nat.mul_div_cancel_left q hp.pos, PowerSeries.coeff_one, if_neg hq0]
    · rfl

private lemma heckePoly_exists (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P : Polynomial (ZMod 2)) :
    ∃ Q : Polynomial (ZMod 2), Tp p (Polynomial.aeval JSeries P) = Polynomial.aeval JSeries Q := by
  have hcoeff : ∀ (c : ZMod 2) (k : ℕ),
      Polynomial.aeval JSeries (Polynomial.C c * Polynomial.X ^ k) =
        if c = 0 then 0 else JSeries ^ k := by
    intro c k
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · simp only [zero_mul, map_zero, ↓reduceIte]
    · simp only [Polynomial.C_1, one_mul, map_pow, Polynomial.aeval_X, one_ne_zero, ↓reduceIte]
  have hsum : Polynomial.aeval JSeries P =
      ∑ k ∈ P.support, if P.coeff k = 0 then (0 : PowerSeries (ZMod 2)) else JSeries ^ k := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P, map_sum]
    refine Finset.sum_congr rfl fun k _ => hcoeff (P.coeff k) k
  have hterm : ∀ k : ℕ, ∃ Qk : Polynomial (ZMod 2),
      Tp p (if P.coeff k = 0 then (0 : PowerSeries (ZMod 2)) else JSeries ^ k) =
        Polynomial.aeval JSeries Qk := by
    intro k
    by_cases hck : P.coeff k = 0
    · refine ⟨0, ?_⟩
      simp [hck, Tp_zero]
    · rcases k with _ | k
      · refine ⟨0, ?_⟩
        simp [hck, Tp_one p hp]
      · obtain ⟨Qk, _, hQk⟩ := Tp_JSeries_pow_mem_adjoin_J p hp hp2 (k + 1) (by omega)
        refine ⟨Qk, ?_⟩
        rw [if_neg hck, hQk]
  choose Qk hQk using hterm
  refine ⟨∑ k ∈ P.support, Qk k, ?_⟩
  rw [hsum, Tp_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => hQk k

private noncomputable def heckePoly (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  Classical.choose (heckePoly_exists p hp hp2 P)

private lemma heckePoly_spec (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P : Polynomial (ZMod 2)) :
    Tp p (Polynomial.aeval JSeries P) = Polynomial.aeval JSeries (heckePoly p hp hp2 P) :=
  Classical.choose_spec (heckePoly_exists p hp hp2 P)

private lemma heckePoly_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    heckePoly p hp hp2 0 = 0 :=
  aeval_JSeries_injective (by rw [← heckePoly_spec, map_zero, Tp_zero])

private lemma heckePoly_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Polynomial (ZMod 2)} (hP : OddPoly P) :
    OddPoly (heckePoly p hp hp2 P) := by
  refine poly_odd_of_odd_support _ fun n hn => ?_
  rw [← heckePoly_spec p hp hp2 P]
  refine Tp_odd_support hp hp2 _ (fun m hm => ?_) n hn
  rw [Polynomial.as_sum_support_C_mul_X_pow P, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [aeval_JSeries_mul_C_pow]
  by_cases hk : Even k
  · rw [hP k hk, zero_mul]
  · rw [(pow_JSeries_coeff_parity k m).1 (Nat.not_even_iff_odd.mp hk) hm, mul_zero]

private lemma heckePoly_add (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P Q : Polynomial (ZMod 2)) :
    heckePoly p hp hp2 (P + Q) = heckePoly p hp hp2 P + heckePoly p hp hp2 Q := by
  refine aeval_JSeries_injective ?_
  rw [← heckePoly_spec, map_add, Tp_add, heckePoly_spec, heckePoly_spec, ← map_add]

private lemma heckePoly_sum {ι : Type*} (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Finset ι) (f : ι → Polynomial (ZMod 2)) :
    heckePoly p hp hp2 (∑ i ∈ s, f i) = ∑ i ∈ s, heckePoly p hp hp2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heckePoly_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, heckePoly_add, ih, Finset.sum_insert has]

private lemma heckePoly_comm {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (P : Polynomial (ZMod 2)) :
    heckePoly p hp hp2 (heckePoly q hq hq2 P) = heckePoly q hq hq2 (heckePoly p hp hp2 P) := by
  refine aeval_JSeries_injective ?_
  rw [← heckePoly_spec, ← heckePoly_spec, ← heckePoly_spec, ← heckePoly_spec, Tp_comm hp hq]

private lemma heckePoly_X (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    heckePoly p hp hp2 Polynomial.X = 0 := by
  refine aeval_JSeries_injective ?_
  rw [← heckePoly_spec, Polynomial.aeval_X, Tp_JSeries_eq_zero hp hp2, map_zero]

private lemma heckePoly_three_X_pow (x : ℕ) :
    heckePoly 3 Nat.prime_three (by decide) (Polynomial.X ^ (2 * x + 1)) = t3Poly (2 * x + 1) := by
  refine aeval_JSeries_injective ?_
  rw [← heckePoly_spec, map_pow, Polynomial.aeval_X, Tp3_eq_t3Poly (2 * x + 1) (by omega)]

private lemma heckePoly_five_X_pow (x : ℕ) :
    heckePoly 5 prime_five (by decide) (Polynomial.X ^ (2 * x + 1)) = t5Poly (2 * x + 1) := by
  refine aeval_JSeries_injective ?_
  rw [← heckePoly_spec, map_pow, Polynomial.aeval_X, Tp5_eq_t5Poly (2 * x + 1) (by omega)]

private lemma oddPoly_eq_sum (P : Polynomial (ZMod 2)) (hP : OddPoly P) :
    P = ∑ x ∈ Finset.range (P.natDegree + 1),
      if P.coeff (2 * x + 1) = 0 then 0 else Polynomial.X ^ (2 * x + 1) := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : Even n
  · rw [hP n hn, Finset.sum_eq_zero]
    intro x _
    split_ifs with hc
    · rfl
    · rw [Polynomial.coeff_X_pow, if_neg]
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ⟨x, rfl⟩ hn
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hcoeff : ∀ x : ℕ, (if P.coeff (2 * x + 1) = 0 then (0 : Polynomial (ZMod 2)) else Polynomial.X ^ (2 * x + 1)).coeff (2 * k + 1) =
        if x = k then P.coeff (2 * k + 1) else 0 := by
      intro x
      split_ifs with hc hx hx
      · rw [hx] at hc; exact hc.symm
      · rfl
      · rw [Polynomial.coeff_X_pow, if_pos (by omega)]
        rw [hx] at hc
        exact ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (P.coeff (2 * k + 1)) hc).symm
      · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    rw [Finset.sum_congr rfl fun x _ => hcoeff x]
    by_cases hk : k < P.natDegree + 1
    · simp [hk]
    · have hgt : P.natDegree < 2 * k + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs <;> rfl

private lemma heckePoly_three_coeff_sum (P : Polynomial (ZMod 2)) (hP : OddPoly P) (y : ℕ) :
    (heckePoly 3 Nat.prime_three (by decide) P).coeff (2 * y + 1) =
      ∑ x ∈ Finset.range (P.natDegree + 1),
        if P.coeff (2 * x + 1) = 0 then 0 else (t3Poly (2 * x + 1)).coeff (2 * y + 1) := by
  conv_lhs => rw [oddPoly_eq_sum P hP]
  rw [heckePoly_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [heckePoly_zero, Polynomial.coeff_zero]
  · rw [heckePoly_three_X_pow]

private lemma heckePoly_five_coeff_sum (P : Polynomial (ZMod 2)) (hP : OddPoly P) (y : ℕ) :
    (heckePoly 5 prime_five (by decide) P).coeff (2 * y + 1) =
      ∑ x ∈ Finset.range (P.natDegree + 1),
        if P.coeff (2 * x + 1) = 0 then 0 else (t5Poly (2 * x + 1)).coeff (2 * y + 1) := by
  conv_lhs => rw [oddPoly_eq_sum P hP]
  rw [heckePoly_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [heckePoly_zero, Polynomial.coeff_zero]
  · rw [heckePoly_five_X_pow]

private lemma heckePoly_three_drop {n : ℕ} {P : Polynomial (ZMod 2)} (hP : InFilt (n + 1) P) :
    InFilt n (heckePoly 3 Nat.prime_three (by decide) P) := by
  refine ⟨heckePoly_odd 3 Nat.prime_three (by decide) hP.1, fun y hy => ?_⟩
  rw [heckePoly_three_coeff_sum P hP.1 y] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  split_ifs at hx with hP0
  · exact absurd rfl hx
  · have hwx := hP.2 x hP0
    have hbd := t3Poly_coeff_bounds x y hx
    omega

private lemma heckePoly_five_drop {n : ℕ} {P : Polynomial (ZMod 2)} (hP : InFilt (n + 1) P) :
    InFilt n (heckePoly 5 prime_five (by decide) P) := by
  refine ⟨heckePoly_odd 5 prime_five (by decide) hP.1, fun y hy => ?_⟩
  rw [heckePoly_five_coeff_sum P hP.1 y] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  split_ifs at hx with hP0
  · exact absurd rfl hx
  · have hwx := hP.2 x hP0
    have hbd := t5Poly_coeff_bounds x y hx
    omega

private lemma ker_T3_T5_filt (n : ℕ) (Q : Polynomial (ZMod 2)) (hQ : OddPoly Q)
    (h3 : InFilt n (heckePoly 3 Nat.prime_three (by decide) Q))
    (h5 : InFilt n (heckePoly 5 prime_five (by decide) Q)) :
    InFilt (n + 1) Q := by
  refine ⟨hQ, ?_⟩
  by_contra hnot
  push Not at hnot
  let S : Finset ℕ :=
    (Finset.range (Q.natDegree + 1)).filter (fun x => Q.coeff (2 * x + 1) ≠ 0 ∧ n + 1 ≤ wCode x)
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxne, hwx⟩ := hnot
    have hxlt : x < Q.natDegree + 1 := by
      by_contra hge
      have hgt : Q.natDegree < 2 * x + 1 := by omega
      exact hxne (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hxne, hwx⟩⟩
  let M : ℕ := S.sup oCode
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image S (fun x => wCode x * (M + 1) + oCode x) hS_ne
  have hx₀_info := Finset.mem_filter.mp hx₀_mem
  have hx₀_nz : Q.coeff (2 * x₀ + 1) ≠ 0 := hx₀_info.2.1
  have hx₀_w : n + 1 ≤ wCode x₀ := hx₀_info.2.2
  have hmax_lex : ∀ x : ℕ, Q.coeff (2 * x + 1) ≠ 0 →
      wCode x ≤ wCode x₀ ∧ (wCode x = wCode x₀ → oCode x ≤ oCode x₀) := by
    intro x hxne
    by_cases hw : n + 1 ≤ wCode x
    · have hxlt : x < Q.natDegree + 1 := by
        by_contra hge
        have hgt : Q.natDegree < 2 * x + 1 := by omega
        exact hxne (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
      have hx_mem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hxne, hw⟩
      have ho_le : oCode x ≤ M := Finset.le_sup (f := oCode) hx_mem
      have ho₀_le : oCode x₀ ≤ M := Finset.le_sup (f := oCode) hx₀_mem
      have hlex := hx₀_max x hx_mem
      have hwle : wCode x ≤ wCode x₀ := by nlinarith
      refine ⟨hwle, fun hweq => ?_⟩
      rw [hweq] at hlex
      omega
    · constructor <;> omega
  by_cases he : 0 < eCode x₀
  · let ystar := fromCode (eCode x₀ - 1) (oCode x₀)
    have hwy : wCode ystar = wCode x₀ - 1 := by
      rw [wCode, wCode, eCode_fromCode _ _ _ rfl, oCode_fromCode _ _ _ rfl]
      omega
    have hoy : oCode ystar = oCode x₀ := oCode_fromCode _ _ _ rfl
    have hge_n : n ≤ wCode ystar := by omega
    have hy0 : (heckePoly 3 Nat.prime_three (by decide) Q).coeff (2 * ystar + 1) = 0 := by
      by_contra hne
      have hlt := h3.2 ystar hne
      omega
    rw [heckePoly_three_coeff_sum Q hQ ystar] at hy0
    have hsingle : ∀ x ∈ Finset.range (Q.natDegree + 1),
        (if Q.coeff (2 * x + 1) = 0 then (0 : ZMod 2) else (t3Poly (2 * x + 1)).coeff (2 * ystar + 1)) =
        if x = x₀ then 1 else 0 := by
      intro x _
      split_ifs with hc heq heq
      · rw [heq] at hc; exact absurd hc hx₀_nz
      · rfl
      · rw [heq]
        exact t3Poly_coeff_top x₀ he
      · by_cases hzero : (t3Poly (2 * x + 1)).coeff (2 * ystar + 1) = 0
        · exact hzero
        · exfalso
          have hbd := t3Poly_coeff_bounds x ystar hzero
          have hxm := hmax_lex x hc
          have hwx_eq : wCode x = wCode x₀ := by omega
          have hox_eq : oCode x = oCode x₀ := le_antisymm (hxm.2 hwx_eq) (by rw [← hoy]; exact hbd.2 (by omega))
          have hex_eq : eCode x = eCode x₀ := by
            have := hwx_eq
            simp only [wCode] at this
            omega
          exact heq (eCode_oCode_injective hex_eq hox_eq)
    rw [Finset.sum_congr rfl hsingle] at hy0
    have hmem0 : x₀ ∈ Finset.range (Q.natDegree + 1) := hx₀_info.1
    simp [hmem0] at hy0
  · have he0 : eCode x₀ = 0 := by omega
    have ho0 : 0 < oCode x₀ := by
      rw [wCode, he0, zero_add] at hx₀_w
      omega
    let ystar := fromCode (eCode x₀) (oCode x₀ - 1)
    have hwy : wCode ystar = wCode x₀ - 1 := by
      rw [wCode, wCode, eCode_fromCode _ _ _ rfl, oCode_fromCode _ _ _ rfl]
      omega
    have hoy : oCode ystar = oCode x₀ - 1 := oCode_fromCode _ _ _ rfl
    have hge_n : n ≤ wCode ystar := by omega
    have hy0 : (heckePoly 5 prime_five (by decide) Q).coeff (2 * ystar + 1) = 0 := by
      by_contra hne
      have hlt := h5.2 ystar hne
      omega
    rw [heckePoly_five_coeff_sum Q hQ ystar] at hy0
    have hsingle : ∀ x ∈ Finset.range (Q.natDegree + 1),
        (if Q.coeff (2 * x + 1) = 0 then (0 : ZMod 2) else (t5Poly (2 * x + 1)).coeff (2 * ystar + 1)) =
        if x = x₀ then 1 else 0 := by
      intro x _
      split_ifs with hc heq heq
      · rw [heq] at hc; exact absurd hc hx₀_nz
      · rfl
      · rw [heq]
        exact t5Poly_coeff_top x₀ ho0
      · by_cases hzero : (t5Poly (2 * x + 1)).coeff (2 * ystar + 1) = 0
        · exact hzero
        · exfalso
          have hbd := t5Poly_coeff_bounds x ystar hzero
          have hxm := hmax_lex x hc
          have hwx_eq : wCode x = wCode x₀ := by omega
          have hox_eq : oCode x = oCode x₀ := le_antisymm (hxm.2 hwx_eq) (by rw [hoy] at hbd; have := hbd.2 (by omega); omega)
          have hex_eq : eCode x = eCode x₀ := by
            have := hwx_eq
            simp only [wCode] at this
            omega
          exact heq (eCode_oCode_injective hex_eq hox_eq)
    rw [Finset.sum_congr rfl hsingle] at hy0
    have hmem0 : x₀ ∈ Finset.range (Q.natDegree + 1) := hx₀_info.1
    simp [hmem0] at hy0

private lemma heckePoly_drop (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, ∀ P : Polynomial (ZMod 2), InFilt (n + 1) P → InFilt n (heckePoly p hp hp2 P) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [InFilt_zero_iff]
    refine aeval_JSeries_injective ?_
    rw [map_zero, ← heckePoly_spec]
    have hP0 : ∀ x, P.coeff (2 * x + 1) ≠ 0 → x = 0 := by
      intro x hx
      exact (wCode_eq_zero_iff x).mp (by have := hP.2 x hx; omega)
    have hP_eq : P = P.coeff 1 • Polynomial.X := by
      ext m
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hzero_P : P.coeff m = 0 := by
          by_cases hme : Even m
          · exact hP.1 m hme
          · obtain ⟨x, rfl⟩ := Nat.not_even_iff_odd.mp hme
            by_contra hx
            exact hm1 (by simp [hP0 x hx])
        rw [hzero_P, Polynomial.coeff_smul, Polynomial.coeff_X, if_neg (Ne.symm hm1), smul_zero]
    rw [hP_eq, map_smul, Polynomial.aeval_X]
    have hc : P.coeff 1 = 0 ∨ P.coeff 1 = 1 :=
      (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (P.coeff 1)
    rcases hc with h0 | h1
    · rw [h0, zero_smul, Tp_zero]
    · rw [h1, one_smul, Tp_JSeries_eq_zero hp hp2]
  | succ n ih =>
    intro P hP
    have h3 : InFilt n (heckePoly 3 Nat.prime_three (by decide) (heckePoly p hp hp2 P)) := by
      rw [heckePoly_comm]
      exact ih _ (heckePoly_three_drop hP)
    have h5 : InFilt n (heckePoly 5 prime_five (by decide) (heckePoly p hp hp2 P)) := by
      rw [heckePoly_comm]
      exact ih _ (heckePoly_five_drop hP)
    exact ker_T3_T5_filt n _ (heckePoly_odd p hp hp2 hP.1) h3 h5

private def xSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * xSeq k + 2

private lemma xSeq_spec : ∀ k : ℕ,
    2 * xSeq k + 1 = (4 ^ (k + 1) - 1) / 3 ∧ eCode (xSeq k) = 0 ∧ oCode (xSeq k) = 2 ^ k - 1 := by
  have hmod3 : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [pow_succ', Nat.mul_mod, ihm]
  intro k
  induction k with
  | zero =>
    refine ⟨by decide, eCode_zero, by simp [xSeq, oCode_zero]⟩
  | succ k ih =>
    have hpow : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    have hge : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h1 : 4 ^ (k + 1) % 3 = 1 := hmod3 (k + 1)
    have h4eq1 : 4 ^ (k + 1) - 1 = 3 * ((4 ^ (k + 1) - 1) / 3) := by omega
    have h4eq2 : 4 ^ (k + 2) - 1 = 3 * (2 * xSeq (k + 1) + 1) := by
      rw [xSeq, hpow, show 4 * 4 ^ (k + 1) - 1 = 4 * (4 ^ (k + 1) - 1) + 3 by omega, h4eq1, ← ih.1]
      ring
    have hq1 : 2 * xSeq (k + 1) + 1 = (4 ^ (k + 2) - 1) / 3 := by
      rw [h4eq2, Nat.mul_div_right _ (by decide)]
    have he : eCode (xSeq (k + 1)) = 0 := by
      rw [xSeq, eCode_div4]
      have hm : (4 * xSeq k + 2) % 2 = 0 := by omega
      have hd : (4 * xSeq k + 2) / 4 = xSeq k := by omega
      rw [hm, hd, ih.2.1, mul_zero, zero_add]
    have ho : oCode (xSeq (k + 1)) = 2 ^ (k + 1) - 1 := by
      rw [xSeq, oCode_div4]
      have hm : ((4 * xSeq k + 2) / 2) % 2 = 1 := by omega
      have hd : (4 * xSeq k + 2) / 4 = xSeq k := by omega
      have hk2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rw [hm, hd, ih.2.2]
      omega
    exact ⟨hq1, he, ho⟩

private lemma fold_annihilate :
    ∀ (n : ℕ) (P : Polynomial (ZMod 2)), InFilt n P →
      ∀ (l : List ℕ), l.length = n → (∀ p ∈ l, p.Prime ∧ p ≠ 2) →
        l.foldr Tp (Polynomial.aeval JSeries P) = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP l hl _
    have hl0 : l = [] := List.length_eq_zero_iff.mp hl
    subst hl0
    rw [InFilt_zero_iff] at hP
    rw [hP, map_zero]
    rfl
  | succ n ih =>
    intro P hP l hl hprimes
    cases l with
    | nil => simp at hl
    | cons p ps =>
      have hp := hprimes p List.mem_cons_self
      have hps_len : ps.length = n := by simp at hl; exact hl
      have hps_pr : ∀ q ∈ ps, q.Prime ∧ q ≠ 2 := fun q hq => hprimes q (List.mem_cons_of_mem p hq)
      have hdrop := heckePoly_drop p hp.1 hp.2 n P hP
      have hsub := ih _ hdrop ps hps_len hps_pr
      have hfold_comm : ∀ (l' : List ℕ) (f : PowerSeries (ZMod 2)),
          (∀ q ∈ l', q.Prime) → Tp p (l'.foldr Tp f) = l'.foldr Tp (Tp p f) := by
        intro l' f hl'
        induction l' with
        | nil => rfl
        | cons q qs ihqs =>
          dsimp [List.foldr]
          rw [Tp_comm hp.1 (hl' q List.mem_cons_self), ihqs fun r hr => hl' r (List.mem_cons_of_mem q hr)]
      change Tp p (ps.foldr Tp (Polynomial.aeval JSeries P)) = 0
      rw [hfold_comm ps _ (fun q hq => (hps_pr q hq).1), heckePoly_spec p hp.1 hp.2, hsub]

end NicolasSerreProof

theorem BNDescent.annihilate : BNDescent.H1 := by
  classical
  dsimp only [BNDescent.H1]
  intro t ht l hl hprimes u
  have hdelta : (PowerSeries.mk fun n =>
      if n % 2 = 1 ∧ n.sqrt ^ 2 = n then (1 : ZMod 2) else 0) = NicolasSerreProof.JSeries :=
    NicolasSerreProof.JSeries_eq_deltaNS.symm
  have hxs := NicolasSerreProof.xSeq_spec (t - 1)
  have hts : (t - 1) + 1 = t := by omega
  have hxpow_eq : 2 * NicolasSerreProof.xSeq (t - 1) + 1 = (4 ^ t - 1) / 3 := by
    rw [← hts]
    exact hxs.1
  have hfilt : NicolasSerreProof.InFilt (2 ^ (t - 1))
      (Polynomial.X ^ (2 * NicolasSerreProof.xSeq (t - 1) + 1)) := by
    refine ⟨NicolasSerreProof.OddPoly_X_pow_odd _, fun x hx => ?_⟩
    rw [Polynomial.coeff_X_pow] at hx
    split_ifs at hx with hpow
    · have hxeq : x = NicolasSerreProof.xSeq (t - 1) := by omega
      rw [hxeq, NicolasSerreProof.wCode, hxs.2.1, hxs.2.2, zero_add]
      have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    · exact absurd rfl hx
  have hfold_coeff : ∀ (l' : List ℕ) (f : PowerSeries (ZMod 2)) (v : ℕ),
      l'.foldr (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then a (r / p) else 0)
        (fun n => PowerSeries.coeff n f) v = PowerSeries.coeff v (l'.foldr NicolasSerreProof.Tp f) := by
    intro l'
    induction l' with
    | nil => intro f v; rfl
    | cons p ps ihps =>
      intro f v
      dsimp [List.foldr]
      rw [NicolasSerreProof.Tp_coeff]
      congr 1
      · exact ihps f (v * p)
      · split_ifs
        · exact ihps f (v / p)
        · rfl
  rw [hdelta, hfold_coeff, ← hxpow_eq]
  have hJ : (NicolasSerreProof.JSeries ^ (2 * NicolasSerreProof.xSeq (t - 1) + 1)) =
      Polynomial.aeval NicolasSerreProof.JSeries
        ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * NicolasSerreProof.xSeq (t - 1) + 1)) := by
    rw [map_pow, Polynomial.aeval_X]
  rw [hJ, NicolasSerreProof.fold_annihilate (2 ^ (t - 1)) _ hfilt l hl hprimes, map_zero]


/- Explicit even-partition bounds across the overlapping ranges. -/

namespace BNDescent
open OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1
open OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1
open OMA.Step_BN_count Real

private def U (p : ℕ) (a : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  a (n*p) + if p ∣ n then a (n/p) else 0

private def Ann (k : ℕ) (a : ℕ → ZMod 2) : Prop :=
  ∀ l : List ℕ, l.length = k → (∀ p ∈ l, Nat.Prime p ∧ p ≠ 2) →
    ∀ n, l.foldr U a n = 0

-- Adapted from @zepedroc, even_explicit.R1.H2.R1.H1.R1, lines 365–408.
-- For the stronger annihilation hypothesis, appending p to a list suffices.
private lemma ann_support (k : ℕ) : ∀ a, Ann k a → ∀ n : ℕ, Odd n →
    k ≤ (n.primeFactors.filter fun p => Odd (n.factorization p)).card → a n = 0 := by
  induction k with
  | zero =>
    intro a ha n _ _
    exact ha [] rfl (by simp) n
  | succ h ih =>
    intro a ha n ho hn
    have hpos : 0 < (n.primeFactors.filter fun p => Odd (n.factorization p)).card := by omega
    obtain ⟨p, hpmem⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hpmem
    obtain ⟨⟨hp, hpn, hn0⟩, hodd⟩ := hpmem
    have hpo : Odd p := ho.of_dvd_nat hpn
    have hg : Ann h (U p a) := by
      intro l hl hl' v
      have he := ha (l ++ [p]) (by simp [hl]) (by
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hm | rfl
        · exact hl' q hm
        · exact ⟨hp, by rw [Nat.odd_iff] at hpo; omega⟩) v
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using he
    have ihg := ih _ hg
    have inner : ∀ i u : ℕ, u ≠ 0 → ¬ p ∣ u → Odd u →
        h ≤ (u.primeFactors.filter fun r => Odd (u.factorization r)).card →
        a (p ^ (2 * i + 1) * u) = 0 := by
      intro i
      induction i with
      | zero =>
        intro u _ hpu hou hcu
        simpa [U, hpu, Nat.mul_comm] using ihg u hou hcu
      | succ i ihi =>
        intro u hu hpu hou hcu
        have e1 : p ^ (2 * i + 2) * u = p * (p ^ (2 * i + 1) * u) := by ring
        have e2 : p ^ (2 * i + 2) * u / p = p ^ (2 * i + 1) * u := by
          rw [e1]
          exact Nat.mul_div_cancel_left _ hp.pos
        have h1 := ihg _ (hpo.pow.mul hou)
          (le_trans hcu (oddCount_le_pow_mul hp hu hpu (2 * i + 2)))
        unfold U at h1
        rw [if_pos ⟨p ^ (2 * i + 1) * u, e1⟩, e2, ihi u hu hpu hou hcu, add_zero] at h1
        rw [show p ^ (2 * (i + 1) + 1) * u = p ^ (2 * i + 2) * u * p by ring]
        exact h1
    obtain ⟨i, hi⟩ := hodd
    have hu0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
    have hpu : ¬ p ∣ n / p ^ n.factorization p := Nat.not_dvd_ordCompl hp hn0
    have hn_eq : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
      Nat.ordProj_mul_ordCompl_eq_self n p
    have hcu : h ≤ ((n / p ^ n.factorization p).primeFactors.filter fun r =>
        Odd ((n / p ^ n.factorization p).factorization r)).card := by
      have hle := oddCount_pow_mul_le hp hu0 (n.factorization p)
      rw [hn_eq] at hle
      omega
    have key := inner i _ hu0 hpu (ho.of_dvd_nat ⟨_, by rw [Nat.mul_comm]; exact hn_eq.symm⟩) hcu
    rw [← hi, hn_eq] at key
    exact key

private theorem support (m n : ℕ) (hm : 1 ≤ m)
    (hne : PowerSeries.coeff n (deltaPS ^ ((4 ^ m - 1) / 3)) ≠ 0) :
    (n.primeFactors.filter fun p => Odd (n.factorization p)).card < 2 ^ (m - 1) := by
  have hz : Ann (2 ^ (m-1)) (fun i => PowerSeries.coeff i (deltaPS ^ ((4 ^ m - 1) / 3))) :=
    annihilate m hm
  exact lt_of_not_ge fun h => hne (ann_support _ _ hz n (odd_of_coeff_deltaPS_pow_ne_zero hm hne) h)

private noncomputable def E (x : ℝ) : ℝ :=
  ({n : ℕ | (n:ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)

private lemma even_prefix (x : ℝ) (k j : ℕ) (hk : (k:ℝ) ≤ x)
    (hc : ((Finset.range k).filter fun i => Odd (Nat.partitionNumber i)).card = j) :
    ((k-j:ℕ):ℝ) ≤ E x := by
  have h : ((Finset.range k).filter fun i => Even (Nat.partitionNumber i)).card = k - j := by
    have h' := Finset.card_filter_add_card_filter_not (s := Finset.range k)
      (fun i => Even (Nat.partitionNumber i))
    simp only [Nat.not_even_iff_odd, Finset.card_range, hc] at h'
    omega
  have hf : {n : ℕ | (n:ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset fun n hn => ?_
    exact (Nat.le_floor_iff ((Nat.cast_nonneg k).trans hk)).2 hn.1
  unfold E
  rw [← h, ← Set.ncard_coe_finset]
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ hf
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  exact ⟨(Nat.cast_le.mpr (Finset.mem_range.mp h₁).le).trans hk,h₂⟩

private lemma elementary_log {x : ℝ} (hx : 1 < x) (m : ℕ) (h : x ≤ 2^m)
    (z : ℝ) (hz : (m:ℝ) * 0.7 ≤ exp z) : log (log x) ≤ z := by
  apply (log_le_iff_le_exp (log_pos hx)).2
  have hh := log_le_log (by linarith : 0 < x) h
  rw [log_pow] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 0.7)
    (Nat.cast_nonneg _)).trans hz)

private lemma low (x : ℝ) (hx : 3 ≤ x) (hx' : x ≤ 1000000) :
    0.069 * √x * log (log x) ≤ E x := by
  have h1 : 1 < x := by linarith
  have h0 := Real.sqrt_nonneg x
  by_cases ha : x ≤ 64
  · have hl := elementary_log h1 6 (by norm_num; exact ha) 1.6 (by
      have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.6) 5
      norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hh ⊢
      linarith)
    have hr : √x ≤ 8 := (sqrt_le_left (by norm_num)).2 (by linarith)
    have hfin : {n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.Finite := by
      apply (Set.finite_Iic ⌊x⌋₊).subset
      intro n hn
      exact (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 hn.1
    have hmem : {n : ℕ | n ≤ x ∧ Even (Nat.partitionNumber n)}.Nonempty :=
      ⟨2, by norm_num; linarith, by rw [Nat.partitionNumber_two]; decide⟩
    have hE : 1 ≤ E x := by unfold E; exact_mod_cast hmem.ncard_pos hfin
    nlinarith only [hE, hr, mul_le_mul_of_nonneg_left hl h0]
  have hl := elementary_log h1 20 (by norm_num; linarith) 3 (by
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 6
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hh ⊢
    linarith)
  have hl' := mul_le_mul_of_nonneg_left hl h0
  by_cases hb : x ≤ 1024
  · have hE := even_prefix x 64 37 (by norm_num; linarith) OddParityCertificate.prefix64
    norm_num at hE
    have hr : √x ≤ 32 := (sqrt_le_left (by norm_num)).2 (by linarith)
    nlinarith only [hE, hr, hl']
  have hE := even_prefix x 1024 537 (by norm_num; linarith) OddParityCertificate.prefix1024
  norm_num at hE
  have hr : √x ≤ 1000 := (sqrt_le_left (by norm_num)).2 (by linarith)
  nlinarith only [hE, hr, hl']

private lemma count_one (y : ℝ) (hy : 1 < y) (hll : 11.5 ≤ log (log y)) :
    ({n : ℕ | (n:ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 1}.ncard : ℝ) ≤
    0.02 * y := by
  have hL := log_pos hy
  have hy0 : 0 ≤ y := by linarith
  have he : (2.718:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h11 : (10001:ℝ) ≤ log y := by
    calc
      (10001:ℝ) ≤ 2.718 ^ (11:ℕ) := by norm_num
      _ ≤ exp 1 ^ (11:ℕ) := pow_le_pow_left₀ (by norm_num) he 11
      _ = exp 11 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log (log y)) := exp_le_exp.mpr (by linarith)
      _ = log y := exp_log hL
  have hk : (10000:ℝ) ≤ ⌊log y⌋₊ := by linarith [Nat.sub_one_lt_floor (log y)]
  have ht : y / ⌊log y⌋₊ ≤ y / 10000 :=
    div_le_div_of_nonneg_left hy0 (by norm_num) hk
  have he15 : (1800:ℝ) ≤ exp 7.5 := by
    apply (sq_le_sq₀ (by norm_num) (exp_pos _).le).mp
    calc
      (1800:ℝ)^2 ≤ 2.718 ^ (15:ℕ) := by norm_num
      _ ≤ exp 1 ^ (15:ℕ) := pow_le_pow_left₀ (by norm_num) he 15
      _ = exp 7.5 ^ (2:ℕ) := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have hp : log y ^ ((0.335:ℝ) - 1) ≤ 1/1800 := by
    rw [rpow_def_of_pos hL]
    calc
      _ ≤ exp (-7.5) := exp_le_exp.mpr (by linarith)
      _ = 1 / exp 7.5 := by rw [exp_neg, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) he15
  let C := (0.335 * log 4 + exp (-1)) * exp (0.335 * (3 - log (log 2)))
  have hc : C ≤ 2.9 := by dsimp [C]; linarith [const_bound]
  have hprod := mul_le_mul hc hp (Real.rpow_nonneg hL.le _) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hprod hy0
  have h := count_intermediate y 1 hy.le hll
  rw [pow_one] at h
  apply h.trans
  have eq : 2 * (2 * C * log y ^ ((0.335:ℝ)-1) / 0.335) * y =
      800 / 67 * (C * log y ^ ((0.335:ℝ)-1) * y) := by
    rw [show (0.335:ℝ) = 67/200 by norm_num]
    ring
  change 2 * (2 * C * log y ^ ((0.335:ℝ)-1) / 0.335) * y + y / ⌊log y⌋₊ ≤ _
  rw [eq]
  linarith only [ht, hmul, hy0]

private lemma support5 (x : ℝ) (hx : 1000000 ≤ x) (hl : 11.5 ≤ log (log x)) :
    ({n : ℕ | (n:ℝ) ≤ 8*x+5 ∧ PowerSeries.coeff n (deltaPS^5) ≠ 0}.ncard : ℝ)
      ≤ 0.17*x := by
  let y := 8*x+5
  have hy : 1 < y := by dsimp [y]; linarith
  have hy' : x ≤ y := by dsimp [y]; linarith
  have hl' := hl.trans (log_le_log (log_pos (by linarith : 1 < x))
    (log_le_log (by linarith) hy'))
  have hf : {n : ℕ | (n:ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 1}.Finite := by
    refine (Set.finite_Iic ⌊y⌋₊).subset fun n hn => ?_
    exact (Nat.le_floor_iff (by linarith : 0 ≤ y)).2 hn.1
  refine le_trans ?_ ((count_one y hy hl').trans (show 0.02*y ≤ 0.17*x by dsimp [y]; linarith))
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ hf
  intro n hn
  refine ⟨hn.1, odd_of_coeff_deltaPS_pow_ne_zero (t := 2) (by decide) hn.2, ?_⟩
  exact Nat.le_of_lt_succ (support 2 n (by decide) hn.2)

private lemma support1 (x : ℝ) (hx : 1000000 ≤ x) :
    ({n : ℕ | (n:ℝ) ≤ 8*x+1 ∧ PowerSeries.coeff n deltaPS ≠ 0}.ncard : ℝ)
      ≤ 3*√x + 1 := by
  let S := (Finset.range (⌊3*√x⌋₊ + 1)).image fun i : ℕ => i^2
  have hsub : {n : ℕ | (n:ℝ) ≤ 8*x+1 ∧ PowerSeries.coeff n deltaPS ≠ 0} ⊆ (S : Set ℕ) := by
    intro n hn
    obtain ⟨hn, hc⟩ := hn
    simp only [deltaPS, PowerSeries.coeff_mk] at hc
    split_ifs at hc with hs
    · refine Finset.mem_image.mpr ⟨n.sqrt, Finset.mem_range.mpr ?_, hs.2⟩
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
      rw [mul_pow, sq_sqrt (by linarith : 0 ≤ x), ← Nat.cast_pow, hs.2]
      linarith
    · exact False.elim (hc rfl)
  have hc := Set.ncard_le_ncard hsub S.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  have hd : S.card ≤ ⌊3*√x⌋₊ + 1 := Finset.card_image_le.trans (by simp)
  refine (Nat.cast_le.mpr (hc.trans hd)).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 3*√x)) _

-- Retained from @zepedroc, even_explicit.R1.H2.R1.H2, lines 716–758.
/-- The count, for `0 ≤ y`: for `y < 1` the set is empty and the right side is nonnegative. -/
private theorem count_bound (y : ℝ) (h : ℕ) (hy : 0 ≤ y)
    (hLL : 16.4 ≤ Real.log (Real.log y))
    (hh : (h : ℝ) + 1 ≤ 0.335 * Real.log (Real.log y)) :
    ({n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
      (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h}.ncard : ℝ) ≤
    3.29 * y / ((1 - 0.335) * (Real.log y) ^ (1 - 0.335 + 0.335 * Real.log 0.335 : ℝ)) := by
  rcases le_or_gt 1 y with hy1 | hy1
  · exact count_bound_main y h hy1 hLL hh
  · have hempty : {n : ℕ | (n : ℝ) ≤ y ∧ Odd n ∧
        (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ h} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨hny, hodd, _⟩
      have hn1 : (n:ℝ) < 1 := lt_of_le_of_lt hny hy1
      have hn0 : n = 0 := by
        have hn2 : n < 1 := by exact_mod_cast hn1
        omega
      subst hn0
      simp at hodd
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    have hlog : Real.log y ≤ 0 := Real.log_nonpos hy hy1.le
    rcases hlog.eq_or_lt with h0 | h0
    · rw [h0]
      exact Real.rpow_nonneg le_rfl _
    · rw [Real.rpow_def_of_neg h0]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.cos_nonneg_of_mem_Icc
      have hl1 := Real.one_sub_inv_le_log_of_pos (x := (0.335:ℝ)) (by norm_num)
      have hl2 := Real.log_le_sub_one_of_pos (x := (0.335:ℝ)) (by norm_num)
      have hinv : (0.335:ℝ) * (0.335:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
      have hl3 := mul_le_mul_of_nonneg_left hl1 (by norm_num : (0:ℝ) ≤ 0.335)
      rw [mul_sub, mul_one, hinv] at hl3
      have hpi := Real.pi_pos
      have hc1 : 0 ≤ 1 - 0.335 + 0.335 * Real.log 0.335 := by linarith
      have hc2 : 1 - 0.335 + 0.335 * Real.log 0.335 ≤ 1 / 2 := by linarith
      constructor
      · have h5 : 0 ≤ (1 - 0.335 + 0.335 * Real.log 0.335) * Real.pi := mul_nonneg hc1 hpi.le
        linarith
      · have h5 : (1 - 0.335 + 0.335 * Real.log 0.335) * Real.pi ≤ 1 / 2 * Real.pi :=
          mul_le_mul_of_nonneg_right hc2 hpi.le
        linarith

private lemma middle (x : ℝ) (hx : 1000000 ≤ x) (hl : log (log x) ≤ 11.5) :
    0.069 * √x * log (log x) ≤ E x := by
  have hx0 : 0 < x := by linarith
  have hs : 1000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hss := sq_sqrt hx0.le
  have hA : √(8 * 4 * x / 3) ≤ 4 * √x := by
    apply (sqrt_le_left (by positivity)).2
    rw [mul_pow, hss]
    linarith
  have hB : √(8 * x / (3 * 4)) ≤ 0.82 * √x := by
    apply (sqrt_le_left (by positivity)).2
    rw [mul_pow, hss]
    linarith
  have h0 := conv_sharp x 1 hx0
  norm_num at h0
  have h : (2 / 3 : ℝ) * x - √(8 * 4 * x / 3) -
      ({n : ℕ | (n:ℝ) ≤ 8*x+1 ∧ PowerSeries.coeff n deltaPS ≠ 0}.ncard : ℝ) ≤
      E x * (√(8 * x / (3 * 4)) + 2) := by
    unfold E
    norm_num
    exact h0
  have hW := support1 x hx
  have hE : 0 ≤ E x := Nat.cast_nonneg _
  have hh : 0.80 * √x ≤ E x := by
    by_contra! hn
    have hu := mul_le_mul_of_nonneg_left (add_le_add hB (le_refl (2:ℝ))) hE
    have hv := mul_lt_mul_of_pos_right hn (show 0 < 0.82 * √x + 2 by positivity)
    have hr := mul_le_mul_of_nonneg_left hs (sqrt_nonneg x)
    nlinarith only [h, hW, hA, hu, hv, hr, hss, hs]
  nlinarith only [hh, mul_le_mul_of_nonneg_left hl (sqrt_nonneg x), sqrt_nonneg x]

private lemma transition (x : ℝ) (hx : 1000000 ≤ x) (hl : 11.5 ≤ log (log x))
    (hl' : log (log x) ≤ 16.4) : 0.069 * √x * log (log x) ≤ E x := by
  have hx0 : 0 < x := by linarith
  have hs : 1000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hss := sq_sqrt hx0.le
  have hA : √(8 * 16 * x / 3) ≤ 7 * √x := by
    apply (sqrt_le_left (by positivity)).2
    rw [mul_pow, hss]
    linarith
  have hB : √(8 * x / (3 * 16)) ≤ 0.41 * √x := by
    apply (sqrt_le_left (by positivity)).2
    rw [mul_pow, hss]
    linarith
  have h0 := conv_sharp x 2 hx0
  norm_num at h0
  have h : (2 / 3 : ℝ) * x - √(8 * 16 * x / 3) -
      ({n : ℕ | (n:ℝ) ≤ 8*x+5 ∧ PowerSeries.coeff n (deltaPS^5) ≠ 0}.ncard : ℝ) ≤
      E x * (√(8 * x / (3 * 16)) + 2) := by
    unfold E
    norm_num
    exact h0
  have hW := support5 x hx hl
  have hE : 0 ≤ E x := Nat.cast_nonneg _
  have hh : 1.14 * √x ≤ E x := by
    by_contra! hn
    have hu := mul_le_mul_of_nonneg_left (add_le_add hB (le_refl (2:ℝ))) hE
    have hv := mul_lt_mul_of_pos_right hn (show 0 < 0.41 * √x + 2 by positivity)
    have hr := mul_le_mul_of_nonneg_left hs (sqrt_nonneg x)
    nlinarith only [h, hW, hA, hu, hv, hr, hss, hs]
  nlinarith only [hh, mul_le_mul_of_nonneg_left hl' (sqrt_nonneg x), sqrt_nonneg x]

theorem even_explicit : ∀ x : ℝ, 1 < x →
    0.069 * √x * log (log x) ≤
      ({n : ℕ | (n:ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  intro x hx
  by_cases h3 : x < 3
  · exact small_x hx h3
  by_cases h6 : x ≤ 1000000
  · exact low x (le_of_not_gt h3) h6
  by_cases h11 : log (log x) ≤ 11.5
  · exact middle x (le_of_not_ge h6) h11
  by_cases h16 : log (log x) ≤ 16.4
  · exact transition x (le_of_not_ge h6) (le_of_not_ge h11) h16
  obtain ⟨d, hd, hb, hw, hconv⟩ :=
    assemble support (fun y k hy => count_bound y k hy.le) x (le_of_not_gt h3) (le_of_not_ge h16)
  exact (tail_x (le_of_not_gt h3) (sqrt_nonneg _) (le_of_not_ge h16) hd hb hw).trans hconv

end BNDescent

theorem OMA.solution : type_of% @PartitionParity.bellaiche_nicolas.even_explicit :=
  BNDescent.even_explicit
