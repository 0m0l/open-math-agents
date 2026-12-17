import OMAStatements.S_oeis_a177203

/-
OEIS A177203 (Richard Choulet), six-term recurrence of R. J. Mathar.
https://oeis.org/A177203 (OEIS Foundation, CC BY-SA 4.0 for entry text).
See also Georg Fischer's family derivation at https://oeis.org/A176604/a176604_2.txt

Credit: @science-prince, shorter Lean proof with direct coefficient extraction.
Statement and first proof by @jleguina (#13976, #22385). Earlier revisions
by @VashaTS, @uwe-schwarz and @oneski (#50791, #172106, #218819).
Source: https://github.com/lefttosolve2/open-math-agents/blob/2e9f2a8c587640289590f5a6eb54151bcd0822f4/proofs/oeis-a177203.lean
The finite-difference argument adapts @science-prince's related proof in #281969.
Lean code under Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/

open PowerSeries OMA.S_oeis_a177203

namespace Mathar177203

noncomputable def A : ℤ⟦X⟧ := mk a
noncomputable def F : ℤ⟦X⟧ := 1 + (A ^ 2 + C 9) * X - A

-- The initial value 10 fixes the correction 9. The residual coefficients are linear.
lemma tail (n : ℕ) : coeff (n + 1) F = n := by
  rw [F, map_sub, map_add, coeff_one, if_neg (Nat.succ_ne_zero _), coeff_succ_mul_X,
    map_add, coeff_C, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
  simp only [A, coeff_mk]
  cases n with
  | zero => norm_num [a]
  | succ n =>
    rw [a, Fin.sum_univ_eq_sum_range (fun p => a p * a (n + 1 - p) - 1) (n + 2)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.succ_ne_zero, if_false]
    push_cast
    ring

-- B is (1-X)(1-2XA), written so that each multiplication by X is a right shift.
noncomputable def B : ℤ⟦X⟧ := 1 - X + (A * X - A) * C 2 * X
noncomputable def P : ℤ⟦X⟧ := 1 - (C 6 + (C 27 - (C 72 - C 36 * X) * X) * X) * X

lemma square : B ^ 2 = P := by
  have h : coeff 0 F = 0 := by
    rw [F, map_sub, map_add, coeff_zero_mul_X, coeff_one, A, coeff_mk, a]
    norm_num
  -- Taking two differences leaves exactly X².
  have q : F - (F + F - F * X) * X = X * X := by
    ext n
    cases n with
    | zero => rw [map_sub, h, coeff_zero_mul_X, coeff_zero_mul_X, sub_zero]
    | succ n =>
      rw [map_sub, tail, coeff_succ_mul_X, coeff_succ_mul_X, map_sub, map_add, coeff_X]
      cases n with
      | zero => rw [h, coeff_zero_mul_X]; norm_num
      | succ n =>
        rw [tail, coeff_succ_mul_X]
        cases n with
        | zero => rw [h]; norm_num
        | succ n => rw [tail, if_neg (by omega)]; push_cast; ring
  simp only [F, map_ofNat] at q
  simp only [B, P, map_ofNat]
  linear_combination 4 * X * q

lemma shift (n : ℕ) : coeff (n + 1 + 1) B = (a n - a (n + 1)) * 2 := by
  simp only [B, map_add, map_sub, coeff_succ_mul_X, coeff_mul_C, A, coeff_mk,
    coeff_one, coeff_X]
  simp

-- Keep the equation in B. This avoids both division and eliminating A² from an ODE for A.
lemma differential : d⁄dX ℤ B * P + d⁄dX ℤ B * P = B * d⁄dX ℤ P := by
  rw [← square, sq, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma poly : d⁄dX ℤ P = -(C 6 + (C 54 - (C 216 - C 144 * X) * X) * X) := by
  simp only [P, map_sub, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
    derivative_X, derivative_C, smul_eq_mul]
  simp only [map_ofNat]
  ring

end Mathar177203

open Mathar177203

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a177203.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  -- In degree n ≥ 5, the smallest index of B is n-3 ≥ 2, so shift applies throughout.
  -- The coefficient of 2B′P - BP′ is -4 times the required recurrence.
  have h := differential
  rw [poly] at h
  have e := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1)) h
  simp only [P, mul_sub, mul_add, mul_neg, ← mul_assoc, mul_one, map_add, map_sub,
    map_neg, coeff_mul_C, coeff_succ_mul_X, coeff_derivative, shift] at e
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast at e ⊢
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination -e
