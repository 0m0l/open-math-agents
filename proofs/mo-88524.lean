import OMAStatements.S_mo_88524
import Mathlib

/-!
The identity is the geometric sum (1 - pX) * sum (pX)^i = 1 - p^d X^d. For the bounds, comparing
coefficients gives u_0 = 1 and u_(n+1) = p u_n - p^d v_n, so p^d divides u_n - p^n for all n; hence
u_(d-1) is not zero (p^d does not divide p^(d-1)). With D the degree of U, the coefficient of
X^(D+1) gives p u_D = p^d v_D, so v_D is not zero either.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_88524.main := by
  intro p d hp hd
  refine ⟨?_, ?_⟩
  · have hs : ∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i
        = ∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, C_pow]
    rw [hs, mul_neg_geom_sum, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d),
      mul_pow, C_pow]
    ring
  · intro U V h
    simp only [sub_mul, one_mul, mul_assoc] at h
    have key : ∀ n, U.coeff (n + 1) - (p : ℤ) * U.coeff n + (p : ℤ) ^ d * V.coeff n = 0 := by
      intro n
      have h1 := congrArg (fun P => coeff P (n + 1)) h
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul] at h1
      have h2 : (1 : ℤ[X]).coeff (n + 1) = 0 := by
        rw [coeff_one]
        simp
      rw [h2] at h1
      linear_combination h1
    have h0 : U.coeff 0 = 1 := by
      have h1 := congrArg (fun P => coeff P 0) h
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_one_zero] at h1
      linear_combination h1
    have hind : ∀ n, (p : ℤ) ^ d ∣ U.coeff n - (p : ℤ) ^ n := by
      intro n
      induction n with
      | zero => rw [h0, pow_zero, sub_self]; exact dvd_zero _
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨(p : ℤ) * c - V.coeff n, by linear_combination key n + (p : ℤ) * hc⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hU : d - 1 ≤ U.natDegree := by
      by_contra hlt
      have hc : U.coeff (d - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h3 := hind (d - 1)
      rw [hc, zero_sub, dvd_neg] at h3
      have h4 : p ^ d ∣ p ^ (d - 1) := by exact_mod_cast h3
      rw [Nat.pow_dvd_pow_iff_le_right hp] at h4
      omega
    refine ⟨hU, ?_⟩
    have hU0 : U ≠ 0 := by
      intro hz
      rw [hz, coeff_zero] at h0
      exact zero_ne_one h0
    have hlead : U.coeff U.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hU0
    have hV : V.coeff U.natDegree ≠ 0 := by
      intro hv
      have h5 := key U.natDegree
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), hv, mul_zero, add_zero,
        zero_sub, neg_eq_zero] at h5
      exact hlead ((mul_eq_zero.1 h5).resolve_left hp0)
    exact hU.trans (le_natDegree_of_ne_zero hV)
