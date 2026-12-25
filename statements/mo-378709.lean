/-
Perverse sheaves, symmetric Laurent polynomials, and maximal-genus Gopakumar-Vafa invariants

Source: https://mathoverflow.net/questions/378709
For a proper morphism f : X -> Y of complex varieties and a perverse sheaf phi,
define the Laurent polynomial
  F(y) = sum_{k in Z} y^k * chi(^p H^k(Rf_* phi)).
By Verdier duality, F(y) is symmetric (palindromic): F(y) = F(y^{-1}).
Such symmetric Laurent polynomials admit a unique Gopakumar-Vafa expansion in
powers of w = y - 2 + y^{-1} = (y^{1/2} - y^{-1/2})^2:
  F(y) = sum_{g=0}^d n_g * (y - 2 + y^{-1})^g,
where n_d is the maximal-genus Gopakumar-Vafa invariant.

We formalize the exact symmetric Laurent polynomial algebra and GV basis
expansion over Z (using Mathlib's LaurentPolynomial Z):
1. Symmetry (palindromicity) operator inv(y) = y^{-1} on LaurentPolynomial Z:
   - Define palin(d, c) = c(0) + sum_{k=1}^d c(k) * (T^k + T^{-k}) (always
     symmetric under T |-> T^{-1}!).
   - Define the GV basis element gvElem g = (T 1 - 2 + T (-1))^g (also symmetric
     under T |-> T^{-1} for every g in N!).
2. Existence AND uniqueness of the Gopakumar-Vafa expansion over Z:
   Every symmetric Laurent polynomial of degree <= d (i.e. coeff k = coeff (-k)
   and coeff k = 0 for |k| > d) expands UNIQUELY as
     F = sum_{g=0}^d n_g * gvElem g
   with integer coefficients n_g in Z!
   - Leading-term theorem (maximal-genus GV invariant):
     n_d = coeff d F (the top coefficient of the perverse pushforward directly
     equals the maximal-genus GV invariant n_d!).
   - Genus-0 evaluation theorem (evaluating at T = 1, where gvElem 0 = 1 and
     gvElem g = 0 for g >= 1):
     n_0 = F(1) = coeff 0 F + 2 * sum_{k=1}^d coeff k F!
3. Explicit closed-form GV expansions for d = 0, 1, 2:
   - d = 0: c_0 = c_0 * gvElem 0;
   - d = 1: c_0 + c_1 (T + T^{-1}) = (c_0 + 2 c_1) * gvElem 0 + c_1 * gvElem 1;
   - d = 2: c_0 + c_1 (T + T^{-1}) + c_2 (T^2 + T^{-2})
            = (c_0 + 2 c_1 + 2 c_2) * gvElem 0
              + (c_1 + 4 c_2) * gvElem 1
              + c_2 * gvElem 2!
   (Note: e.g. for a smooth genus-2 curve, F = T^2 + 4 T + 6 + 4 T^{-1} + T^{-2}
    gives n_2 = 1, n_1 = 8, n_0 = 16, wait: check (T + 2 + T^{-1})^2 =
    T^2 + 4 T + 6 + 4 T^{-1} + T^{-2}!)
4. Vanishing-genus / zero-GV check:
   If c_d != 0 then n_d != 0 (exact maximal genus detection!).

Not formalized: perverse sheaf decomposition theorem (BBDG) and geometric
construction of BPS/GV invariants from D2-D0 moduli spaces on CY 3-folds.

Conventions: Laurent polynomials live in LaurentPolynomial Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_378709

open LaurentPolynomial

/-- The g-th Gopakumar-Vafa basis element (T - 2 + T^{-1})^g in Z[T, T^{-1}]. -/
noncomputable def gvElem (g : ℕ) : LaurentPolynomial ℤ :=
  (T 1 - 2 + T (-1)) ^ g

/-- Standard symmetric Laurent polynomial c_0 + sum_{k=1}^d c_k (T^k + T^{-k}). -/
noncomputable def symLaurent (d : ℕ) (c : ℕ → ℤ) : LaurentPolynomial ℤ :=
  C (c 0) + ∑ k ∈ Finset.Icc 1 d, C (c k) * (T (k : ℤ) + T (-(k : ℤ)))

/-- Evaluation of a Laurent polynomial at T = 1 (sum of all coefficients). -/
noncomputable def evalOne : LaurentPolynomial ℤ →+* ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)

theorem main : (∀ g : ℕ, (∀ k : ℤ, g < k.natAbs → (gvElem g).coeff k = 0) ∧ (gvElem g).coeff (g : ℤ) = 1 ∧ (∀ k : ℤ, (gvElem g).coeff (-k) = (gvElem g).coeff k)) ∧ (∀ (d : ℕ) (c : ℕ → ℤ), ∃ n : Fin (d + 1) → ℤ, symLaurent d c = ∑ g : Fin (d + 1), C (n g) * gvElem g.val ∧ n ⟨d, by omega⟩ = c d) ∧ (∀ (d : ℕ) (n1 n2 : Fin (d + 1) → ℤ), (∑ g : Fin (d + 1), C (n1 g) * gvElem g.val) = (∑ g : Fin (d + 1), C (n2 g) * gvElem g.val) → n1 = n2) ∧ (∀ (d : ℕ) (n : Fin (d + 1) → ℤ), evalOne (∑ g : Fin (d + 1), C (n g) * gvElem g.val) = n ⟨0, by omega⟩) ∧ (∀ (c0 c1 c2 : ℤ), symLaurent 0 (fun _ => c0) = C c0 * gvElem 0 ∧ symLaurent 1 (fun k => if k = 1 then c1 else c0) = C (c0 + 2 * c1) * gvElem 0 + C c1 * gvElem 1 ∧ symLaurent 2 (fun k => if k = 0 then c0 else if k = 1 then c1 else c2) = C (c0 + 2 * c1 + 2 * c2) * gvElem 0 + C (c1 + 4 * c2) * gvElem 1 + C c2 * gvElem 2) := by sorry

end OMA.S_mo_378709
