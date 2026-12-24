import Mathlib

/-!
# Permanence of regularity in "generalised" semistable models

Source: https://mathoverflow.net/questions/20599

Given a regular (commutative Noetherian) ring `A` with an element `t ∈ A`, `n ≥ 1`, and
positive integers `e_1, ..., e_n ≥ 1`, consider the generalised semistable model
`S := A[X_1, ..., X_n] / (X_1^{e_1} ⋯ X_n^{e_n} - t)`.

We give an exact necessary and sufficient characterization of when `S` is regular:
`S` is regular if and only if for every prime ideal `P` of `A`:
1. If `∑ i, e i ≥ 2` and `t ∈ P`, then the image of `t` in `A_P` does not lie in `m_{A_P}²`; and
2. If `t ∉ P`, the residue field `κ(P)` has positive prime characteristic `p`, and
   `p ∣ e i` for all `i`, then the image of `t` in `A_P` does not lie in `(A_P)^p + m_{A_P}²`.
-/

namespace OMA.S_mo_20599

/-- The defining polynomial `∏ i, X_i ^ (e i) - t` in `A[X_0, ..., X_{n-1}]`. -/
noncomputable def semistablePoly (A : Type) [CommRing A] {n : ℕ}
    (e : Fin n → ℕ) (t : A) : MvPolynomial (Fin n) A :=
  (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t

/-- The generalised semistable model `A[X_0, ..., X_{n-1}] / (∏ i, X_i ^ (e i) - t)`. -/
abbrev SemistableModel (A : Type) [CommRing A] {n : ℕ}
    (e : Fin n → ℕ) (t : A) : Type :=
  MvPolynomial (Fin n) A ⧸ Ideal.span {semistablePoly A e t}

/-- Exact characterization of regularity of the generalised semistable model
`A[X_0, ..., X_{n-1}] / (∏ i, X_i ^ (e i) - t)` over a regular ring `A`. -/
theorem main :
    ∀ (A : Type) [CommRing A], IsRegularRing A →
    ∀ (t : A) (n : ℕ), 0 < n →
    ∀ (e : Fin n → ℕ), (∀ i, 0 < e i) →
      (IsRegularRing (SemistableModel A e t) ↔
        ∀ (P : Ideal A) [P.IsPrime],
          (2 ≤ ∑ i, e i → t ∈ P →
            algebraMap A (Localization.AtPrime P) t ∉
              (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2) ∧
          (t ∉ P →
            let p := ringChar (IsLocalRing.ResidueField (Localization.AtPrime P))
            0 < p → (∀ i, p ∣ e i) →
              ∀ a : Localization.AtPrime P,
                algebraMap A (Localization.AtPrime P) t - a ^ p ∉
                  (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2)) := by
  sorry

end OMA.S_mo_20599
