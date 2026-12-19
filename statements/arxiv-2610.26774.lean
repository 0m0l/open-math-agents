import Mathlib

/-!
# The universal Q_κ identity

Source: https://arxiv.org/abs/2610.26774, Theorem Qidentity (P. Belkale and N. Fakhruddin,
"Weights of KZ motives and quantum groups"), in the section on the Pieri formula.

Setting (the paper's equation Qdef): K > 1 is an integer, [x]_K ∈ {0, ..., K - 1} is the
remainder of an integer x modulo K, δ = [d]_K with 1 ≤ δ ≤ K - 1, and for every integer H
  Q_κ(H) = 1 if 1 ≤ [δH]_K ≤ δ, and Q_κ(H) = t otherwise.
Theorem: if integers A_pq (1 ≤ p < q ≤ N) satisfy A_pr = A_pq + A_qr for p < q < r, then
  Σ_r Π_{p<r} Q_κ(A_pr + 1) Π_{q>r} Q_κ(A_rq) = Σ_r Π_{p<r} Q_κ(A_pr) Π_{q>r} Q_κ(A_rq + 1).

Conventions: t is a formal variable, so the identity is stated in Polynomial ℤ with t = X.
Indices are 0-indexed (Fin N), A is a function on all pairs and only its values with p < q are
used, [x]_K is Int.emod x K, and δ is any natural number with 1 ≤ δ < K (the paper's δ = [d]_K
is of this form; no coprimality of K and d is assumed).

Credit: @yhay81

Not stated: the Pieri formula and the weight results the paper derives from this identity.
-/

namespace OMA.S_arxiv_2610_26774

open Polynomial

/-- Q_κ(H) = 1 if 1 ≤ [δH]_K ≤ δ, and t otherwise. -/
noncomputable def Q (K δ : ℕ) (H : ℤ) : ℤ[X] :=
  if 1 ≤ ((δ : ℤ) * H) % K ∧ ((δ : ℤ) * H) % K ≤ δ then 1 else X

theorem main : ∀ (K δ : ℕ), 1 ≤ δ → δ < K →
    ∀ (N : ℕ) (A : Fin N → Fin N → ℤ),
      (∀ p q r : Fin N, p < q → q < r → A p r = A p q + A q r) →
      ∑ r : Fin N, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r + 1)) *
          (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q)) =
        ∑ r : Fin N, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r)) *
          (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q + 1)) := by
  sorry

end OMA.S_arxiv_2610_26774
