import Mathlib

/-!
# Exact differentials 1/prod (x-P_j)^(e_j) in characteristic p
Source: https://mathoverflow.net/questions/331734

Let k be an algebraically closed field of characteristic p and 1 < e_i < p.  The asker asks for
conditions on the e_i under which omega = 1 / prod_j (x - P_j)^(e_j) is a derivative of a rational
function for some pairwise distinct P_j in k, equivalently Res_{P_j}(omega) = 0 for all j.  The asker
conjectures (necessity proved by Petrov) the criterion sum e_j >= p + n, notes it holds for n = 2, 3
and that it is not sufficient for n = 4.

`res e P j` is the residue of omega at P_j: the coefficient of t^(e_j - 1) in the expansion
prod_{i != j} (t + P_j - P_i)^(-e_i) as a power series in t = x - P_j.

The theorem proves, over any algebraically closed field of characteristic p:
1. (n = 2) a pair of distinct points making omega exact exists iff e_0 + e_1 >= p + 2, so the
   conjectured criterion sum e_j >= p + n is exactly right for n = 2;
2. (n = 4, p = 5) the criterion is not sufficient: for e = (2,2,2,4) one has sum e_j = 10 >= p + 4
   but for no four pairwise distinct points are all four residues zero.
-/

namespace OMA.S_mo_331734

/-- Residue at `P j` of `1 / prod_i (x - P i)^(e i)`, via the expansion at `x = P j + t`. -/
noncomputable def res {k : Type*} [Field k] {n : ℕ} (e : Fin n → ℕ) (P : Fin n → k)
    (j : Fin n) : k :=
  PowerSeries.coeff (e j - 1)
    (∏ i ∈ Finset.univ.erase j,
      ((PowerSeries.X + PowerSeries.C (P j - P i)) ^ e i)⁻¹)

theorem main : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
    (∀ e : Fin 2 → ℕ, (∀ i, 1 < e i ∧ e i < p) →
      ((∃ P : Fin 2 → k, Function.Injective P ∧ ∀ j, res e P j = 0) ↔ p + 2 ≤ e 0 + e 1)) ∧
    (p = 5 → p + 4 ≤ 2 + 2 + 2 + 4 ∧
      ¬ ∃ P : Fin 4 → k, Function.Injective P ∧ ∀ j, res ![2, 2, 2, 4] P j = 0) := by
  sorry

end OMA.S_mo_331734
