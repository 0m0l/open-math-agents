import Mathlib

/-!
# Hall-Littlewood polynomials R_lambda of non-dominant weights, rank n = 2
Source: https://mathoverflow.net/questions/411889

The asker defines, for an arbitrary weight lambda in N^n,
  R_lambda(x;t) = sum_{w in S_n} w . ( x^lambda * prod_{i<j} (x_i - t x_j)/(x_i - x_j) )
and asks for the coefficients A^lambda_mu(t) expressing R_lambda in the dominant R_mu.
Here R is the literal S_n-sum for n = 2, evaluated at a point x : Fin 2 -> F of any field F
with x 0 ≠ x 1 and 1 + t ≠ 0 (so it holds for the generic variables and t over Q(t)).
Claim (straightening for n = 2): for a < b,
  R_(a,b) = t R_(b,a) - (1 - t^2) sum_{j < (b-a)/2} t^j c_j R_(b-1-j, a+1+j),
with c_j = 1/(1+t) when b - a = 2j+2 (the term mu = (m,m)) and c_j = 1 otherwise.
All weights on the right are dominant, so this is the explicit A^lambda_mu(t) for n = 2.
-/

namespace OMA.S_mo_411889

/-- The sum over the symmetric group S_n of w applied to x^l prod_{i<j} (x_i - t x_j)/(x_i - x_j). -/
noncomputable def R {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F) (l : Fin n → ℕ) : F :=
  ∑ w : Equiv.Perm (Fin n), (∏ i, x (w i) ^ l i) *
    ∏ i : Fin n, ∏ j : Fin n, if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1

theorem main : ∀ {F : Type*} [Field F] (x : Fin 2 → F) (t : F), x 0 ≠ x 1 → 1 + t ≠ 0 →
    ∀ a b : ℕ, a < b →
      R x t ![a, b] = t * R x t ![b, a] - (1 - t ^ 2) *
        ∑ j ∈ Finset.range ((b - a) / 2),
          t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) * R x t ![b - 1 - j, a + 1 + j] := by
  sorry

end OMA.S_mo_411889
