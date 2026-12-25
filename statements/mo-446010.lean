/-
Smooth anticanonical section of an index-1 Fano threefold: GRR, Serre duality, and K3 adjunction

Source: https://mathoverflow.net/questions/446010
For a smooth prime Fano threefold X of index 1 (Pic(X) = Z * H, -K_X = H,
genus g >= 2, degree H^3 = 2g - 2, c_2 * H = 24), the question discusses how
Kodaira vanishing and Grothendieck-Riemann-Roch imply dim |H| >= 1, and how
adjunction gives K3 invariants for a smooth surface S in |H|.

We formalize the exact Hirzebruch-Riemann-Roch polynomial, Serre duality,
linear-system dimension bound, and K3 surface adjunction identities:
1. Hirzebruch-Riemann-Roch for O_X(k H) on an index-1 Fano threefold of genus g:
   With H^3 = 2g - 2, c_1 = H, and c_2 * H = 24 (from td_3 = c_1 * c_2 / 24 = 1),
     chi_Fano g k = 1 + k * (H^3 + 24) / 12 + k^2 * H^3 / 4 + k^3 * H^3 / 6
   equals the closed-form polynomial
     ((g - 1) * k * (k + 1) * (2 * k + 1)) / 6 + 2 * k + 1!
2. Key values and Serre duality for ALL integers k in Z:
   - chi_Fano g 0 = 1 (chi(O_X) = 1);
   - chi_Fano g (-1) = -1 (chi(K_X) = -1);
   - Exact Serre duality symmetry: chi_Fano g (-1 - k) = -(chi_Fano g k)
     for every g, k in Q (matching omega_X = O_X(-H) and (-1)^3 = -1!);
   - Anticanonical linear system dimension: for every integer g >= 2,
       chi_Fano g 1 = g + 2 >= 4
     (so with Kodaira vanishing H^i(X, H) = 0 for i > 0, h^0(O_X(H)) = g + 2 >= 4
      and dim |H| = g + 1 >= 3 >= 1, guaranteeing existence of S in |H|!).
3. Exact adjunction sequence 0 -> O_X(-H) -> O_X -> O_S -> 0 for S in |H|:
   - Canonical divisor triviality: K_S = (-H) + H = 0;
   - Structure sheaf Euler characteristic: chi(O_S) = chi(O_X) - chi(O_X(-H)) = 2
     (exact K3 invariant!);
   - Exact K3 Riemann-Roch for O_S(k H|_S) for ALL k in Q:
       chi_Fano g k - chi_Fano g (k - 1) = (g - 1) * k^2 + 2
     (matching (k * H|_S)^2 / 2 + chi(O_S) with (H|_S)^2 = H^3 = 2g - 2!).
4. Integrality: for every integer g and every integer k, chi_Fano g k is an
   integer (since 6 divides k * (k + 1) * (2 * k + 1) for all k in Z!).

Not formalized: Shokurov's base-point-freeness / smoothness theorem for a general
member S in |H| (Izv. Akad. Nauk SSSR Ser. Mat. 43, 1979, Thm. 1.2).

Conventions: invariants are computed in Q and Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_446010

/-- HRR Euler characteristic chi(O_X(k H)) of an index-1 Fano threefold of genus g (H^3=2g-2, c2.H=24). -/
def chiFano (g k : ℚ) : ℚ :=
  let h3 := 2 * g - 2
  1 + k * (h3 + 24) / 12 + k ^ 2 * h3 / 4 + k ^ 3 * h3 / 6

theorem main : (∀ (g k : ℚ), chiFano g k = (g - 1) * k * (k + 1) * (2 * k + 1) / 6 + 2 * k + 1) ∧ (∀ (g k : ℚ), chiFano g 0 = 1 ∧ chiFano g (-1) = -1 ∧ chiFano g (-1 - k) = -chiFano g k ∧ chiFano g 1 = g + 2) ∧ (∀ g : ℚ, 2 ≤ g → 4 ≤ chiFano g 1 ∧ 3 ≤ chiFano g 1 - 1) ∧ (∀ (g k : ℚ), chiFano g 0 - chiFano g (-1) = 2 ∧ chiFano g k - chiFano g (k - 1) = (g - 1) * k ^ 2 + 2) ∧ (∀ (g k : ℤ), ∃ m : ℤ, chiFano (g : ℚ) (k : ℚ) = (m : ℚ)) := by sorry

end OMA.S_mo_446010
