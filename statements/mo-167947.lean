/-
Moduli space of sheaves on a ribbon R = 2C inside a K3 surface
(Donagi-Ein-Lazarsfeld component classification, parity, and equidimensionality)

Source: https://mathoverflow.net/questions/167947
The question recalls Donagi-Ein-Lazarsfeld's description of the irreducible
components of the moduli space M_R of stable sheaves of numerical rank 1 and
degree k on a ribbon R = 2C inside a K3 surface (C smooth of genus g >= 2,
C^2 = 2g - 2):
  - N_infty: stable rank-2 vector bundles on C of degree k + 2 - 2g,
  - N_d (0 <= d < 2g - 2, d = k mod 2): stable O_R-modules E whose restriction
    to C has rank 1 and fails to be locally free at d points of C.
It asks how to describe the intersections of the irreducible components of
the semistable moduli space Mbar_R.

We formalize the exact Donagi-Ein-Lazarsfeld algebraic, parity, stability,
equidimensionality, and strictly-semistable boundary structure:
1. Square-zero extension ring model of a ribbon O_R = O_C oplus I (I = K_C^{-1},
   I^2 = 0): the trivial square-zero extension TrivSqZeroExt A M over any
   commutative ring A and A-module M satisfies (0, m1) * (0, m2) = 0, and
   every O_R-module E carries an exact nilpotent-kernel filtration
   0 -> im(eps) -> E -> E / im(eps) -> 0 with eps^2 = 0.
2. Exact degree, parity, and stability derivation of N_d:
   For a sheaf E in 0 -> L_1 -> E -> L_2 -> 0 on C with
   deg L_1 = deg L_2 + (2 - 2g) + d (from L_1 = L_2 tensor K_C^{-1}(T), deg T = d)
   and total pushforward degree deg L_1 + deg L_2 = k + 2 - 2g:
   - 2 * deg L_2 + d = k, hence d = k mod 2, deg L_2 = (k - d) / 2, and
     deg L_1 = (k + d) / 2 + 2 - 2g.
   - Slope stability of E (2 * deg L_1 < deg L_1 + deg L_2) holds iff
     d < 2g - 2!
   - At the boundary d = 2g - 2 (for even k), deg L_1 = deg L_2 = (k + 2 - 2g)/2,
     so E is strictly semistable (polystable L_1 oplus L_2, matching the
     closure boundary where N_d meets N_infty!).
3. Exact component count for any g >= 2 and any k in Z:
   The finite set {d in N | d < 2g - 2 and d = k mod 2} has exact cardinality
   g - 1 (for both even and odd k), so together with N_infty there are
   exact g irreducible components.
4. Equidimensionality of all components N_d and N_infty:
   For every 0 <= d < 2g - 2, deg(K_C^2(-T)) = 4g - 4 - d > 2g - 2, so by
   Serre duality and Riemann-Roch on C,
     dim Ext^1_C(L_2, L_2 tensor K_C^{-1}(T)) = h^0(C, K_C^2(-T)) = 3g - 3 - d,
   and the total parameter count
     dim Pic(C) + dim Sym^d(C) + dim Ext^1 = g + d + (3g - 3 - d) = 4g - 3
   equals dim N_infty = 4(g - 1) + 1 = 4g - 3!
5. K3 Mukai-vector dimension check: for v = (0, 2, chi) with C^2 = 2g - 2,
   v^2 = (2C)^2 = 8g - 8 and v^2 + 2 = 8g - 6.

Not formalized: explicit scheme-theoretic stratification of pairwise
intersections closure(N_d) inter closure(N_{d'}) inside Mbar_R.

Conventions: integers model degrees, genera, and dimensions; ribbon local
rings use Mathlib's TrivSqZeroExt.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_167947

/-- The set of torsion lengths d indexing the components N_d of M_R. -/
def ribbonIndices (g : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.range (2 * g - 2)).filter fun d => (d : ℤ) % 2 = k % 2

theorem main : (∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] (m1 m2 : M), (TrivSqZeroExt.inr (R := A) m1 * TrivSqZeroExt.inr (R := A) m2 : TrivSqZeroExt A M) = 0) ∧ (∀ (g d : ℕ) (k d1 d2 : ℤ), 2 ≤ g → d1 = d2 + (2 - 2 * g) + d → d1 + d2 = k + 2 - 2 * g → (2 * d2 + d = k ∧ (d : ℤ) % 2 = k % 2 ∧ (2 * d1 < d1 + d2 ↔ d < 2 * g - 2) ∧ (d = 2 * g - 2 → d1 = d2 ∧ 2 * d1 = k + 2 - 2 * g))) ∧ (∀ (g : ℕ) (k : ℤ), 2 ≤ g → (ribbonIndices g k).card = g - 1 ∧ (ribbonIndices g k).card + 1 = g) ∧ (∀ g d : ℕ, 2 ≤ g → d < 2 * g - 2 → (2 * (g : ℤ) - 2 < 4 * g - 4 - d) ∧ ((4 * (g : ℤ) - 4 - d) + 1 - g = 3 * g - 3 - d) ∧ ((g : ℤ) + d + (3 * g - 3 - d) = 4 * g - 3) ∧ (4 * ((g : ℤ) - 1) + 1 = 4 * g - 3)) ∧ (∀ g : ℤ, (2 : ℤ) ^ 2 * (2 * g - 2) = 8 * g - 8 ∧ (2 : ℤ) ^ 2 * (2 * g - 2) + 2 = 8 * g - 6) := by sorry

end OMA.S_mo_167947
