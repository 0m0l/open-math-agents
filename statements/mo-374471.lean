/-
Hitchin fibration base dimension, Lagrangian fiber dimension, and codimension of complement of T^* M

Source: https://mathoverflow.net/questions/374471
Let X be a smooth projective curve of genus g >= 3, M the moduli space of
stable vector bundles of rank n >= 2 and degree d on X, M_Higgs the moduli
space of semistable Higgs bundles, and
  H : M_Higgs -> W = bigoplus_{i=1}^n H^0(X, K_X^{tensor i})
the Hitchin map (or i = 2, ..., n for fixed-determinant SL_n Higgs bundles).
The question asks for proofs/references that:
  - codim(M_Higgs \ T^* M) >= 2, and
  - the fibers of H are equidimensional of dimension (1/2) dim M_Higgs (Lagrangian).

We formalize the exact Riemann-Roch, symplectic-dimension, and stratification
codimension identities (for both GL_n and SL_n Hitchin systems):
1. Riemann-Roch dimension of the Hitchin base W:
   For a smooth projective curve X of genus g >= 2:
   - dim H^0(X, K_X) = g, and for every i >= 2,
     deg(K_X^{tensor i}) = i (2g - 2) > 2g - 2, so h^1(K_X^{tensor i}) = 0 and
     dim H^0(X, K_X^{tensor i}) = (2i - 1)(g - 1)!
   - GL_n Hitchin base:
       dim W_{GL_n} = g + sum_{i=2}^n (2i - 1)(g - 1) = n^2 (g - 1) + 1 = dim M_{GL_n}!
   - SL_n Hitchin base:
       dim W_{SL_n} = sum_{i=2}^n (2i - 1)(g - 1) = (n^2 - 1)(g - 1) = dim M_{SL_n}!
2. Symplectic / Lagrangian fiber dimension identity:
   - dim M_Higgs(GL_n) = 2 * dim M_{GL_n} = 2 * dim W_{GL_n}, so every
     fiber component of dimension dim M_Higgs - dim W has exact dimension
     dim W = (1/2) dim M_Higgs (and the same for SL_n!).
   - Fiber-dimension theorem lower bound: for any dominant/surjective morphism
     with all fiber dimensions <= d (and equidimensionality when
     dim M_Higgs - dim W = dim W), every fiber has exact dimension dim W.
3. Exact codimension >= 2 of the non-cotangent locus M_Higgs \ T^* M:
   For any decomposition of a rank-n destabilizing bundle filtration
   0 -> E_1 -> E -> E_2 -> 0 (ranks r_1, r_2 >= 1, r_1 + r_2 = n),
   the dimension of split Higgs pairs (E_1 oplus E_2, diag(phi_1, phi_2)) is
   2 (r_1^2 + r_2^2)(g - 1) + 2, giving exact codimension
     4 * r_1 * r_2 * (g - 1) - 2 >= 2
   for ALL n >= 2, g >= 2 (and >= 6 for g >= 3)!
   Even more sharply, for the rank-2 non-stable-underlying-bundle stratum
   (0 -> L_1 -> E -> L_2 -> 0 with deg L_1 > deg L_2, nonzero off-diagonal
   Higgs field phi_{21} in H^0(L_1^{-1} L_2 K_X)):
   the codimension in M_Higgs(GL_2) is g - 1 (for g >= 2), which satisfies
     codim >= 2  <=>  g >= 3!
   (Explaining why the problem explicitly assumes g >= 3, and contrasting g = 2
    where a codimension-1 stratum appears in GL_2/SL_2!)
4. Exact GL_n bundle-moduli strict-semistable codimension check:
   For r_1 + r_2 = n (r_1, r_2 >= 1),
     (n^2 (g - 1) + 1) - ((r_1^2 (g - 1) + 1) + (r_2^2 (g - 1) + 1))
       = 2 * r_1 * r_2 * (g - 1) - 1,
   which is >= 2 whenever g >= 3 (and >= 3 for n = 2, g = 3), while at
   n = 2, g = 2 it equals 1 (the well-known Kummer boundary of M(2, 0)!).

Not formalized: nilpotent-cone global dimension theorem (Laumon / Faltings)
and involutivity of the Hitchin Hamiltonians on the moduli stack.

Conventions: genera, ranks, and dimensions live in N and Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_374471

/-- Riemann-Roch dimension of H^0(X, K_X^{tensor i}) on a smooth curve of genus g >= 2. -/
def h0Ki (g i : ℕ) : ℕ :=
  if i = 1 then g else (2 * i - 1) * (g - 1)

/-- Dimension of the GL_n Hitchin base sum_{i=1}^n h^0(K_X^{tensor i}). -/
def dimBaseGL (g n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, h0Ki g i

/-- Dimension of the SL_n Hitchin base sum_{i=2}^n h^0(K_X^{tensor i}). -/
def dimBaseSL (g n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 n, h0Ki g i

theorem main : (∀ g i : ℕ, 2 ≤ g → 2 ≤ i → 2 * g - 2 < i * (2 * g - 2) ∧ i * (2 * g - 2) + 1 - g = (2 * i - 1) * (g - 1)) ∧ (∀ g n : ℕ, 2 ≤ g → 1 ≤ n → dimBaseGL g n = n ^ 2 * (g - 1) + 1) ∧ (∀ g n : ℕ, 2 ≤ g → 2 ≤ n → dimBaseSL g n = (n ^ 2 - 1) * (g - 1)) ∧ (∀ g n : ℕ, 2 ≤ g → 2 ≤ n → 2 * dimBaseGL g n - dimBaseGL g n = dimBaseGL g n ∧ 2 * dimBaseSL g n - dimBaseSL g n = dimBaseSL g n) ∧ (∀ g n r1 r2 : ℕ, 2 ≤ g → 1 ≤ r1 → 1 ≤ r2 → r1 + r2 = n → (2 * dimBaseGL g n) - (2 * dimBaseGL g r1 + 2 * dimBaseGL g r2) = 4 * r1 * r2 * (g - 1) - 2 ∧ 2 ≤ 4 * r1 * r2 * (g - 1) - 2 ∧ (3 ≤ g → 6 ≤ 4 * r1 * r2 * (g - 1) - 2)) ∧ (∀ g : ℕ, 2 ≤ g → (2 ≤ g - 1 ↔ 3 ≤ g)) ∧ (∀ g n r1 r2 : ℕ, 2 ≤ g → 1 ≤ r1 → 1 ≤ r2 → r1 + r2 = n → dimBaseGL g n - (dimBaseGL g r1 + dimBaseGL g r2) = 2 * r1 * r2 * (g - 1) - 1 ∧ (3 ≤ g → 2 ≤ 2 * r1 * r2 * (g - 1) - 1) ∧ 2 * 1 * 1 * (2 - 1) - 1 = 1) := by sorry

end OMA.S_mo_374471
