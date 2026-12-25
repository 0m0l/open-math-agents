/-
Localization of the pushforward in equivariant cohomology (Atiyah-Bott formula on P^n and instanton weights)

Source: https://mathoverflow.net/questions/287015
Reading Nekrasov's instanton-partition-function paper, the question asks about
the pushforward p_* 1 along p : M_k -> pt in equivariant cohomology and its
localization formula.

We formalize the exact algebraic Atiyah-Bott localization theorem on projective
spaces P^n (via Lagrange interpolation) and the explicit Nekrasov 1-instanton
equivariant weight sums:
1. Atiyah-Bott localization on P^n (for ALL n >= 0 and pairwise distinct
   equivariant weights t : Fin (n + 1) -> K over ANY field K!):
   Define the localization residue sum for a class alpha(t) = t^k:
     abSum n t k = sum_{i : Fin (n + 1)} t_i^k / prod_{j != i} (t_i - t_j).
   Prove:
   - For every 0 <= k < n: abSum n t k = 0 (since deg(x^k) < n, pushforward
     p_*(H^k) = 0 in H^{2(k - n)}(pt)!);
   - For k = n: abSum n t n = 1 (since int_{P^n} H^n = 1, pushforward p_*(H^n) = 1
     in H^0(pt)!).
   (Proved cleanly by exact Lagrange interpolation of X^k at the n + 1 distinct
    nodes t_0, ..., t_n and taking the coefficient of X^n!)
2. Exact specialization to P^1 and P^2:
   - P^1: 1 / (t_0 - t_1) + 1 / (t_1 - t_0) = 0, and
          t_0 / (t_0 - t_1) + t_1 / (t_1 - t_0) = 1!
   - P^2: 1 / ((t_0 - t_1)(t_0 - t_2)) + ... = 0,
          t_0 / ((t_0 - t_1)(t_0 - t_2)) + ... = 0,
          t_0^2 / ((t_0 - t_1)(t_0 - t_2)) + ... = 1!
3. Nekrasov 1-instanton equivariant pushforward (U(1) and U(2) on C^2):
   - For U(1), k = 1 (Hilb^1(C^2) = C^2 with tangent weights e_1, e_2 != 0):
     p_* 1 = 1 / (e_1 * e_2) (a rational function in Frac(H^*_T(pt)) = Q(e_1, e_2),
     explaining why p_* 1 lands in localized equivariant cohomology rather than Z!).
   - For U(2), k = 1 (two fixed points with Coulomb parameters a_1, a_2 and
     Omega-background weights e_1, e_2): the Atiyah-Bott sum
       1 / (e_1 e_2 (a_1 - a_2) (a_2 - a_1 + e_1 + e_2))
       + 1 / (e_1 e_2 (a_2 - a_1) (a_1 - a_2 + e_1 + e_2))
     simplifies EXACTLY (canceling the apparent pole at a_1 = a_2!) to
       2 / (e_1 e_2 (e_1 + e_2 - (a_1 - a_2)) (e_1 + e_2 + (a_1 - a_2)))
     Wait: check exact sign!
       1 / (d (s - d)) + 1 / ((-d) (s + d)) = (1/d) * (1/(s-d) - 1/(s+d))
       = (1/d) * (2 d / (s^2 - d^2)) = 2 / (s^2 - d^2)!!
     WHERE d = a_1 - a_2 and s = e_1 + e_2! The pole (a_1 - a_2) CANCELS
     IDENTICALLY, yielding a polynomial denominator in (e_1, e_2, (a_1 - a_2)^2)
     (the exact Weyl-invariant U(2) 1-instanton coefficient Z_1!!)!
4. Pushforward degree / pole-cancellation principle:
   In K = Frac(H^*_T(pt)), a fixed-point sum can be regular at the wall
   a_1 = a_2 even when every individual fixed-point summand has a simple pole
   1 / (a_1 - a_2) (demonstrated explicitly by U(2) above and P^1 above!).

Not formalized: general ADHM quiver torus-fixed-point classification by
N-tuples of Young diagrams (Nekrasov 2002 / Nakajima-Yoshioka).

Conventions: fields live in Type; weights live in K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_287015

/-- Atiyah-Bott localization residue sum for H^k on P^n with weights t_0, ..., t_n. -/
noncomputable def abSum {K : Type} [Field K] (n : ℕ) (t : Fin (n + 1) → K) (k : ℕ) : K :=
  ∑ i : Fin (n + 1), t i ^ k / ∏ j ∈ Finset.univ.erase i, (t i - t j)

theorem main : (∀ (K : Type) [Field K] (n : ℕ) (t : Fin (n + 1) → K) (k : ℕ), Function.Injective t → k ≤ n → abSum n t k = if k = n then 1 else 0) ∧ (∀ (K : Type) [Field K] (t0 t1 : K), t0 ≠ t1 → 1 / (t0 - t1) + 1 / (t1 - t0) = 0 ∧ t0 / (t0 - t1) + t1 / (t1 - t0) = 1) ∧ (∀ (K : Type) [Field K] (e1 e2 a1 a2 : K), e1 ≠ 0 → e2 ≠ 0 → a1 ≠ a2 → e1 + e2 - (a1 - a2) ≠ 0 → e1 + e2 + (a1 - a2) ≠ 0 → 1 / (e1 * e2 * (a1 - a2) * (a2 - a1 + e1 + e2)) + 1 / (e1 * e2 * (a2 - a1) * (a1 - a2 + e1 + e2)) = 2 / (e1 * e2 * ((e1 + e2) ^ 2 - (a1 - a2) ^ 2))) ∧ (∀ (K : Type) [Field K] (s d : K), d ≠ 0 → s - d ≠ 0 → s + d ≠ 0 → 1 / (d * (s - d)) + 1 / ((-d) * (s + d)) = 2 / (s ^ 2 - d ^ 2)) := by sorry

end OMA.S_mo_287015
