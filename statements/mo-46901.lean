import Mathlib.Data.Nat.GCD.Basic

/-
Problem: mo-46901
Title: Computations in the Deligne-Mumford compactification with marked points

We formalize the explicit Harris-Mumford admissible-cover degeneration of the
1-parameter family of cyclic Galois covers of the projective line
  C_lambda : w^N = z^a * (z - 1)^b * (z - lambda)^c
branched over {0, 1, lambda, infinity} as lambda -> 0 in the Deligne-Mumford
compactification M_bar_{g,n}, both when all lifts of {0, 1, lambda, infinity}
are marked and when no points are marked.
-/

namespace OMA.S_mo_46901

/-- Parameters of a connected degree-N cyclic cover
`w^N = z^a (z - 1)^b (z - lambda)^c` of `P^1` branched over
`0, 1, lambda, infinity` with exponents `(a, b, c, d)` satisfying
`N ∣ (a + b + c + d)` and `gcd(N, a, b, c) = 1`. -/
structure CyclicCover4 where
  N : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  hN : 2 ≤ N
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  hsum : N ∣ a + b + c + d
  hconn : Nat.gcd (Nat.gcd N a) (Nat.gcd b c) = 1

/-- Total number of marked points on the smooth fiber `C_lambda` when all lifts
of `0, 1, lambda, infinity` are marked. -/
def smoothMarkedCount (C : CyclicCover4) : Nat :=
  Nat.gcd C.N C.a + Nat.gcd C.N C.b + Nat.gcd C.N C.c + Nat.gcd C.N C.d

/-- Smooth fiber genus given by the Riemann-Hurwitz formula. -/
def smoothGenus (C : CyclicCover4) : Nat :=
  (2 * C.N + 2 - smoothMarkedCount C) / 2

/-- Number of nodes of the admissible-cover limit `C_0 = C_1 ∪ C_2` lying over
the node `q` of the nodal base `P_1 ∪_q P_2` in `M_bar_{0,4}`. -/
def nodeCount (C : CyclicCover4) : Nat :=
  Nat.gcd C.N (C.a + C.c)

/-- Number of irreducible components of the outer limit curve
`C_1 : w_1^N = z^(a+c) (z - 1)^b` over `P_1`. -/
def outerCompCount (C : CyclicCover4) : Nat :=
  Nat.gcd (Nat.gcd C.N (C.a + C.c)) C.b

/-- Number of irreducible components of the bubble limit curve
`C_2 : w_2^N = (-1)^b u^a (u - 1)^c` over the exceptional `P_2`. -/
def bubbleCompCount (C : CyclicCover4) : Nat :=
  Nat.gcd (Nat.gcd C.N C.a) C.c

/-- Degree of each irreducible component of `C_1` over `P_1`. -/
def outerDeg (C : CyclicCover4) : Nat :=
  C.N / outerCompCount C

/-- Degree of each irreducible component of `C_2` over `P_2`. -/
def bubbleDeg (C : CyclicCover4) : Nat :=
  C.N / bubbleCompCount C

/-- Number of special points (nodes plus lifts of `1` and `infinity`) on each
irreducible component of `C_1` in the marked limit. -/
def outerMarkedSpecial (C : CyclicCover4) : Nat :=
  nodeCount C / outerCompCount C +
    Nat.gcd C.N C.b / outerCompCount C +
    Nat.gcd C.N C.d / outerCompCount C

/-- Number of special points (nodes plus lifts of `0` and `lambda`) on each
irreducible component of `C_2` in the marked limit. -/
def bubbleMarkedSpecial (C : CyclicCover4) : Nat :=
  nodeCount C / bubbleCompCount C +
    Nat.gcd C.N C.a / bubbleCompCount C +
    Nat.gcd C.N C.c / bubbleCompCount C

/-- Number of special points (nodes only) on each irreducible component of `C_1`
when no points are marked. -/
def outerUnmarkedSpecial (C : CyclicCover4) : Nat :=
  nodeCount C / outerCompCount C

/-- Number of special points (nodes only) on each irreducible component of `C_2`
when no points are marked. -/
def bubbleUnmarkedSpecial (C : CyclicCover4) : Nat :=
  nodeCount C / bubbleCompCount C

/-- Genus of each irreducible component of `C_1` by Riemann-Hurwitz. -/
def outerCompGenus (C : CyclicCover4) : Nat :=
  (outerDeg C + 2 - outerMarkedSpecial C) / 2

/-- Genus of each irreducible component of `C_2` by Riemann-Hurwitz. -/
def bubbleCompGenus (C : CyclicCover4) : Nat :=
  (bubbleDeg C + 2 - bubbleMarkedSpecial C) / 2

/-- Deligne-Mumford stability index `2g - 2 + s` of an irreducible component of
genus `g` with `s` special points; the component is stable iff this is `> 0`. -/
def dmEulerChar (g s : Nat) : Int :=
  2 * (g : Int) - 2 + (s : Int)

/-- Arithmetic genus `sum_v g_v + |E| - |V| + 1` of the connected nodal limit
curve `C_0 = C_1 ∪ C_2`. -/
def arithmeticGenus (C : CyclicCover4) : Int :=
  (outerCompCount C : Int) * (outerCompGenus C : Int) +
    (bubbleCompCount C : Int) * (bubbleCompGenus C : Int) +
    (nodeCount C : Int) - (outerCompCount C : Int) - (bubbleCompCount C : Int) + 1

/-- Complete bipartite connectedness of the dual graph of `C_1 ∪ C_2`: every
component `i < k_1` of `C_1` and every component `j < k_2` of `C_2` are joined
by at least one node `e < m` under the cyclic-group gluing `e ↦ (e % k_1, e % k_2)`. -/
def dualGraphBipartiteConnected (C : CyclicCover4) : Prop :=
  0 < outerCompCount C ∧ 0 < bubbleCompCount C ∧ 0 < nodeCount C ∧
    ∀ i j : Nat, i < outerCompCount C → j < bubbleCompCount C →
      ∃ e : Nat, e < nodeCount C ∧
        e % outerCompCount C = i ∧ e % bubbleCompCount C = j

/-- Main theorem for `mo-46901`:
1. Smooth fiber Riemann-Hurwitz integrality and marked stability (`2g - 2 + n = 2N`).
2. Explicit admissible-cover degeneration `C_0 = C_1 ∪_m C_2` as `lambda -> 0`:
   exact divisibilities, complete bipartite dual-graph connectedness, component
   genus integrality, and arithmetic genus conservation `p_a(C_0) = g`.
3. Automatic Deligne-Mumford stability when all lifts of `{0, 1, lambda, infinity}`
   are marked: every component of `C_1` and `C_2` has strictly positive stability
   index (`N / k_1 > 0` and `N / k_2 > 0`), so no component is contracted.
4. Exact unmarked stability criteria (`gcd(N,b) + gcd(N,d) < N` for `C_1` and
   `gcd(N,a) + gcd(N,c) < N` for `C_2`) together with two explicit contrasting
   examples:
   - `(N, a, b, c, d) = (5, 1, 1, 1, 2)` (`g = 4`, two genus-2 components joined
     at 1 node, strictly stable even with `n = 0`, refuting the naive limit
     `w^5 = z^2(z - 1)` of genus 2);
   - `(N, a, b, c, d) = (4, 2, 1, 2, 3)` (`g = 2`, `k_1 = 1`, `k_2 = 2`, `m = 4`,
     all components stable when marked, whereas both bubble components have
     `2g_2 - 2 + s_2 = 0` and must be contracted when `n = 0`). -/
theorem main :
    (∀ C : CyclicCover4,
      smoothMarkedCount C ≤ 2 * C.N + 2 ∧
      2 ∣ (2 * C.N + 2 - smoothMarkedCount C) ∧
      dmEulerChar (smoothGenus C) (smoothMarkedCount C) = 2 * (C.N : Int) ∧
      0 < dmEulerChar (smoothGenus C) (smoothMarkedCount C)) ∧
    (∀ C : CyclicCover4,
      outerCompCount C ∣ nodeCount C ∧
      bubbleCompCount C ∣ nodeCount C ∧
      outerCompCount C * bubbleCompCount C ∣ nodeCount C ∧
      Nat.gcd (outerCompCount C) (bubbleCompCount C) = 1 ∧
      dualGraphBipartiteConnected C ∧
      outerMarkedSpecial C ≤ outerDeg C + 2 ∧
      2 ∣ (outerDeg C + 2 - outerMarkedSpecial C) ∧
      bubbleMarkedSpecial C ≤ bubbleDeg C + 2 ∧
      2 ∣ (bubbleDeg C + 2 - bubbleMarkedSpecial C) ∧
      arithmeticGenus C = (smoothGenus C : Int)) ∧
    (∀ C : CyclicCover4,
      dmEulerChar (outerCompGenus C) (outerMarkedSpecial C) = (outerDeg C : Int) ∧
      0 < dmEulerChar (outerCompGenus C) (outerMarkedSpecial C) ∧
      dmEulerChar (bubbleCompGenus C) (bubbleMarkedSpecial C) = (bubbleDeg C : Int) ∧
      0 < dmEulerChar (bubbleCompGenus C) (bubbleMarkedSpecial C)) ∧
    ((∀ C : CyclicCover4,
      (0 < dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) ↔
        Nat.gcd C.N C.b + Nat.gcd C.N C.d < C.N) ∧
      (0 < dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C) ↔
        Nat.gcd C.N C.a + Nat.gcd C.N C.c < C.N)) ∧
     (∃ C : CyclicCover4,
      C.N = 5 ∧ smoothGenus C = 4 ∧
      outerCompCount C = 1 ∧ bubbleCompCount C = 1 ∧ nodeCount C = 1 ∧
      outerCompGenus C = 2 ∧ bubbleCompGenus C = 2 ∧
      0 < dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) ∧
      0 < dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C)) ∧
     (∃ C : CyclicCover4,
      C.N = 4 ∧ smoothGenus C = 2 ∧
      outerCompCount C = 1 ∧ bubbleCompCount C = 2 ∧ nodeCount C = 4 ∧
      outerCompGenus C = 0 ∧ bubbleCompGenus C = 0 ∧
      0 < dmEulerChar (outerCompGenus C) (outerMarkedSpecial C) ∧
      0 < dmEulerChar (bubbleCompGenus C) (bubbleMarkedSpecial C) ∧
      0 < dmEulerChar (outerCompGenus C) (outerUnmarkedSpecial C) ∧
      dmEulerChar (bubbleCompGenus C) (bubbleUnmarkedSpecial C) = 0)) := by
  sorry

end OMA.S_mo_46901
