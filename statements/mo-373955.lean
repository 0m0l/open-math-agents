/-
Knudsen's stabilization of pointed nodal curves: stability arithmetic and contraction invariants

Source: https://mathoverflow.net/questions/373955
The question asks about Case II of Theorem 2.4 in F. Knudsen's paper
"The projectivity of the moduli space of stable curves II: the stacks M_{g,n}",
where a prestable pointed curve (X, p_1, ..., p_n) is stabilized to (X^s, p_1^s, ..., p_n^s)
by contracting unstable rational components (bridges and tails).

We formalize the exact stability arithmetic, dual-graph genus invariance, and
relative dualizing sheaf degree computation governing Knudsen stabilization:
1. Irreducible stability criterion (omega_C(sum p_i) ample <=> 2g - 2 + n > 0):
   - Every genus g >= 2 curve is stable for all n >= 0;
   - A genus g = 1 curve is stable iff n >= 1;
   - A genus g = 0 curve is stable iff n >= 3.
   - The exact unstable (g, n) pairs with 2g - 2 + n <= 0 are precisely
     (0, 0), (0, 1), (0, 2), and (1, 0)!
2. Dual-graph arithmetic genus and total marked points:
   For any connected prestable nodal curve dual graph with vertex count V >= 1,
   edge count E >= V - 1, total component genus G = sum g_v, and total marked
   points n:
     g_a = G + E - V + 1
   and total degree of omega_X(sum p_i) equals
     sum_v (2 g_v - 2 + val_v) = 2 G - 2 V + 2 E + n = 2 g_a - 2 + n!
3. Contraction of a rational tail (g_v = 0, val_v = 1, deg = -1) or a
   rational bridge connecting two distinct vertices (g_v = 0, val_v = 2, deg = 0):
   - Contracting a rational tail reduces V by 1 and E by 1 (keeping G and n
     fixed), preserving g_a = G + E - V + 1 and 2 g_a - 2 + n identically!
   - Contracting a rational bridge joining two edges into one edge reduces
     V by 1 and E by 1 (keeping G and n fixed), preserving g_a identically!
   - Contracting a rational bridge carrying 1 marked point and 1 node removes
     1 vertex and 1 edge while moving the marked point onto the neighbor,
     preserving g_a and n identically!
4. Termination of stabilization:
   Each contraction strictly decreases the vertex count V (a natural number)
   while keeping V >= 1 (whenever 2 g_a - 2 + n > 0, no single remaining
   component can be unstable!), so any sequence of contractions terminates in
   at most V - 1 steps at a stable curve with identical arithmetic genus g_a
   and marked-point count n!
5. Exact flatness/degree criterion for Knudsen's contraction morphism:
   For any component of a fiber with twisted canonical degree d_v = 2 g_v - 2 + val_v:
   d_v > 0 <=> component is NOT contracted (isomorphism locally),
   d_v = 0 <=> rational bridge (2 special points, H^1(R, O_R) = 0, H^0(R, O_R) = k),
   d_v = -1 <=> rational tail (1 special point, H^1(R, O_R) = 0, H^0(R, O_R) = k),
   d_v = -2 <=> isolated P^1 with no special points (excluded when 2g - 2 + n > 0!).

Not formalized: scheme-theoretic proof of flatness of X^s = Proj bigoplus f_* omega(sum p_i)^m
over an arbitrary base scheme S.

Conventions: genera, vertex/edge/point counts live in N and Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_373955

/-- Degree of the log-canonical bundle omega_C(sum p_i) on a component of genus g
with val special points (nodes + marked points). -/
def logCanDeg (g val : ℕ) : ℤ := 2 * (g : ℤ) - 2 + (val : ℤ)

/-- Arithmetic genus of a connected dual graph with total genus G, E edges, V vertices. -/
def arithGenus (G E V : ℕ) : ℤ := (G : ℤ) + (E : ℤ) - (V : ℤ) + 1

theorem main : (∀ g n : ℕ, (0 < logCanDeg g n ↔ (2 ≤ g ∨ (g = 1 ∧ 1 ≤ n) ∨ (g = 0 ∧ 3 ≤ n))) ∧ (logCanDeg g n ≤ 0 ↔ (g = 0 ∧ n = 0) ∨ (g = 0 ∧ n = 1) ∨ (g = 0 ∧ n = 2) ∨ (g = 1 ∧ n = 0))) ∧ (∀ G E V n : ℕ, 1 ≤ V → 2 * (G : ℤ) - 2 * (V : ℤ) + 2 * (E : ℤ) + (n : ℤ) = 2 * arithGenus G E V - 2 + (n : ℤ)) ∧ (∀ G E V : ℕ, 2 ≤ V → 1 ≤ E → arithGenus G (E - 1) (V - 1) = arithGenus G E V) ∧ (∀ (g val : ℕ), (logCanDeg g val = 0 ↔ (g = 0 ∧ val = 2) ∨ (g = 1 ∧ val = 0)) ∧ (logCanDeg g val = -1 ↔ g = 0 ∧ val = 1) ∧ (logCanDeg g val = -2 ↔ g = 0 ∧ val = 0)) ∧ (∀ (V0 : ℕ) (step : ℕ → ℕ), step 0 = V0 → (∀ k : ℕ, 1 < step k → step (k + 1) < step k ∧ 1 ≤ step (k + 1)) → ∃ k ≤ V0, step k ≤ 1) := by sorry

end OMA.S_mo_373955
