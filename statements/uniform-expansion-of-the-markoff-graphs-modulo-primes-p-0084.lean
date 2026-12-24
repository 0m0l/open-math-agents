import Mathlib

/-!
# Uniform expansion of the Markoff graphs modulo primes

Source: https://arxiv.org/abs/1505.06411
Credit: @SkylerIreland

For each prime `p ≥ 5`, let `V_p` consist of all triples `(x, y, z) ∈ 𝔽_p³` other than
`(0, 0, 0)` satisfying `x² + y² + z² = x y z`. Join each triple to the triples obtained by
replacing one coordinate by the product of the other two minus that coordinate: the moves are
`(y z - x, y, z)`, `(x, x z - y, z)` and `(x, y, x y - z)`. Ignore loops and repeated edges.

Is there a real `h > 0` such that for every prime `p ≥ 5` and every subset `S ⊆ V_p` with
`1 ≤ |S| ≤ |V_p| / 2`, at least `h |S|` vertices outside `S` have a neighbor in `S`?
(Bourgain, Gamburd and Sarnak; stated for these three Vieta involutions by Ma, Yang and Yang.)

Each move is an involution, so `u` is a neighbor of `s` exactly when `u` is obtained from `s` by
one move; a vertex outside `S` is never a loop at a vertex of `S`.
-/

namespace OMA.S_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084

/-- The nonzero Markoff triples modulo `p`. -/
def V (p : ℕ) : Set (ZMod p × ZMod p × ZMod p) :=
  {t | t ≠ 0 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = t.1 * t.2.1 * t.2.2}

/-- `u` is obtained from `t` by one of the three Vieta moves. -/
def IsMove {p : ℕ} (t u : ZMod p × ZMod p × ZMod p) : Prop :=
  u = (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2) ∨ u = (t.1, t.1 * t.2.2 - t.2.1, t.2.2) ∨
    u = (t.1, t.2.1, t.1 * t.2.1 - t.2.2)

/-- The vertices of `V p` outside `S` that have a neighbor in `S`. -/
def boundary (p : ℕ) (S : Set (ZMod p × ZMod p × ZMod p)) : Set (ZMod p × ZMod p × ZMod p) :=
  {u | u ∈ V p ∧ u ∉ S ∧ ∃ s ∈ S, IsMove s u}

theorem main : ∃ h : ℝ, 0 < h ∧ ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ S : Set (ZMod p × ZMod p × ZMod p), S ⊆ V p → 1 ≤ S.ncard → 2 * S.ncard ≤ (V p).ncard →
      h * S.ncard ≤ (boundary p S).ncard := by
  sorry

end OMA.S_uniform_expansion_of_the_markoff_graphs_modulo_primes_p_0084
