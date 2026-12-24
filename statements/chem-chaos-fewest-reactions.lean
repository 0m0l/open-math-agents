import Mathlib

/-!
# Is there a chaotic mixture simpler than four reactions with three quadratic ones?

Source: T. Plesa and J. C. Sprott, https://arxiv.org/abs/2601.02787 (2026)
Problem: https://lefttosolve.com/p/chem-chaos-fewest-reactions
Credit: @nlhoahiep

Question, as the source states it: "'Chaotic' here means: there is a compact set K contained in
{x,y,z ≥ 0}, invariant under the flow (all its solutions exist for all times and stay in K), on
which the time-one map has positive topological entropy. A reaction network on three species
X,Y,Z is a finite list of reactions aX+bY+cZ → a'X+b'Y+c'Z with rate constant k>0 (nonnegative
integers); it runs at rate k·x^a·y^b·z^c and adds that rate times (a'−a, b'−b, c'−c) to
(x',y',z'). Call it quadratic if a+b+c ≤ 2 for all its reactions, and let (p,q) mean: exactly p
reactions, of which exactly q have a+b+c = 2. Question: is there a chaotic quadratic network of
three species with p ≤ 3, or with q ≤ 1, or with (p,q) = (4,2)? Conjectured answer: no."

Conventions:
* Concentrations are `v : Fin 3 → ℝ` (`x, y, z`). A reaction has reactant and product
  coefficient vectors `reac, prod : Fin 3 → ℕ` and a rate constant `k > 0`; a network is a list of
  reactions, `p` its length and `q` the number of its reactions with `∑ reac = 2`. Its vector field
  is `v' = ∑_r k_r (prod_r - reac_r) ∏_j v_j ^ (reac_r j)`.
* Chaotic: a compact `K` in the closed nonnegative orthant and a flow `Φ t v` defined for all real
  `t` and all `v ∈ K`, with `Φ 0 v = v`, `Φ t v ∈ K` and `d/dt Φ t v = V(Φ t v)`; the time-one map
  `Φ 1` has positive topological entropy on `K` (Mathlib's `coverEntropy`, for the product uniform
  structure on `Fin 3 → ℝ`, which on the compact `K` is the topological entropy). The vector field
  is polynomial, hence locally Lipschitz, so the solutions through points of `K` are unique and
  `Φ` is the flow of the source.

`main` states the conjectured answer: no quadratic network with `p ≤ 3`, `q ≤ 1` or
`(p, q) = (4, 2)` is chaotic. Its negation (one chaotic network in any of the three cases)
disproves it.
-/

namespace OMA.S_chem_chaos_fewest_reactions

open BigOperators

/-- A reaction on three species with its rate constant. -/
structure Reaction where
  reac : Fin 3 → ℕ
  prod : Fin 3 → ℕ
  k : ℝ

/-- The mass-action vector field of a network. -/
noncomputable def field (N : List Reaction) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (N.map fun r => r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, v j ^ r.reac j).sum

/-- The system `v' = V v` is chaotic in the sense of the source. -/
def Chaotic (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (K : Set (Fin 3 → ℝ)) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
    IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 ≤ v i) ∧
    (∀ v ∈ K, Φ 0 v = v ∧ ∀ t, Φ t v ∈ K ∧ HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t) ∧
    0 < Dynamics.coverEntropy (Φ 1) K

/-- No quadratic network of three species with `p ≤ 3`, `q ≤ 1` or `(p, q) = (4, 2)` is
chaotic. -/
theorem main :
    ∀ N : List Reaction, (∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2) →
      (N.length ≤ 3 ∨ (N.filter fun r => ∑ j, r.reac j = 2).length ≤ 1 ∨
        (N.length = 4 ∧ (N.filter fun r => ∑ j, r.reac j = 2).length = 2)) →
      ¬ Chaotic (field N) := by
  sorry

end OMA.S_chem_chaos_fewest_reactions
