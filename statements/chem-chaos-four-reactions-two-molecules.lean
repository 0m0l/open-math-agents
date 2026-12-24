import Mathlib

/-!
# Can four reactions with at most two molecules on each side be chaotic?

Source: T. Plesa and J. C. Sprott, https://arxiv.org/abs/2601.02787 (2026)
Problem: https://lefttosolve.com/p/chem-chaos-four-reactions-two-molecules
Credit: @nlhoahiep

Question, as the source states it: "'Chaotic' here means: there is a compact set K contained in
{x,y,z ≥ 0}, invariant under the flow (all its solutions exist for all times and stay in K), on
which the time-one map has positive topological entropy. A reaction network on three species
X,Y,Z is a finite list of reactions aX+bY+cZ → a'X+b'Y+c'Z with rate constant k>0 (nonnegative
integers); it runs at rate k·x^a·y^b·z^c and adds that rate times (a'−a, b'−b, c'−c) to
(x',y',z'). Question: is there a chaotic network with at most 4 reactions in which every
reaction has at most two molecules on the left (a+b+c ≤ 2) and at most two on the right
(a'+b'+c' ≤ 2)? Conjectured answer: no."

Conventions:
* Concentrations are `v : Fin 3 → ℝ` (`x, y, z`). A reaction has reactant and product
  coefficient vectors `reac, prod : Fin 3 → ℕ` and a rate constant `k > 0`; a network is a list of
  reactions. Its vector field
  is `v' = ∑_r k_r (prod_r - reac_r) ∏_j v_j ^ (reac_r j)`.
* Chaotic: a compact `K` in the closed nonnegative orthant and a flow `Φ t v` defined for all real
  `t` and all `v ∈ K`, with `Φ 0 v = v`, `Φ t v ∈ K` and `d/dt Φ t v = V(Φ t v)`; the time-one map
  `Φ 1` has positive topological entropy on `K` (Mathlib's `coverEntropy`, for the product uniform
  structure on `Fin 3 → ℝ`, which on the compact `K` is the topological entropy). The vector field
  is polynomial, hence locally Lipschitz, so the solutions through points of `K` are unique and
  `Φ` is the flow of the source.

`main` states the conjectured answer: no network with at most `4` reactions, each with at most two
molecules on each side, is chaotic. Its negation (one chaotic such network) disproves it.
-/

namespace OMA.S_chem_chaos_four_reactions_two_molecules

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

/-- No network of at most `4` reactions with at most two molecules on each side is chaotic. -/
theorem main :
    ∀ N : List Reaction, N.length ≤ 4 →
      (∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2) →
      ¬ Chaotic (field N) := by
  sorry

end OMA.S_chem_chaos_four_reactions_two_molecules
