import Mathlib

/-!
# Chemical graphs of minimum Wiener index are 4-regular

Source: Knor, Škrekovski and Tepeh (conjecture); Prizmic, via https://lefttosolve.com/chem/p/chemical-graph-minimum-wiener-index-four-regular
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_chemical_graph_minimum_wiener_index_four_regular

/-- The Wiener index: the sum of the distances over all unordered pairs of vertices (half the sum over
ordered pairs). -/
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A chemical graph: finite, connected, simple, with maximum degree at most 4. -/
def Chemical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v ≤ 4

/-- For every `n ≥ 5`, every chemical graph on `n` vertices with the smallest Wiener index among chemical
graphs on `n` vertices has all degrees equal to 4. -/
theorem main : ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) →
    ∀ v, (by classical exact G.degree v) = 4 := by
  sorry

end OMA.S_chemical_graph_minimum_wiener_index_four_regular
