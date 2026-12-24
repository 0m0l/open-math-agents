import Mathlib

/-!
# Constant price of stability for undirected network design

Source: https://lefttosolve.com/cs/p/g-price-of-stability-undirected-constant (TCS-7508 of TCS500)
Reference: https://doi.org/10.1137/070680096

An undirected graph has a nonnegative cost on every edge.  Each of `k` players has two terminals and
chooses a path between them.  The cost of an edge is shared equally by the players whose paths use
it (Shapley cost sharing), and a player pays the sum of her shares.  A profile of paths is a (pure)
Nash equilibrium if no player can pay less by changing only her own path.  The social cost of a
profile is the total cost of the edges that are used.  The price of stability of a game is the
smallest social cost of a Nash equilibrium divided by the smallest social cost of a profile.

`main` says that the price of stability is bounded by an absolute constant `C`: every game has a Nash
equilibrium whose social cost is at most `C` times the social cost of every profile.  This form
avoids a division by zero when the optimal cost is 0.  Graphs are simple; parallel edges can be
modelled by subdividing them and dividing their cost.  Every player may have her own pair of
terminals, which must be connected in the graph.
-/

namespace OMA.S_g_price_of_stability_undirected_constant

/-- A network design game with `k` players on an undirected graph with `n` vertices. -/
structure Game (n k : ℕ) where
  graph : SimpleGraph (Fin n)
  cost : Sym2 (Fin n) → ℝ
  cost_nonneg : ∀ e, 0 ≤ cost e
  source : Fin k → Fin n
  target : Fin k → Fin n
  connected : ∀ i, graph.Reachable (source i) (target i)

/-- A profile: every player chooses a path between her two terminals. -/
abbrev Profile {n k : ℕ} (G : Game n k) : Type :=
  ∀ i : Fin k, G.graph.Path (G.source i) (G.target i)

/-- The edges on the path of player `i`. -/
def usedBy {n k : ℕ} (G : Game n k) (P : Profile G) (i : Fin k) : Finset (Sym2 (Fin n)) :=
  (P i).1.edges.toFinset

/-- The number of players whose paths use the edge `e`. -/
def users {n k : ℕ} (G : Game n k) (P : Profile G) (e : Sym2 (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin k => e ∈ usedBy G P i).card

/-- What player `i` pays: an equal share of the cost of every edge on her path. -/
noncomputable def payment {n k : ℕ} (G : Game n k) (P : Profile G) (i : Fin k) : ℝ :=
  ∑ e ∈ usedBy G P i, G.cost e / (users G P e : ℝ)

/-- The social cost: the total cost of the edges used by at least one player. -/
noncomputable def socialCost {n k : ℕ} (G : Game n k) (P : Profile G) : ℝ :=
  ∑ e ∈ Finset.univ.biUnion (usedBy G P), G.cost e

/-- No player can pay less by changing only her own path. -/
def IsNash {n k : ℕ} (G : Game n k) (P : Profile G) : Prop :=
  ∀ (i : Fin k) (q : G.graph.Path (G.source i) (G.target i)),
    payment G P i ≤ payment G (Function.update P i q) i

/-- The price of stability of undirected network design games is bounded by an absolute constant. -/
theorem main : ∃ C : ℝ, ∀ (n k : ℕ) (G : Game n k),
    ∃ P : Profile G, IsNash G P ∧ ∀ Q : Profile G, socialCost G P ≤ C * socialCost G Q := by
  sorry

end OMA.S_g_price_of_stability_undirected_constant
