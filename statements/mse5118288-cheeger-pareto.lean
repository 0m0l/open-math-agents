import Mathlib

/-!
# A Cheeger lower bound on the mass of Pareto-efficient graph weights

Source: https://math.stackexchange.com/questions/5118288 (the question, its boxed Conjecture)

For a simple graph `G = (V, E)` the source defines the convex polytope
`P_G := {x ∈ ℝ_{≥0}^V : x_S ≤ |∂_G S| for all S ⊂ V such that |S| ≤ |V|/2}`,
where `x_S := ∑_{v ∈ S} x_v` and `|∂_G S| := |{e ∈ E : e has exactly one endpoint in S}|`.
The set of Pareto-efficient points is
`Eff(P_G) := {x ∈ P_G : there is no y ∈ P_G such that y ⪰ x and y ≠ x}`,
where `y ⪰ x` means `y_v ≥ x_v` for all `v ∈ V`. The Cheeger constant of `G` is
`h(G) := min_{S : |S| ≤ |V|/2} |∂_G S| / |S|`, and `ρ(G) := min_{x ∈ Eff(P_G)} x_V`.
Conjecture: `ρ(G) ≥ ⌊|V|/2⌋ h(G)`.
The source adds that the variant with `|V|/2` in place of `⌊|V|/2⌋` (asked at
https://mathoverflow.net/q/506070) has a counterexample, and that for the floor version it has
neither a counterexample nor a proof.

Conventions:
- `main` states the conjecture itself (a positive answer), for every finite simple graph.
- `G` is a `SimpleGraph` on an arbitrary finite vertex type `V` (`Fintype V`; finiteness is
  implicit in the source, which uses `|V|` and minima over subsets of `V`); as in the source, no
  connectivity or other hypothesis. A point of `ℝ^V` is a function `x : V → ℝ`.
- A subset `S ⊂ V` is a `Finset V`; `|S| ≤ |V|/2` is `(S.card : ℝ) ≤ |V| / 2` in `ℝ` (that is,
  `|S| ≤ ⌊|V|/2⌋`). The constraint for `S = ∅` (`0 ≤ 0`) is included; it is vacuous.
- `|∂_G S|` is the number (`Set.ncard` of a finite set) of edges `e ∈ G.edgeSet` with exactly
  one endpoint in `S`, that is `∃! v, v ∈ e ∧ v ∈ S`.
- In `h(G)` the minimum runs over the nonempty `S` with `|S| ≤ |V|/2` (the ratio is undefined
  for `S = ∅`); it is written as an infimum (`⨅`) over this finite family, which is its minimum
  when the family is nonempty, i.e. when `|V| ≥ 2`. For `|V| ≤ 1` there is no such `S`, the
  infimum is the junk value `0` and `⌊|V|/2⌋ = 0`, so the bound reads `0 ≤ x_V`.
- `ρ(G) ≥ c` is stated as: every Pareto-efficient `x` has `x_V = ∑_v x_v ≥ c` (`ρ(G)` is the
  minimum of `x_V` over `Eff(P_G)`). For `|V| = 1`, `P_G = ℝ_{≥0}` has no Pareto-efficient point
  and the statement is vacuous; for `|V| = 0` it reads `0 ≤ 0`.
- `⌊|V|/2⌋` is `Int.floor` of the real number `|V| / 2`, cast to `ℝ`.

Credit: @cenyejinxi
-/

namespace OMA.S_mse5118288_cheeger_pareto

/-- The edge boundary `∂_G S`: the edges of `G` with exactly one endpoint in `S`. -/
def edgeBoundary {V : Type} (G : SimpleGraph V) (S : Finset V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃! v, v ∈ e ∧ v ∈ S}

/-- The polytope `P_G`: the `x ∈ ℝ_{≥0}^V` with `x_S ≤ |∂_G S|` for every `S ⊂ V` with
`|S| ≤ |V|/2`. -/
def polytope {V : Type} [Fintype V] (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧
    ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
      ∑ v ∈ S, x v ≤ ((edgeBoundary G S).ncard : ℝ)}

/-- `x ∈ Eff(P_G)`: `x ∈ P_G` and there is no `y ∈ P_G` with `y_v ≥ x_v` for all `v` and
`y ≠ x`. -/
def IsParetoEfficient {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  x ∈ polytope G ∧ ¬ ∃ y ∈ polytope G, (∀ v, y v ≥ x v) ∧ y ≠ x

/-- The Cheeger constant `h(G)`: the minimum of `|∂_G S| / |S|` over the nonempty `S ⊂ V` with
`|S| ≤ |V|/2`, as an infimum over this finite family (`0` when the family is empty). -/
noncomputable def cheegerConstant {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2},
    ((edgeBoundary G S.1).ncard : ℝ) / (S.1.card : ℝ)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x : V → ℝ),
    IsParetoEfficient G x →
      (⌊(Fintype.card V : ℝ) / 2⌋ : ℝ) * cheegerConstant G ≤ ∑ v, x v := by
  sorry

end OMA.S_mse5118288_cheeger_pareto
