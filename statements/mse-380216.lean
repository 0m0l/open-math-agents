import Mathlib

/-!
# Equivariant maps from a principal bundle into EG form a contractible space

Source: https://math.stackexchange.com/questions/380216
Credit: @pankajarm

What is asked: for a Lie group G and a principal G-bundle P over a closed Riemann surface M, the
asker (reading Atiyah and Bott, Proposition 2.4) asks first why the space Map_G(P, EG) of
G-equivariant maps from P to the total space EG of a universal G-bundle is contractible, and
second how one sees that the induced map Map_G(P, EG) to Map_P(M, BG) is locally trivial.

What is stated: the first question, in more generality. For every topological group G, every
principal G-bundle P over a compact Hausdorff base B, and every contractible space E with a
continuous G-action, the space of continuous G-equivariant maps P to E, with the subspace
topology of the compact-open topology on C(P, E), is contractible. Taking E = EG answers the
first question.

Reading choices:
* Actions are written on the left. A right principal action p.g is turned into a left one by
  g acting as p.g^(-1); after composing the fibre coordinate with inversion of G, a local chart
  then carries the action to left translation on the fibre G, which is the chart condition used
  here (`fibreCoord_smul`).
* A principal G-bundle is a continuous G-invariant projection with, around every base point, a
  local trivialization with fibre G (`Bundle.Trivialization`) that is G-equivariant in the above
  sense. A closed Riemann surface is in particular compact Hausdorff, and a Lie group is in
  particular a topological group, so the hypotheses on B and G are weaker than in the question.
* P is assumed locally compact (true in the question: it is locally a product of an open subset
  of a compact surface and a Lie group); this makes the compact-open topology well behaved.
* EG enters only through being contractible with a continuous G-action, so no freeness or
  universality of E is assumed: the statement covers EG and more.
Asks left out: the second question (local triviality of Map_G(P, EG) over Map_P(M, BG)).
-/

namespace OMA.S_mse_380216

/-- `q : P → B` is a principal bundle for the left action of `G` on `P`: `q` is continuous and
constant on orbits, and every point of `B` lies in the base of a local trivialization with fibre
`G` whose fibre coordinate turns the action into left translation. -/
structure IsPrincipalBundle (G : Type) {B P : Type} [Group G] [MulAction G P]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace P] (q : P → B) : Prop where
  continuous_q : Continuous q
  q_smul : ∀ (g : G) (x : P), q (g • x) = q x
  local_chart : ∀ b : B, ∃ φ : Bundle.Trivialization G q, b ∈ φ.baseSet ∧
    ∀ (g : G) (x : P), x ∈ φ.source → (φ (g • x)).2 = g * (φ x).2

/-- A continuous map `P → E` commuting with the two `G`-actions. -/
def IsEquivariantMap (G : Type) {P E : Type} [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] (f : C(P, E)) : Prop :=
  ∀ (g : G) (x : P), f (g • x) = g • f x

/-- The space `Map_G(P, E)`: continuous equivariant maps, topologized as a subspace of `C(P, E)`
with its compact-open topology. -/
abbrev MapG (G P E : Type) [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] :=
  {f : C(P, E) // IsEquivariantMap G f}

theorem main : ∀ (G B P E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace P] [LocallyCompactSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (q : P → B), IsPrincipalBundle G q → ContractibleSpace (MapG G P E) := by sorry

end OMA.S_mse_380216
