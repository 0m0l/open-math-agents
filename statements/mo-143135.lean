import Mathlib

/-!
# Star-shaped Følner sequence

Source: https://mathoverflow.net/questions/143135
Credit: @huddster2000

Fix a finite generating set `S` of a discrete amenable group `Γ`. A Følner sequence is
a sequence of finite sets `F n` whose boundary `∂ F n` in the Cayley graph of `S`
satisfies `|∂ F n| / |F n| → 0`. The question asks whether one can always find a
Følner sequence such that each `F n` contains a point `x n` with the property that for
every `y ∈ F n` some geodesic of the Cayley graph from `y` to `x n` lies in `F n`.

Conventions. The Cayley graph joins `g` and `g * s` for `s ∈ S` (right multiplication,
the usual convention; edges are undirected, so `g * s⁻¹` is a neighbour too). The boundary of a
finite set `F` is the set of its vertices having a neighbour outside `F`; since `S` is
finite, any of the usual vertex or edge boundaries gives the same Følner condition. A
geodesic from `y` to `x` is a walk of length equal to the graph distance. A finitely
generated group is amenable if and only if it has a Følner sequence (Følner's theorem),
so amenability is expressed as the existence of a Følner sequence for `S`.
-/

namespace OMA.S_mo_143135

open Filter Topology

/-- The Cayley graph of `G` with respect to `S`: `g ~ g * s` for `s ∈ S`. -/
def cayley {G : Type} [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun g h => ∃ s ∈ S, h = g * s)

/-- Vertices of `F` having a neighbour outside `F` in the Cayley graph. -/
def boundary {G : Type} [Group G] (S : Finset G) (F : Finset G) : Set G :=
  {g | g ∈ F ∧ ∃ h, (cayley S).Adj g h ∧ h ∉ F}

/-- `F` is a Følner sequence for the Cayley graph of `S`. -/
def IsFolnerSeq {G : Type} [Group G] (S : Finset G) (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    Tendsto (fun n => ((boundary S (F n)).ncard : ℝ) / (F n).card) atTop (𝓝 0)

/-- Every `y ∈ F` is joined to `x` by a geodesic of the Cayley graph lying in `F`. -/
def IsStarCenter {G : Type} [Group G] (S : Finset G) (F : Finset G) (x : G) : Prop :=
  x ∈ F ∧ ∀ y ∈ F, ∃ w : (cayley S).Walk y x,
    w.length = (cayley S).dist y x ∧ ∀ v ∈ w.support, v ∈ F

theorem main : ∀ (G : Type) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, IsFolnerSeq S F) →
    ∃ F : ℕ → Finset G, IsFolnerSeq S F ∧ ∀ n, ∃ x, IsStarCenter S (F n) x := by
  sorry

end OMA.S_mo_143135
