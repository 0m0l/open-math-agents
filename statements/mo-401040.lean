import Mathlib

/-!
# Is ℤ a subgroup of a nontopologizable polybounded countable group?

Source: https://mathoverflow.net/questions/401040
Credit: @petepp2

A group `G` is topologizable if it admits a non-discrete Hausdorff group topology. A semigroup
polynomial on `G` is a map `x ↦ a₀ x a₁ x ⋯ x a_n` with `n > 0`. `G` is polybounded if it is the
union of finitely many zero sets `{x | f_i(x) = 1}` of semigroup polynomials. Is `ℤ` a subgroup
of a countable polybounded group which is not topologizable?

A semigroup polynomial is encoded by the list `[a₀, a₁, …, a_n]` of its constants (length at
least `2`). We state the positive answer.
-/

namespace OMA.S_mo_401040

/-- The semigroup polynomial `x ↦ a₀ x a₁ x ⋯ x a_n` for the list `[a₀, …, a_n]`. -/
def semiPoly {G : Type} [Group G] : List G → G → G
  | [], _ => 1
  | a₀ :: rest, x => a₀ * (rest.map fun ai => x * ai).prod

/-- `G` is covered by finitely many zero sets of semigroup polynomials. -/
def Polybounded (G : Type) [Group G] : Prop :=
  ∃ L : List (List G), (∀ l ∈ L, 2 ≤ l.length) ∧ ∀ x : G, ∃ l ∈ L, semiPoly l x = 1

/-- `G` admits a non-discrete Hausdorff group topology. -/
def Topologizable (G : Type) [Group G] : Prop :=
  ∃ t : TopologicalSpace G, @T2Space G t ∧ @IsTopologicalGroup G t _ ∧ ¬ @DiscreteTopology G t

/-- MathOverflow 401040: some countable polybounded nontopologizable group contains `ℤ`. -/
theorem main : ∃ (G : Type) (_ : Group G), Countable G ∧ Polybounded G ∧ ¬ Topologizable G ∧
    ∃ f : Multiplicative ℤ →* G, Function.Injective f := by
  sorry

end OMA.S_mo_401040
