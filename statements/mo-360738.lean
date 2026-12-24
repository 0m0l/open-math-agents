import Mathlib.Data.Finset.Max
import Mathlib.Topology.Constructions
import Mathlib.Data.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/360738
Credit: @Kay0k1

A concrete topological Vaught instance for the theory of independent
unary predicates (the standard rank one superstable example). A model
has infinitely many realizations of every consistent finite pattern.
Use countably many predicates indexed by pairs of a natural and a bit,
on a fixed countable domain. Isomorphism is the orbit relation for
permutations of that domain, with the product topology on structures.

The perfect alternative holds: there is a continuous Cantor family of
models no two in one orbit. The common background realizes every
finite pattern infinitely often. A single additional element has
infinite positive support and recovers the Cantor parameter. The
classification of the theory by stability rank is context, not part
of the assertion. This treats one theory, not all finite-rank theories.
-/

namespace OMA.S_mo_360738
abbrev PredIdx := ℕ × Bool
abbrev Dom := Option (Finset PredIdx × ℕ)
abbrev Str := Dom → PredIdx → Bool

def Model (M : Str) : Prop :=
  ∀ (pos neg : Finset PredIdx), Disjoint pos neg →
  ∃ f : ℕ → Dom, Function.Injective f ∧
    ∀ n, (∀ i ∈ pos, M (f n) i = true) ∧ (∀ i ∈ neg, M (f n) i = false)

def SameOrbit (M N : Str) : Prop :=
  ∃ e : Equiv.Perm Dom, ∀ a i, M a i = N (e a) i

theorem main :
    ∃ F : (ℕ → Bool) → Str, Continuous F ∧ (∀ x, Model (F x)) ∧
      ∀ x y, SameOrbit (F x) (F y) ↔ x = y := by
  sorry

end OMA.S_mo_360738
