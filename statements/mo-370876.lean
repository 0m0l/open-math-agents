import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/370876
Credit: @Kay0k1

Positive characteristic obstruction inside the translation plane of
Aut(A²). For each c take the closed graph y = c x^p. We verify the
additive subgroup law, a bijective parametrization by the first coordinate
with polynomial inverse, and pairwise distinct images as transformations.
These graph equations exhibit affine lines, hence geometrically connected
closed subgroups in the translation plane.

On every square-zero infinitesimal displacement t the graph equation
linearizes to y = 0 in tangent coordinates, provided multiplication by t
detects constant vectors. This includes dual numbers with t = epsilon.
We work with polynomial point formulas, not an ind-scheme construction.
No conclusion for characteristic zero is intended.
-/

namespace OMA.S_mo_370876

def graph {k : Type} [Field k] (p : ℕ) (c : k) : Set (k × k) :=
  {v | v.2 = c * v.1 ^ p}

def translations {k : Type} [Field k] (p : ℕ) (c : k) : Set (k × k → k × k) :=
  {f | ∃ v ∈ graph p c, ∀ x, f x = x + v}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      Function.Injective (translations (k := k) p) ∧
      ∀ c : k,
        (∃ H : AddSubgroup (k × k), (H : Set (k × k)) = graph p c) ∧
        Function.Bijective (fun v : graph p c => v.val.1) ∧
        ∀ (R : Type) [CommRing R] (ι : k →+* R) (t : R),
          t ^ 2 = 0 → Function.Injective (fun a => t * ι a) →
          ∀ a b : k, (t * ι b = ι c * (t * ι a) ^ p ↔ b = 0) := by
  sorry

end OMA.S_mo_370876
