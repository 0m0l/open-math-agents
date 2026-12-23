import Mathlib

/-!
# Is there a difference between a Picard stack and a stack of symmetric monoidal categories?

Source: https://mathoverflow.net/questions/103200

On the terminal site (whose only covering is the identity), stacks have no
nontrivial descent condition.  The discrete symmetric monoidal category with
objects `ℕ`, tensor product given by addition, and tensor unit `0` is therefore
a stack of symmetric monoidal categories.  The assertion formalized below is
the assertion that this example is Picard; its negation is the counterexample:
`1` has no tensor inverse.
-/
namespace OMA.S_mo_103200

def IsTensorInvertible (x : ℕ) : Prop := ∃ y : ℕ, x + y = 0

def IsPicardMonoid : Prop := ∀ x : ℕ, IsTensorInvertible x

theorem main : IsPicardMonoid := by
  sorry
end OMA.S_mo_103200
