import Mathlib

/-!
# Does a contractible locally connected continuum have a fixed point property?

Source: https://mathoverflow.net/questions/448657 (LoliDeveloper, CC BY-SA 4.0).
Credit: @jeremyfo

The source: Kinoshita proved that contractible continua need not have the fixed point
property, but his example is not locally connected. Does a contractible locally connected
continuum have the fixed point property? The source fixes the meaning of continuum: a
nonempty compact connected metric space.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The fixed point property has its usual meaning: every continuous map from the space to
  itself has a fixed point.
* Nonempty is part of Mathlib's `ConnectedSpace`.
-/

namespace OMA.S_mo_448657

universe u

theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
      [LocallyConnectedSpace X] [ContractibleSpace X] (f : X → X),
      Continuous f → ∃ x : X, f x = x := by
  sorry

end OMA.S_mo_448657
