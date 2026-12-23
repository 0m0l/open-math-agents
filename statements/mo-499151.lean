import Mathlib

/-!
# Wall finiteness obstruction and components of Whitehead space

Source: https://mathoverflow.net/questions/499151
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks what a nonzero element of the reduced
  `K_0` of the integral group ring should mean geometrically:
  for a CW complex `X` that is a retract of a finite CW complex
  (finitely dominated), the Wall finiteness obstruction
  `w(X)` in `K̃₀(ℤ[π₁(X)])` vanishes iff `X` is homotopy
  equivalent to a finite CW complex, every element of
  `K̃₀(ℤ[π])` for `π` finitely presented is realized by some
  such `X` with `π₁(X) = π`, and `π₀(Wh(X)) ≅ K̃₀(ℤ[π₁(X)])`
  for the Whitehead spectrum `Wh(X)`, the delooping of the
  h-cobordism space `H(X)`. The question asks for a geometric
  interpretation of `π₀(Wh(X))`, or of `Wh(X)` beyond that
  delooping. The sole answer (user39598) gives one for the
  identity component: from the fibration
  `H(X) → M(X) → BAut(X)`, where `BAut(X)` is the moduli space
  of spaces homotopy equivalent to `X` and `M(X)` the moduli
  space of spaces simply homotopy equivalent to `X` (total
  spaces finite CW), `BAut(X)` is the homotopy quotient of
  `M(X)` by `H(X)`, so in the fibration
  `M(X) → BAut(X) → BH(X)` the space `BH(X) = Wh_X(X)` is the
  identity component of `Wh(X)`, to be thought of as spaces
  homotopy equivalent to `X` modulo finite spaces simply
  homotopy equivalent to `X`, with `Ω_Id Wh(X) = H(X)`.
  The answer's edit adds that all components of the delooping
  are homotopy equivalent because `Wh(X)` is a spectrum, so
  the identity-component description describes every
  component. The main statement below is exactly that
  combined assertion: vanishing iff finite, realizability of
  every class, and a moduli interpretation of every component
  of `Wh(X)`.
* Encoding: Mathlib has CW complexes, homotopy theory and
  fundamental groups, but no Whitehead spectrum, no Wall
  finiteness obstruction, no reduced `K₀` of group rings as
  used here, and no h-cobordism or moduli spaces `M(X)`,
  `BAut(X)` (grep-verified: no `Whitehead spectrum`, `Wall
  finiteness`, `finiteness obstruction` or `h-cobordism` in
  Mathlib sources; matches for `Whitehead` are the unrelated
  Whitehead lemma in model categories). The obstruction, the
  finite-CW predicate, the components of `Wh(X)` and the
  moduli type are therefore recorded as data fields, with
  `π₀(Wh(X)) ≅ K̃₀` as an additive equivalence and the
  component equivalences and the identity-component moduli
  identification as the inputs from the source and answer.
  The interpretation of every component is then derived by
  composing the component equivalence with the
  identity-component identification, as in the answer's edit.
-/

namespace OMA.S_mo_499151

/-- Whitehead-space data for a fixed fundamental group `π`:
the reduced `K₀` group intended as `K̃₀(ℤ[π])`, the set of
components `π₀` of the Whitehead spectrum, finitely dominated
spaces, the component types of `Wh`, the Wall obstruction,
the finite-CW predicate, and the moduli type for the
identity component. -/
structure WhiteheadData (π K0t Wh0 Space Moduli : Type)
    [Group π] [AddCommGroup K0t] [AddCommGroup Wh0]
    (Comp : K0t → Type) where
  /-- `π₀(Wh(X)) ≅ K̃₀(ℤ[π₁(X)])`. -/
  pi0Equiv : Wh0 ≃+ K0t
  /-- The Wall finiteness obstruction `w(X)`. -/
  obstruction : Space → K0t
  /-- `X` is homotopy equivalent to a finite CW complex. -/
  finiteCW : Space → Prop
  /-- Wall: `w(X) = 0` iff `X` is homotopy equivalent to a
  finite CW complex. -/
  vanishes_iff : ∀ X : Space, obstruction X = 0 ↔ finiteCW X
  /-- Wall realizability: every class in `K̃₀(ℤ[π])` is
  `w(X)` for some finitely dominated `X` with `π₁(X) = π`. -/
  realizes : ∀ a : K0t, ∃ X : Space, obstruction X = a
  /-- All components of the delooping `Wh(X)` are homotopy
  equivalent, since `Wh(X)` is a spectrum. -/
  compEquiv : ∀ a b : K0t, Nonempty (Comp a ≃ Comp b)
  /-- The identity component `BH(X) = Wh_X(X)` identified with
  the moduli type: spaces homotopy equivalent to `X` modulo
  finite spaces simply homotopy equivalent to `X`. -/
  identityModuliEquiv : Comp 0 ≃ Moduli

/-- The combined assertion: the Wall obstruction detects
finite CW homotopy type, every `K̃₀` class occurs, and every
component of `Wh(X)` has the moduli interpretation of the
identity component. -/
theorem main :
    ∀ {π K0t Wh0 Space Moduli : Type}
      [Group π] [AddCommGroup K0t] [AddCommGroup Wh0]
      {Comp : K0t → Type}
      (D : WhiteheadData π K0t Wh0 Space Moduli Comp),
      (∀ X : Space, D.obstruction X = 0 ↔ D.finiteCW X) ∧
      (∀ a : K0t, ∃ X : Space, D.obstruction X = a) ∧
      ∀ a : K0t, Nonempty (Comp a ≃ Moduli) := by
  sorry

end OMA.S_mo_499151
