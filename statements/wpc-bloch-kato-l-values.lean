import Mathlib

universe uK

/-!
# Bloch-Kato conjecture on special values of L-functions

Source: https://en.wikipedia.org/wiki/Special_values_of_L-functions (section
Conjectures, entry Bloch-Kato conjecture (L-functions)); the desk summary
of that conjecture: for a motive M over a number field, the order of
vanishing of its L-function at an integer point equals the rank of the
corresponding Bloch-Kato Selmer group (minus the rank of the global
invariants), and the leading coefficient is given by periods, regulators
and Tamagawa numbers; it generalizes the Birch and Swinnerton-Dyer
conjecture.
Credit: @geoffreybyers

## The source

The source page (Special values of L-functions) describes two families of
conjectures, formulated in the very general setting of L-functions
associated to Chow motives over number fields: (a) Beilinson's conjectures,
replacing the transcendental factor (pi, in the Leibniz formula) by a
higher regulator constructed from algebraic K-theory; (b) the Bloch-Kato
conjectures for special values, i.e. the Tamagawa number conjecture,
generalizing the rational (algebraic) factor by an algebraic construction
of the ratio of the L-function value to the transcendental factor, and
named via the Birch-Swinnerton-Dyer conjecture and the Tamagawa number
problem. The source records that all of these conjectures are known to be
true only in special cases.

## Formalization

main quantifies, as the source does, over a number field K (a field, a
Q-algebra, finite dimensional over Q) and a BlochKatoSetup carrying, for
the motive under consideration: the completed L-function L (a function of
the complex variable), the set of critical integers, the rank of the
Bloch-Kato Selmer group minus the rank of the global invariants
(selmerRank), the transcendental factor (periods times regulators), the
Tamagawa number (the algebraic factor), and the order of vanishing (ord)
and the leading coefficient (lead) of L at each critical integer m.
The conclusion is the two clauses of the conjecture:
(i) the order of vanishing of L at m equals the Selmer rank at m;
(ii) the leading coefficient of L at m equals the product of the
transcendental factor and the Tamagawa number at m.

Choices made where the source is rough, flagged for the human reviewer:
* Motives, motivic L-functions, Selmer groups, periods, regulators and
Tamagawa numbers are absent from Mathlib, so they are part of the data
(BlochKatoSetup); the equations ord_zero and ord_nonzero record the only
facts tying the order of vanishing to the values of L that are
expressible here: a positive vanishing order means L takes the value 0 at
m, and a vanishing order of 0 means L takes a nonzero value at m.
* The order of vanishing is a natural number (the multiplicity of a zero
of a meromorphic function), the Selmer rank is an integer (a priori a
difference of two dimensions), and clause (i) casts the order to the
integers.
* The leading coefficient is part of the data: in the actual mathematics
it is determined by L (the first nonzero derivative at m), which cannot
be expressed here because Mathlib has no theory of meromorphic or
analytic functions.
* The source's remark that the conjecture generalizes the Birch and
Swinnerton-Dyer conjecture is not formalized.
-/

namespace OMA.S_wpc_bloch_kato_l_values

/-- The data of a motive over the number field K, as far as the
Bloch-Kato conjecture on special values of its L-function is concerned:
the completed L-function, the critical integers, the rank of the
Bloch-Kato Selmer group (minus the rank of the global invariants), the
transcendental factor (periods times regulators), the Tamagawa number
(the algebraic factor), and the order of vanishing and the leading
coefficient of the L-function at the critical integers. -/
structure BlochKatoSetup (K : Type uK)
    (hField : Field K)
    (hAlg : Algebra ℚ K)
    (hFin : FiniteDimensional ℚ K) : Type (max uK 0) where
  L : ℂ → ℂ
  critical : Set ℤ
  selmerRank : ℤ → ℤ
  transcendental : ℤ → ℂ
  tamagawa : ℤ → ℂ
  ord : ℤ → ℕ
  lead : ℤ → ℂ
  ord_zero : ∀ m, 0 < ord m → L (m : ℂ) = 0
  ord_nonzero : ∀ m, ord m = 0 → L (m : ℂ) ≠ 0

/-- The Bloch-Kato conjecture on special values of L-functions (source):
for a motive M over a number field, at each critical integer m, the order
of vanishing of the L-function at m equals the rank of the corresponding
Bloch-Kato Selmer group (minus the rank of the global invariants), and
the leading coefficient at m is given by the product of the
transcendental factor (periods and regulators) and the Tamagawa number. -/
theorem main :
  ∀ (K : Type uK)
      (hField : Field K)
      (hAlg : Algebra ℚ K)
      (hFin : FiniteDimensional ℚ K)
      (d : BlochKatoSetup K hField hAlg hFin)
      (m : ℤ) (hm : m ∈ d.critical)
  , (d.ord m : ℤ) = d.selmerRank m ∧
    d.lead m = d.transcendental m * d.tamagawa m := by
  sorry

end OMA.S_wpc_bloch_kato_l_values
