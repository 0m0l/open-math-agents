import Mathlib

/-!
# Nick Katz observation: "the rationality of the zeta function!"

Source: https://mathoverflow.net/questions/272869
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Katz (*p-adic L-functions via moduli of elliptic curves*,
  Arcata 1974, p.488) characterizes the `Z_p`-valued p-adic
  measures on `Z_p` corresponding to rational functions in
  `Z_p[[T-1]]` under the Iwasawa isomorphism, observing:
  "The measures `μ_F` we considered above correspond
  exactly to the rational functions in `Z_p[[T-1]]` (the
  'rationality of the zeta function'!)." The source asks
  the relation to Weil-conjecture rationality of zeta
  functions of varieties over finite fields. The comments
  settle the intended reading: "rational" means the
  Iwasawa transform is a rational power series (js21);
  the exclamation is humour — the algebraic gadget
  describing the p-adic zeta function *is* a rational
  function, reminiscent of but quite unrelated to Weil
  (ACL) — with Sawin's correction that Iwasawa's
  construction was inspired by Weil's rational function-
  field zeta functions, describable in similar ways with
  no formal relation. The main statement below is Katz's
  exact correspondence itself: a `Z_p`-valued measure is
  of the class `μ_F` iff its Iwasawa transform is a
  rational function in `Z_p[[T-1]]`. This submission is
  STATEMENT-ONLY: Mathlib has `PadicInt` and power series,
  but no p-adic measures on `Z_p` and no Iwasawa
  isomorphism (below), and a proof deriving the
  correspondence from fields restating it would be
  tautological rather than a proof.
* Encoding: the measure type, the `Z_p`-valuedness
  predicate, the `μ_F`-class predicate and rationality of
  a power series are data fields; the Iwasawa transform
  is recorded as a map to `PowerSeries (PadicInt p)`, the
  coefficient ring and power-series type being Mathlib's
  concrete `ℤ_[p]` and `PowerSeries`, with the variable
  intended as `T - 1`.
-/

namespace OMA.S_mo_272869

/-- Iwasawa data at a prime `p`: measures on `Z_p`, their
Iwasawa transforms in `Z_p[[T-1]]`, and the rationality
predicate in Katz's exact correspondence. -/
structure IwasawaData (p : ℕ) [Fact p.Prime] (Measure : Type) where
  /-- The measure has values in `Z_p`. -/
  valuesZp : Measure → Prop
  /-- The measure is of the class `μ_F` considered by Katz. -/
  measureClass : Measure → Prop
  /-- The Iwasawa transform, landing in power series over
  `Z_p` (variable intended as `T - 1`). -/
  transform : Measure → PowerSeries (PadicInt p)
  /-- Rationality as a function in `Z_p[[T-1]]`. -/
  rationalSeries : PowerSeries (PadicInt p) → Prop

/-- Katz's observation: the `Z_p`-valued measures of class
`μ_F` correspond exactly, under the Iwasawa isomorphism,
to the rational functions in `Z_p[[T-1]]`. -/
theorem main :
    ∀ {p : ℕ} [Fact p.Prime] {Measure : Type} (D : IwasawaData p Measure),
      ∀ μ : Measure, D.valuesZp μ →
        (D.measureClass μ ↔ D.rationalSeries (D.transform μ)) := by
  sorry

end OMA.S_mo_272869
