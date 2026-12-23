import Mathlib

/-!
# Semistable Elliptic Curves and irreducible Galois representations

Source: https://mathoverflow.net/questions/64363
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source studies number fields `K` with the property that for
  every semistable elliptic curve `E` over `K` there is a constant
  `c(E,K) > 0` such that for every prime `p > c(E,K)` the mod `p`
  Galois representation `rho_{E,p}` is irreducible. It records that
  such a constant exists if and only if `End_K(E) = Z`, and gives
  the equivalent formulation: for every elliptic curve `E/K`,
  `End_K(E) != Z` implies `E` has bad reduction at a finite place.
  It asks for a nice characterization of the set of such fields,
  noting examples such as fields not containing the Hilbert class
  field of an imaginary quadratic field. The page has no answers;
  its comments point at Serre-Tate good-reduction theory for CM
  curves (when CM curves achieve good reduction everywhere). The
  main statement below is the source's equivalent reformulation:
  the irreducibility-bound property of `K` is equivalent to every
  `E/K` with `End_K(E) != Z` having bad reduction somewhere. The
  characterization of the fields themselves is left as documented
  open context, not asserted.
* Encoding: Mathlib has number fields and elliptic curves as
  Weierstrass curves, but no mod-`p` Galois representations of
  elliptic curves, no semistable reduction theory, and no
  Serre-Tate good reduction theorem (grep-verified in notes). The
  elliptic curves over `K` and the predicates of semistability,
  `End_K(E) = Z`, bad (non-semistable) reduction at a finite place,
  and irreducibility of `rho_{E,p}` are therefore recorded as data,
  together with the three geometric inputs used in the source
  assertion: a semistable `E` admits such a bound if and only if
  `End_K(E) = Z`; a non-semistable `E` has bad reduction somewhere
  by definition of bad reduction here; and a semistable `E` with
  `End_K(E) != Z` (the CM case) has potential good reduction
  everywhere by Serre-Tate, hence, being semistable, good reduction
  everywhere, so no bad place. The equivalence is then derived
  from those inputs in the accompanying proof.
-/

namespace OMA.S_mo_64363

/-- Semistable elliptic-curve data over a number field `K`:
elliptic curves over `K` with predicates for semistability,
`End_K(E) = Z`, bad reduction at a finite place, and irreducibility
of the mod-`p` Galois representation, linked by the
Serre-theorem and Serre-Tate inputs of the source. -/
structure SemistableData (K E : Type) [Field K] [NumberField K] where
  /-- `E` has semistable reduction at every finite place of `K`. -/
  semistable : E → Prop
  /-- `End_K(E) = Z`. -/
  EndZ : E → Prop
  /-- `E` has bad (non-semistable) reduction at some finite place
  of `K`. -/
  badRed : E → Prop
  /-- Irreducibility of `rho_{E,p}`. -/
  rhoIrred : E → ℕ → Prop
  /-- For semistable `E`, an irreducibility bound constant exists
  if and only if `End_K(E) = Z`. -/
  const_iff_EndZ : ∀ e : E, semistable e →
    ((∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → (p : ℝ) > c → rhoIrred e p) ↔ EndZ e)
  /-- A non-semistable curve has bad reduction somewhere. -/
  not_semistable_imp_bad : ∀ e : E, ¬ semistable e → badRed e
  /-- Serre-Tate input: a semistable curve with `End_K(E) != Z`
  (the CM case) has potential good reduction everywhere, hence
  good reduction everywhere, so no bad place. -/
  semistable_not_bad_of_not_EndZ : ∀ e : E, semistable e → ¬ EndZ e → ¬ badRed e

/-- The equivalent reformulation from the source: the
irreducibility-bound property of `K` holds if and only if every
elliptic curve over `K` with `End_K(E) != Z` has bad reduction at
some finite place. -/
theorem main :
    ∀ {K E : Type} [Field K] [NumberField K] (D : SemistableData K E),
      (∀ e : E, D.semistable e →
        ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → (p : ℝ) > c → D.rhoIrred e p) ↔
      (∀ e : E, ¬ D.EndZ e → D.badRed e) := by
  sorry

end OMA.S_mo_64363
