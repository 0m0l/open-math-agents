import Mathlib

/-!
# Algebraization of Brauer classes in a paper of Lieblich

Source: https://mathoverflow.net/questions/261461
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Lieblich, *Unirationality of K3 surfaces*
  (arXiv:1403.3073v4), Proposition 4.1, quoted in the
  source: for `k` algebraically closed of characteristic
  `p ≥ 5` and `X/k` an (Artin) supersingular K3 surface,
  there exists `α ∈ Br(X ⊗_k k[[t]])` such that (1) some
  Azumaya algebra of degree `p` has class `α`,
  (2) `α|_{t=0} = 0` in `Br(X)`, and (3) restriction of
  `α` to the formal scheme `X ×_k Spf k[[t]]` gives an
  isomorphism `Spf k[[t]] ≅ \widehat{Br(X)}`. The
  asker's reading: `F = \widehat{Br}(X)` is
  pro-representable by `Spf k[[t]]` (Artin supersingular),
  the identity gives `α ∈ lim← F(k[[t]]/t^n)`, and
  "algebraization" is whether it lies in the image of
  `F(k[[t]]) → lim← F(k[[t]]/t^n)`; the asker cannot
  locate this in *Rational curves in the moduli of
  supersingular K3s*, guessing the proof is buried in
  representability of `R²π_* μ_p` there (`π : X → Spec k`),
  and an edit asks also about Proposition 4.2 (relative
  Artin-Tate isomorphism). A comment (Starr) identifies
  the route: `α` is a formal deformation of a specified
  Azumaya algebra of specified degree on the closed
  fibre, so algebraization should follow from the
  Grothendieck existence theorem for coherent sheaves
  (EGA III, §5). The main statement below is exactly
  Proposition 4.1 (existence of `α` with properties
  1–3); Proposition 4.2 is documented here, not asserted.
  This submission is STATEMENT-ONLY: Mathlib has field
  Brauer groups (`Algebra/BrauerGroup`) and ring-theoretic
  `IsAzumaya`, but no scheme-theoretic `Br(X ⊗ k[[t]])`,
  Azumaya algebra sheaves of degree `p` on `X`,
  supersingular K3 surfaces, formal Brauer functors,
  representability of `R²π_* μ_p`, or the Grothendieck
  existence theorem (grep-verified), so no proof is
  presently possible there.
* Encoding: algebraically closed fields of characteristic
  at least `5` with an Artin supersingular K3 surface,
  and Brauer classes over `X ⊗_k k[[t]]` with the three
  Proposition 4.1 properties, are data fields with those
  intended readings.
-/

namespace OMA.S_mo_261461

/-- Brauer algebraization data for Proposition 4.1:
Artin supersingular K3 surfaces and Brauer classes over
`X ⊗_k k[[t]]`. -/
structure BrauerData (W A : Type) where
  /-- `k` algebraically closed of characteristic `p ≥ 5`. -/
  algClosedCharGeFive : W → Prop
  /-- `X/k` is an (Artin) supersingular K3 surface. -/
  artinSupersingularK3 : W → Prop
  /-- `α ∈ Br(X ⊗_k k[[t]])` is the class of an Azumaya
  algebra of degree `p`. -/
  degreePAzumayaClass : A → Prop
  /-- `α|_{t=0} = 0` in `Br(X)`. -/
  restrictsZeroAtTZero : A → Prop
  /-- Restriction to `X ×_k Spf k[[t]]` gives
  `Spf k[[t]] ≅ \widehat{Br(X)}`. -/
  formalRestrictionIso : A → Prop

/-- Lieblich Proposition 4.1: such an `α` exists, with
degree-`p` Azumaya class, zero restriction at `t = 0`,
and the formal isomorphism. -/
theorem main :
    ∀ {W A : Type} (D : BrauerData W A) (w : W),
      D.algClosedCharGeFive w → D.artinSupersingularK3 w →
      ∃ α : A, D.degreePAzumayaClass α ∧
        D.restrictsZeroAtTZero α ∧ D.formalRestrictionIso α := by
  sorry

end OMA.S_mo_261461
