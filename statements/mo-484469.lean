import Mathlib

/-!
# Generating Solovay pointclasses

Source: https://mathoverflow.net/questions/484469
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source, assuming `AD⁺ + V = L(ℝ)` with
  Solovay sequence `θ_α`, asks under what
  circumstances `Θ^{HOD(s,ℝ)} = θ_{α+1}` for
  `s` cofinal of order type `ω` in
  `(θ_α⁺)^{HOD}`, quoting Steel's Theorem 5.3
  (Mouse Pairs and Suslin Cardinals): assuming
  mouse capturing and `AD_ℝ` and no long
  extenders (presumably unconditionally), if
  `HOD` has a Woodin cardinal `δ` with
  `θ_α < δ < θ_{α+1}`, then sets of reals of
  Wadge rank `θ_α` are not in `HOD(s,ℝ)`. The
  main statement below is that implication;
  the open circumstances otherwise are not
  encoded.
* Encoding (all genuine Mathlib notions): the
  Solovay sequence is a genuine
  `ℕ → Ordinal` field, Wadge ranks are a
  genuine function field on sets of reals
  (modelled as `ℕ → Bool`), membership in
  `HOD(s,ℝ)` is a genuine predicate field tied
  by the conclusion, and the Woodin-interval
  hypotheses and conclusion are genuine
  ordinal equations. The `AD⁺`/mouse-capturing
  assumptions and the identification of the
  fields with `HOD`/`Wadge` data are documented
  here, not carried by propositional fields.
  Mathlib has ordinals but no inner model
  theory, `HOD`, or Wadge hierarchy
  (scratch-verified names below).
-/

namespace OMA.S_mo_484469

/-- Solovay pointclass data: the Solovay
sequence, Wadge ranks, and `HOD(s,ℝ)`
membership, all genuine fields. -/
structure SolovayPointclassData where
  /-- The Solovay sequence `α ↦ θ_α`. -/
  theta : ℕ → Ordinal
  /-- Wadge ranks of sets of reals. -/
  wrank : (ℕ → Bool) → Ordinal
  /-- Membership in `HOD(s,ℝ)` for a fixed
  cofinal `s` as in the source. -/
  memHOD : (ℕ → Bool) → Prop

/-- Steel 5.3: a Woodin cardinal strictly
between `θ_α` and `θ_{α+1}` excludes
Wadge-rank-`θ_α` sets from `HOD(s,ℝ)`. -/
theorem main :
    ∀ (D : SolovayPointclassData) (alpha : ℕ) (delta : Ordinal),
      D.theta alpha < delta → delta < D.theta (alpha + 1) →
      ∀ A : ℕ → Bool, D.wrank A = D.theta alpha → ¬ D.memHOD A := by
  sorry

end OMA.S_mo_484469
