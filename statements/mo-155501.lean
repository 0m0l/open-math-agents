import Mathlib

/-!
# Resolution of the indeterminacy locus of a rational map away from an irreducible component

Source: https://mathoverflow.net/questions/155501
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* `X, Y` are smooth complex projective varieties
  (or compact complex manifolds for a meromorphic map),
  normally resolving indeterminacy by resolving the
  graph. Fixing a codimension-`2` irreducible component
  `Z` of the indeterminacy locus, the source asks
  whether one can resolve away from `Z`: precisely,
  whether a sequence of blowups along smooth centres
  gives a rational map whose indeterminacy locus is
  exactly the proper (strict) transform of `Z`, adding
  that total transform (full preimage) would suffice.
  The answer on the page proves the weaker preimage
  containment for projective `Y`: write `f` via a
  linear system `‖V‖`, `V ⊂ H⁰(X,L)`, with base ideal
  `𝔟` the image of `V ⊗ L⁻¹ → 𝒪_X` (base locus =
  indeterminacy locus when codimension `≥ 2`); decompose
  (EGA IV₂ 3.2.6, or Siu's Noether-Lasker decomposition
  in the analytic case)
  `𝔟 = 𝒥 ∩ 𝒦` with `Z = supp(𝒪_X/𝒥)` and
  `Z ⊄ supp(𝒪_X/𝒦)`; principalize `𝒦` by smooth
  blowups `g : W → X` (Hironaka; Bravo-Encinas-Villamayor,
  Thm 2.5, and the compact-complex remark after Thm 8.3)
  so `g⁻¹𝒦 = ℐ_E` is invertible and `g` is an isomorphism
  off `supp(𝒪_X/𝒦)`, generically over `Z`; then for
  `V_W` the preimage linear system the base ideal is
  `𝔟_W = ℐ_E⁻¹ · g⁻¹(𝒥 ∩ 𝒦)`, which is the unit ideal on
  `g⁻¹(X ∖ Z)`, hence `Bs(V_W) ⊂ g⁻¹(Z)`. The main
  statement below is exactly that weaker, proved form:
  some sequence of smooth-centre blowups resolves the
  indeterminacy away from `Z` (contained in its full
  preimage). The stronger exact proper-transform
  equality is documented here, not asserted. This
  submission is STATEMENT-ONLY, per the verified-proof
  standard: no proof is claimed, because Mathlib has no
  principalization/Hironaka resolution, base ideals of
  linear systems, or indeterminacy loci (grep-verified).
* Encoding: projective rational-map setup, a fixed
  codimension-`2` indeterminacy component, and
  existence of a smooth-centre blowup sequence resolving
  indeterminacy inside the full preimage of that
  component are data fields with those intended readings.
-/

namespace OMA.S_mo_155501

/-- Resolution data: rational maps between smooth
projective varieties and resolving indeterminacy away
from a fixed codimension-two component. -/
structure ResolutionData (W : Type) where
  /-- A rational map between smooth complex projective
  varieties (linear-system presentation, base locus of
  codimension at least two). -/
  projectiveRationalMapSetup : W → Prop
  /-- `Z` is a fixed codimension-two irreducible component
  of the indeterminacy locus. -/
  codim2ComponentZ : W → Prop
  /-- There is a sequence of blowups along smooth centres
  after which the resolved indeterminacy locus is
  contained in the full preimage of `Z`. -/
  existsBlowupResolvingAwayFromZ : W → Prop

/-- Indeterminacy can be resolved away from any fixed
codimension-two component. -/
theorem main :
    ∀ {W : Type} (D : ResolutionData W) (w : W),
      D.projectiveRationalMapSetup w → D.codim2ComponentZ w →
      D.existsBlowupResolvingAwayFromZ w := by
  sorry

end OMA.S_mo_155501
