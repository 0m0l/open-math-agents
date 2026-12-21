import Mathlib

/-!
# Every proper filter extends to an ultrafilter

Source: https://mathoverflow.net/questions/146966
Credit: @vince-gonzalez

The post observes that the existence of a supercompact cardinal seems to force the least measurable
cardinal to carry many normal measures, and asks whether having exactly one normal measure on it is
consistent with a large cardinal axiom.

Formalized here is the unconditional part of what a normal measure is: every filter that is not the
whole powerset is refined by an ultrafilter. A normal measure on a measurable cardinal is a
`κ`-complete nonprincipal ultrafilter with a further closure property, so counting normal measures
is counting ultrafilters of a particular kind; that ultrafilters refining a given filter exist at
all is a theorem of `ZFC`, with no large cardinal assumed.

NOT captured: measurable and supercompact cardinals, normality and `κ`-completeness, counting
normal measures, anti-large-cardinal axioms, consistency strength, and the consistency question the
post asks.
-/

namespace OMA.S_mo_146966

theorem main : ∀ (α : Type) (f : Filter α), f.NeBot → ∃ u : Ultrafilter α, (u : Filter α) ≤ f := by
  sorry

end OMA.S_mo_146966
