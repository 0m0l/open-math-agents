import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

namespace OMA.S_mo_332691

open scoped unitInterval
open Path.Homotopic

/-!
# MO 332691. The proposed natural unital path cochain category does not exist

Concatenation pulls cochains back in the opposite direction to composition.
Even a different choice of higher operations cannot give the indicated natural
unital construction on spaces. We obstruct it for every X with nontrivial
fundamental group, e.g. the circle.

Singular H⁰ of a path space is literally the functions on endpoint-preserving
homotopy classes: a zero cocycle takes equal values at the ends of each
singular 1-simplex, such simplices are path homotopies by exponential
adjunction, and there are no degree-zero boundaries. We work directly in
these coordinates. Any cohomologically unital A∞ category gives composition
on H⁰ with a right unit (arguments in traversal order). Naturality even up
to homotopy gives the displayed equality on H⁰ for pullback by the continuous
map I → X tracing a loop, on the triple 0,1,0. This uses no assumption
about preservation of units by the pullback.

Thus the requested Hochschild cohomology has no such natural input in
general. This does not address replacing cochains by chains or making
extra, non-natural choices of composition.
-/

abbrev H0 (k : Type) {Y : Type} [TopologicalSpace Y] (a b : Y) :=
  Path.Homotopic.Quotient a b → k

/-- Pullback of a degree-zero class along a parametrized loop. -/
def pull {k X : Type} [TopologicalSpace X] {x : X} (p : Path x x)
    {a b : I} (ha : x = p a) (hb : x = p b) (f : H0 k x x) : H0 k a b :=
  fun q => f ((q.map p.toContinuousMap).cast ha hb)

theorem main : ∀ (k X : Type) [Field k] [TopologicalSpace X] (x : X)
    [Nontrivial (Path.Homotopic.Quotient x x)],
    ¬ ∃ (mX : H0 k x x → H0 k x x → H0 k x x)
        (mI : H0 k (0 : I) 1 → H0 k (1 : I) 0 → H0 k (0 : I) 0)
        (e : H0 k x x),
      (∀ f, mX f e = f) ∧ (∀ g, mI 0 g = 0) ∧
      ∀ (p : Path x x) (f g : H0 k x x),
        pull p p.source.symm p.source.symm (mX f g) =
          mI (pull p p.source.symm p.target.symm f)
            (pull p p.target.symm p.source.symm g) := by
  sorry

end OMA.S_mo_332691
