import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic

/-!
Source: https://mathoverflow.net/questions/448119
Credit: @Kay0k1

Concrete benefit of the representation interpretation: on the degree
one rectangular GL(I) x GL(J) space the two actions recover each other
as full commutants. We prove both centralizer identities in coordinates
for arbitrary nonempty finite index sets. The first equations say a
four-index operator commutes with each left matrix unit E_ab; the
second use right matrix units. These are infinitesimal GL actions.
Thus the invariant endomorphisms need just the opposite matrix algebra,
with unique coefficients. This is not the full polynomial FFT.
-/

namespace OMA.S_mo_448119

def Central {I J : Type} [DecidableEq I] (T : I → J → I → J → ℂ) : Prop :=
  ∀ a b i j k l, (if i = a then T b j k l else 0) =
    (if k = b then T i j a l else 0)

def OppositeAction {I J : Type} [DecidableEq I] (T : I → J → I → J → ℂ) : Prop :=
  ∃! B : J → J → ℂ, ∀ i j k l, T i j k l = if i = k then B j l else 0

theorem main :
    ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      [DecidableEq I] [DecidableEq J] (T : I → J → I → J → ℂ),
      (Central T ↔ OppositeAction T) ∧
      (Central (fun j i l k => T i j k l) ↔ OppositeAction (fun j i l k => T i j k l)) := by
  sorry

end OMA.S_mo_448119
