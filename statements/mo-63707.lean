import Mathlib.Init

/-!
Compare over C a smooth plane curve of degree d+4 and a hyperelliptic
curve of the same genus g=(d+3)(d+2)/2 (e.g. the Fermat curve and a
double cover branched at 2g+2 points).

Standard geometric inputs in numerical form:
* A general plane projection of an embedded curve is birational, with
  arithmetic genus bounding geometric genus.
* For an embedding of the hyperelliptic curve take two linear forms
  whose ratio lies outside the degree-two subfield. Such a pair exists
  since coordinate ratios generate the function field. This ratio and
  the double cover give a birational image in P¹ × P¹ of bidegree (2,k),
  k ≤ embedding degree, so g ≤ k-1 by adjunction and normalization.
* Riemann–Roch gives h⁰(mK)+g=m(2g-2)+1 for m ≥ 2.
We compute the minimum for the plane curve and an unbounded gap to
every embedding of the second, at identical canonical Hilbert polynomial.
-/
namespace OMA.S_mo_63707
def minimum (E : Nat → Prop) (n : Nat) := E n ∧ ∀ j, E j → n ≤ j

theorem main : ∀ (d g : Nat) (P H : Nat → Prop) (f h : Nat → Nat),
    2*g = (d+3)*(d+2) → P (d+4) →
    (∀ j, P j → 2*g ≤ (j-1)*(j-2)) →
    (∀ j, H j → ∃ k, k ≤ j ∧ g+1 ≤ k) →
    (∀ m, 2 ≤ m → f m + g = m*(2*g-2) + 1) →
    (∀ m, 2 ≤ m → h m + g = m*(2*g-2) + 1) →
    minimum P (d+4) ∧
    (∀ j, H j → 2*(d+4) + d*(d+3) ≤ 2*j) ∧
    (∀ m, 2 ≤ m → f m = h m ∧ f (m+1) = f m + (2*g-2)) := by
  sorry
end OMA.S_mo_63707
