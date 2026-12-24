import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

/-!
Source: https://mathoverflow.net/questions/81620
Credit: @Kay0k1

Degree two for a finite product of cyclic groups: resolve the hidden
extension in the reduced Atiyah-Hirzebruch filtration by naturality.
Write Aᵢ for H₁ of the cyclic factor with mod two coefficients (zero
or Z/2), B for H₂ of BG with integral coefficients (the exterior
square of G), and E for the reduced stable group. The filtration has
bottom map j from the product of Aᵢ and quotient map p to B.

Since cyclic factors have zero integral H₂, their bottom maps kᵢ
are isomorphisms. Given the naturality squares for the projections rᵢ,
we show that these projections together with p give a specified
isomorphism E ≃ (product Aᵢ) × B. In particular there is no additive
extension ambiguity. The sphere summand for BG with disjoint basepoint
is separate. This proves the extension step from the filtration data,
not the spectral sequence, its edge terms, or the stable stems.
-/

namespace OMA.S_mo_81620

variable {I : Type} {A C : I → Type} [∀ i, AddCommGroup (A i)]
  [∀ i, AddCommGroup (C i)] {E B : Type} [AddCommGroup E] [AddCommGroup B]

def Coordinates (p : E →+ B) (k : ∀ i, A i ≃+ C i) (r : ∀ i, E →+ C i)
    (e : E) : (∀ i, A i) × B :=
  (fun i => (k i).symm (r i e), p e)

theorem main :
    ∀ (I : Type) (A C : I → Type) [∀ i, AddCommGroup (A i)]
      [∀ i, AddCommGroup (C i)] (E B : Type) [AddCommGroup E] [AddCommGroup B]
      (j : (∀ i, A i) →+ E) (p : E →+ B) (k : ∀ i, A i ≃+ C i)
      (r : ∀ i, E →+ C i),
      Function.Surjective p →
      (∀ e, p e = 0 ↔ ∃ a, j a = e) →
      (∀ i a, r i (j a) = k i (a i)) →
      ∃ iso : E ≃+ ((∀ i, A i) × B), ∀ e, iso e = Coordinates p k r e := by
  sorry

end OMA.S_mo_81620
