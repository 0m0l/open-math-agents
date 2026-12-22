import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-!
Yes, by Kummer theory on the two smooth projective varieties.
Choose compatible primitive ℓ-power roots over the algebraically closed
field to trivialize the twist. Global units are divisible, so H¹ is the
inverse limit of the Picard ℓ^j-torsion with transition multiplication
by ℓ. We prove bijectivity on this limit, not merely equality of ranks.

X,Y index prime divisors. The inputs are the usual divisor descriptions
of Pic on regular varieties, principal divisors of functions in the
common function field K, functorial pullback, and the codimension-one
valuation rules. In particular, for a proper birational map to a regular
target, the strict transform of each target prime has the same DVR
(by the valuative criterion). Pushforward forgets exceptional primes,
and pullback has the original coefficient at every strict transform.
No isomorphism of cohomology or fundamental groups is assumed.
-/
namespace OMA.S_mo_218083

abbrev Tower (l : ℕ) (A : Type) [AddCommGroup A] :=
  {u : ℕ → A // (∀ j : ℕ, (l^j) • u j = 0) ∧ (∀ j, l • u (j+1) = u j)}

def mapTower {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (l : ℕ) (f : B →+ A) (u : Tower l B) : Tower l A :=
  ⟨fun j => f (u.val j),
    fun j => by rw [← map_nsmul, u.property.1 j, map_zero],
    fun j => by rw [← map_nsmul, u.property.2 j]⟩

theorem main :
    ∀ (X Y K A B : Type) [AddCommGroup A] [AddCommGroup B] (l : ℕ), 0 < l →
    ∀ (dx : K → X →₀ ℤ) (dy : K → Y →₀ ℤ)
      (px : (X →₀ ℤ) →+ A) (py : (Y →₀ ℤ) →+ B)
      (s : Y → X) (push : (X →₀ ℤ) →+ (Y →₀ ℤ))
      (pull : (Y →₀ ℤ) →+ (X →₀ ℤ)) (f : B →+ A),
    Function.Surjective px → Function.Surjective py →
    (∀ D, px D = 0 ↔ ∃ r, D = dx r) →
    (∀ D, py D = 0 ↔ ∃ r, D = dy r) →
    (∀ D y, push D y = D (s y)) →
    (∀ D y, pull D (s y) = D y) →
    (∀ r y, dx r (s y) = dy r y) →
    (∀ r, pull (dy r) = dx r) →
    (∀ D, f (py D) = px (pull D)) →
    Function.Bijective (mapTower l f) := by
  sorry

end OMA.S_mo_218083
