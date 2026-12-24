import Mathlib

/-!
Source: https://mathoverflow.net/questions/474414
Credit: @Kay0k1

A chain-level test for the 3-torsion question, applicable to the integral
bar complex of the integer points of simply connected E7. H3 has a nonzero
class killed by 3 iff some mod-3 degree-four cycle cannot be lifted to
an integral cycle by changing its representative by a multiple of 3.
Only cancellation of 3 in degrees two and three is required (automatic
for free integral chains). No computation of E7 boundary ranks is claimed.
-/

namespace OMA.S_mo_474414

def HasThreeTorsion {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →+ B) (e : B →+ C) : Prop :=
  ∃ z : B, e z = 0 ∧ z ∉ Set.range d ∧ (3 : ℕ) • z ∈ Set.range d

theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (d : A →+ B) (e : B →+ C), (∀ a, e (d a) = 0) →
      Function.Injective (fun x : B => (3 : ℕ) • x) →
      Function.Injective (fun x : C => (3 : ℕ) • x) →
      (HasThreeTorsion d e ↔
        ∃ a : A, (∃ b : B, d a = (3 : ℕ) • b) ∧
          ∀ t : A, d (a - (3 : ℕ) • t) ≠ 0) := by
  sorry

end OMA.S_mo_474414
