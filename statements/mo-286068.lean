import Mathlib.Init

/-!
The two multipliers under the local invariant convention (nonarchimedean
local fields). Use the standard Kummer identification with the Brauer
group, its unramified cyclic description, and cor ∘ res = [L:K].
In that description a class m/d, m ≥ 0, is represented on the cyclic
Frobenius quotient of order d by the carry cocycle with valuation m
per carry. One reads the invariant by taking the valuation of the d-th
power of a lifted Frobenius, divided by d, modulo integers.

Under restriction Frobenius advances by f steps and valuation scales
by e, where f and e are the residue degree and ramification index.
Use the f-th power of the old lift, so a step can include several
carries. We compute the new valuation by actually summing carries,
including f not coprime to d. The same d works even if the unramified
extension becomes smaller, by inflation. Replacing the lift changes
the sum by a multiple of d. We deduce the corestriction multiplier by
divisibility, without cancelling n in the torsion group Q/Z.
-/
namespace OMA.S_mo_286068

def carries (d f : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => carries d f j + (j*f % d + f) / d

def restricted (d e f m : Nat) := e * m * carries d f d

/-- Equality of fractions modulo integers by cross multiplication. -/
def same (a b u v : Nat) : Prop :=
  ∃ t s : Nat, a*v + t*(b*v) = u*b + s*(b*v)

theorem main : (∀ d e f m : Nat, 0 < d →
      restricted d e f m = (e*f)*m ∧
      ∀ k, same (restricted d e f m + k*d) d ((e*f)*m) d) ∧
    ∀ e f : Nat, 0 < e → 0 < f →
      ∀ (Q : Type) (cls : Nat → Nat → Q) (cor : Q → Q),
      (∀ a b u v, 0 < b → 0 < v → same a b u v → cls a b = cls u v) →
      (∀ m d, 0 < d → cor (cls (restricted d e f m) d) = cls ((e*f)*m) d) →
      ∀ m d, 0 < d → cor (cls m d) = cls m d := by
  sorry
end OMA.S_mo_286068
