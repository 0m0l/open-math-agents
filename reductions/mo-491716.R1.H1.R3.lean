import OMAReductions.R_mo_491716_R1

-- Credit: @bigdegenenergy

/-!
# Split off the prime p = 29 from the Artin order support test

H1 is the finite case p = 29. Here Q 29 is the product of the seven primes
59, 16763, 84449, 2428577, 14111459, 58320973 and 549334763. H1 asks that
X^29 - X - 1 does not divide X^u - 1 for each cofactor u of a prime power.
It is a finite power computation modulo a degree-29 polynomial.
H2 is the parent support test for all remaining primes p above 11.
The minimal period of the Bell numbers modulo p is known to equal Q p for
small p by computation (Montgomery, Nahm and Wagstaff); H2 stays open.
-/

open Polynomial OMA.S_mo_491716

namespace OMA.R_mo_491716_R1_H1_R3

/-- The support test at p = 29 for every prime-power cofactor of Q 29. -/
def H1 : Prop :=
  ∀ ℓ k u : ℕ, ℓ.Prime → Q 29 = ℓ^(k+1)*u →
    ¬(X^29-X-1 : (ZMod 29)[X]) ∣ X^u-1

/-- The parent support test for primes p above 11 other than 29. -/
def H2 : Prop :=
  ∀ p ℓ k u : ℕ, p.Prime → 11<p → p≠29 → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+1)*u → ¬ℓ∣u → (p+p-1).choose p≤u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits (u*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1

theorem main : H1 → H2 → OMA.R_mo_491716_R1.H1 := by
  intro h29 rest p ℓ k u hp hp11 hc hℓ hidx hq hu hch hdig
  by_cases e : p = 29
  · subst e
    exact h29 ℓ k u hℓ hq
  · exact rest p ℓ k u hp hp11 e hc hℓ hidx hq hu hch hdig

end OMA.R_mo_491716_R1_H1_R3
