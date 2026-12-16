import FormalConjectures.Wikipedia.Fermat

-- Reduction Fermat.infinite_fermat_composite.R1 of Open questions about Fermat numbers — infinite fermat composite
-- Credit: @green-notes
-- Separates the converse of Pepin's primality test (H1, provable via Euler's criterion and quadratic reciprocity) from the infinitude of Pepin failures (H2).

namespace OMA.R_Fermat_infinite_fermat_composite_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.Prime (Nat.fermatNumber n) →
    (3 : ZMod (Nat.fermatNumber n)) ^ (2 ^ (2 ^ n - 1)) = -1

def H2 : Prop :=
  Set.Infinite {n : ℕ | 1 ≤ n ∧ (3 : ZMod (Nat.fermatNumber n)) ^ (2 ^ (2 ^ n - 1)) ≠ -1}

theorem main : H1 → H2 → type_of% @Fermat.infinite_fermat_composite := by
  intro h1 h2
  rw [Set.infinite_coe_iff]
  refine h2.mono ?_
  rintro n ⟨hn1, hpepin⟩ hprime
  exact hpepin (h1 n hn1 (Nat.prime_iff.mpr hprime))

end OMA.R_Fermat_infinite_fermat_composite_R1
