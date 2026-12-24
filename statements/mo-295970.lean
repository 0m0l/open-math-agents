import Mathlib.Data.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/295970
Credit: @Kay0k1

Obstruction for the algebraic tensor square (also two distinct factors)
of spherical SL2 principal series in the compact weight model. With
E e_n=(s+n)e_{n+1}, F e_n=(s-n)e_{n-1}, H e_n=2n e_n,
the cross term of the diagonal Casimir is E tensor F + F tensor E
+ H tensor H / 2. On total weight 2k it has no nonzero eigenvector
even among sequences supported above by a bound, when neither parameter
is integral. Thus no algebraic splitting into Casimir eigenmodules of
the usual weight type is possible. This does not exclude a Hilbert
direct integral or identify a commuting group.
-/

namespace OMA.S_mo_295970

def cross (s t : ℂ) (k : ℤ) (v : ℤ → ℂ) (n : ℤ) : ℂ :=
  (s + ((n-1 : ℤ) : ℂ)) * (t - ((k-(n-1) : ℤ) : ℂ)) * v (n-1) +
  (s - ((n+1 : ℤ) : ℂ)) * (t + ((k-(n+1) : ℤ) : ℂ)) * v (n+1) +
  2 * (n : ℂ) * ((k-n : ℤ) : ℂ) * v n

theorem main :
    ∀ s t : ℂ, (∀ n : ℤ, s + n ≠ 0) → (∀ n : ℤ, t - n ≠ 0) →
      ∀ (k : ℤ) (c : ℂ) (v : ℤ → ℂ), (∃ N : ℤ, ∀ n > N, v n = 0) →
        (∀ n, cross s t k v n = c * v n) → ∀ n, v n = 0 := by
  sorry

end OMA.S_mo_295970
