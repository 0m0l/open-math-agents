import OMAStatements.S_mo_295970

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

open OMA.S_mo_295970


theorem OMA.solution : type_of% @OMA.S_mo_295970.main := by
  intro s t hs ht k c v hb he
  obtain ⟨N,hN⟩ := hb
  have step : ∀ d : ℕ, ∀ n : ℤ, N - (d : ℤ) < n → v n = 0 := by
    intro d
    induction d with
    | zero =>
      intro n hn
      exact hN n (by omega)
    | succ d ih =>
      intro n hn
      have e := he (n+1)
      unfold cross at e
      rw [show n+1-1 = n by omega, ih (n+1+1) (by omega),
        ih (n+1) (by omega), mul_zero, mul_zero, mul_zero, add_zero, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (hs n) (ht (k-n)))
  intro n
  exact step (N-n+1).toNat n (by omega)
