import OMAReductions.R_mo_350730_R1_H1_R1

/-!
Proof of `mo-350730.R1.H1.R1.H3`:
The only even prime is `p = 2`, witnessed by `k = 1, m = 1` since `fib 1 * fib 1 = 1 < 2`
and `1` is a primitive `1`-st root of unity in `ZMod 2`.
-/

theorem OMA.solution : OMA.R_mo_350730_R1_H1_R1.H3 := by
  intro p heven hp
  have h2 : 2 ∣ p := even_iff_two_dvd.1 heven
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  subst hp2
  refine ⟨1, 1, by decide, ?_⟩
  simpa [Nat.fib_one] using (IsPrimitiveRoot.one (R := ZMod 2))
