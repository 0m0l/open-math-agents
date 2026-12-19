import OMAReductions.R_oeis_a214788_R2

-- Step oeis-a214788.R2.H2: hypothesis H2 of reduction oeis-a214788.R2
-- Credit: @MK-Henry
-- H2 := for n = 6 p^e q^f with p^e q^f = 1 mod 4, an endpoint hit at n - 4 is never the first hit.
-- Method (following the outline in @i-kacba's desk note on oeis-a214788): the odd part r = p^e q^f
-- has a Fibonacci period dividing 4uv with 49uv <= 16r, so T = 8uv satisfies 2T < 6r - 4. Both
-- 6r - 4 - T and 6r - 4 - 2T keep the hit modulo r and are 2 mod 8; one of them is prime to 3,
-- which gives the hit modulo 6 as well.

theorem OMA.solution : OMA.R_oeis_a214788_R2.H2 := by
  intro p q e f pp qp p29 q31 lt ep fp r4 _ _ _ _ _
  show 6*(p^e*q^f) ∣ Nat.fib (6*(p^e*q^f)-4)+5 →
    ∃ j : ℕ, 0<j ∧ j<6*(p^e*q^f)-4 ∧ 6*(p^e*q^f) ∣ Nat.fib j+5
  intro hit
  obtain ⟨u, u0, du, bu⟩ := A214788.prime_power_quarter pp (by omega : 7 ≤ p) ep
  obtain ⟨v, v0, dv, bv⟩ := A214788.prime_power_quarter qp (by omega : 7 ≤ q) fp
  have cop : Nat.Coprime (p^e) (q^f) :=
    Nat.Coprime.pow e f ((Nat.coprime_primes pp qp).2 (by omega))
  have per := A214788.compound_return cop du dv
  have pe : p ≤ p^e := Nat.le_self_pow ep.ne' p
  have qf : q ≤ q^f := Nat.le_self_pow fp.ne' q
  have big : 29*31 ≤ p^e*q^f := Nat.mul_le_mul (p29.trans pe) (q31.trans qf)
  have prod : (7*u)*(7*v) ≤ (4*p^e)*(4*q^f) := Nat.mul_le_mul bu bv
  have b49 : 49*(u*v) ≤ 16*(p^e*q^f) := by nlinarith [prod]
  have w0 : 0 < u*v := Nat.mul_pos u0 v0
  have six : ∀ s : ℕ, s.Prime → 29 ≤ s → Nat.Coprime 6 s := fun s sp s29 =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd sp).2
      (fun d => by have := Nat.le_of_dvd (by decide) d; omega))
  have c6 : Nat.Coprime 6 (p^e*q^f) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (six p pp p29))
      (Nat.Coprime.pow_right _ (six q qp (by omega)))
  have rhit : p^e*q^f ∣ Nat.fib (6*(p^e*q^f)-4)+5 := (dvd_mul_left _ _).trans hit
  have cyc := A214788.period_fib (m:=6) (t:=24) (by decide) (by decide)
  set r := p^e*q^f with hR
  clear_value r
  set w := u*v with hW
  clear_value w
  have perT : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)) ∣ 8*w :=
    per.trans ⟨2, by ring⟩
  have shiftHit : ∀ s : ℕ, (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)) ∣ s →
      s < 6*r-4 → r ∣ Nat.fib (6*r-4-s)+5 := by
    intro s hs small
    have eq := A214788.shifted r s hs ((6*r-4-s : ℕ) : ℤ)
    have idx : ((6*r-4-s : ℕ) : ℤ)+s=((6*r-4 : ℕ) : ℤ) := by omega
    rw [idx] at eq
    exact A214788.transfer rhit (by simpa using eq.symm)
  have sixHit : ∀ j : ℕ, j % 8 = 2 → j % 3 ≠ 0 → 6 ∣ Nat.fib j+5 := by
    intro j h8 h3
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← cyc.map_mod_nat j]
    rcases (by omega : j % 24 = 2 ∨ j % 24 = 10) with h | h <;> rw [h] <;> decide
  have finish : ∀ s : ℕ, (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)) ∣ s →
      0 < s → s % 8 = 0 → s < 6*r-4 → (6*r-4-s) % 3 ≠ 0 →
      ∃ j : ℕ, 0<j ∧ j<6*r-4 ∧ 6*r ∣ Nat.fib j+5 := by
    intro s hs s0 s8 small s3
    exact ⟨6*r-4-s, by omega, by omega,
      Nat.Coprime.mul_dvd_of_dvd_of_dvd c6 (sixHit _ (by omega) s3) (shiftHit s hs small)⟩
  rcases (by omega : (8*w) % 3 = 2 ∨ (6*r-4-8*w) % 3 ≠ 0) with h | h
  · exact finish (2*(8*w)) (dvd_mul_of_dvd_right perT 2) (by omega) (by omega) (by omega) (by omega)
  · exact finish (8*w) perT (by omega) (by omega) (by omega) h
