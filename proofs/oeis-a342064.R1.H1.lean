import OMAReductions.R_oeis_a342064_R1
import Mathlib

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a342064_R1.H1 := by
  intro a b c d ha hb hc hd h5 hab hbc hcd
  have hcop480 : ∀ p : ℕ, p.Prime → 5 < p → Nat.Coprime 480 p := by
    intro p hp hp5
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    have h : p ∣ 2 ^ 5 * 3 * 5 := hdiv
    rcases (hp.prime.dvd_mul.mp h) with h1 | h1
    · rcases (hp.prime.dvd_mul.mp h1) with h2 | h2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by norm_num) this
        omega
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
  have hcard : ∀ p : ℕ, p.Prime → p.divisors.card = 2 := by
    intro p hp
    rw [hp.divisors]
    exact Finset.card_pair_eq_two_iff.mpr (fun h => hp.ne_one h.symm)
  have cab : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr (by omega)
  have cac : Nat.Coprime a c := (Nat.coprime_primes ha hc).mpr (by omega)
  have cad : Nat.Coprime a d := (Nat.coprime_primes ha hd).mpr (by omega)
  have cbc : Nat.Coprime b c := (Nat.coprime_primes hb hc).mpr (by omega)
  have cbd : Nat.Coprime b d := (Nat.coprime_primes hb hd).mpr (by omega)
  have ccd : Nat.Coprime c d := (Nat.coprime_primes hc hd).mpr (by omega)
  have e1 : (480 * a).divisors.card = 48 := by
    rw [(hcop480 a ha h5).card_divisors_mul, hcard a ha]
    decide
  have e2 : (480 * a * b).divisors.card = 96 := by
    rw [((hcop480 b hb (by omega)).mul_left cab).card_divisors_mul, e1, hcard b hb]
  have e3 : (480 * a * b * c).divisors.card = 192 := by
    have hcop : Nat.Coprime (480 * a * b) c :=
      ((hcop480 c hc (by omega)).mul_left cac).mul_left cbc
    rw [hcop.card_divisors_mul, e2, hcard c hc]
  have hcop : Nat.Coprime (480 * a * b * c) d :=
    (((hcop480 d hd (by omega)).mul_left cad).mul_left cbd).mul_left ccd
  rw [hcop.card_divisors_mul, e3, hcard d hd]
