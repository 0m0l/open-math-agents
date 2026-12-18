import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a376337
open Finset

private theorem totient_equation {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 0 < a) (hTerm : IsTerm (2 * p ^ a)) :
    2 * (2 * p ^ a + 1).totient = (p - 1) * p ^ (a - 1) + 2 := by
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hQ : (Nat.totient (2 * p ^ a) : ℚ) + 2 =
      2 * (Nat.totient (2 * p ^ a + 1) : ℚ) := by
    linear_combination 2 * hTerm.2
  have hZ : (2 * p ^ a).totient + 2 = 2 * (2 * p ^ a + 1).totient := by
    exact_mod_cast hQ
  rw [Nat.totient_two_mul_of_odd (hpOdd.pow (n := a)), Nat.totient_prime_pow hp ha] at hZ
  simpa only [mul_comm (p ^ (a - 1)) (p - 1)] using hZ.symm

private theorem squarefree_of_coprime_totient {m : ℕ}
    (hc : m.Coprime m.totient) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hqD : q ∣ m := (dvd_mul_left q q).trans hq2
  have hqMul : q ∣ (q ^ 2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2 - 1 = 1 by decide, pow_one]
    exact dvd_mul_right q (q - 1)
  have hq2' : q ^ 2 ∣ m := by simpa only [pow_two] using hq2
  have hn := hqMul.trans (Nat.totient_dvd_of_dvd hq2')
  have hone : q ∣ 1 := hc ▸ Nat.dvd_gcd hqD hn
  exact hq.ne_one (Nat.dvd_one.mp hone)

private theorem exponent_one_squarefree {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hTerm : IsTerm (2 * p)) : Squarefree (2 * p + 1) := by
  let m := 2 * p + 1
  have h : IsTerm (2 * p ^ 1) := by simpa only [pow_one] using hTerm
  have ht := totient_equation hp hp4 (by decide : 0 < 1) h
  have he : 2 * m.totient = p + 1 := by
    change 2 * (2 * p + 1).totient = p + 1
    simp only [pow_one, show 1 - 1 = 0 by decide, pow_zero, mul_one] at ht
    have := hp.pos
    omega
  have hm : m + 1 = 4 * m.totient := by
    change 2 * p + 1 + 1 = 4 * m.totient
    omega
  apply squarefree_of_coprime_totient
  change m.gcd m.totient = 1
  have hself := Nat.gcd_dvd_left m m.totient
  have hmultiple : m.gcd m.totient ∣ m + 1 := by
    rw [hm]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right m m.totient) 4
  have hone : m.gcd m.totient ∣ 1 := by simpa using Nat.dvd_sub hmultiple hself
  exact Nat.dvd_one.mp hone

private theorem totient_mod_three_squarefree {m : ℕ} (hm : 0 < m)
    (hs : Squarefree m) (h3 : 3 ∣ m) (hf : ¬ 3 ∣ m.totient) :
    (m.totient : ZMod 3) = 2 := by
  have hmem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hm.ne'⟩
  have hphi : m.totient = ∏ q ∈ m.primeFactors, (q - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hm, one_mul]
  have htail : (∏ q ∈ m.primeFactors.erase 3, ((q - 1 : ℕ) : ZMod 3)) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hq0 : q % 3 ≠ 0 := by
      intro he
      exact hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp
        (Nat.dvd_iff_mod_eq_zero.mpr he)).symm
    have hq1 : q % 3 ≠ 1 := by
      intro he
      have hqPhi : q - 1 ∣ m.totient := by
        simpa only [Nat.totient_prime hprime] using
          Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      exact hf ((show 3 ∣ q - 1 from ⟨q / 3, by omega⟩).trans hqPhi)
    have he : (q - 1) % 3 = 1 := by have := hprime.two_le; omega
    rw [← ZMod.natCast_mod (q - 1) 3, he, Nat.cast_one]
  rw [hphi, Nat.cast_prod, ← Finset.mul_prod_erase m.primeFactors
    (fun q => ((q - 1 : ℕ) : ZMod 3)) hmem, htail] <;> norm_num

private theorem cast_totient_equation {p a : ℕ} (hp : p.Prime)
    (h : 2 * (2 * p ^ a + 1).totient = (p - 1) * p ^ (a - 1) + 2) :
    (2 : ZMod 3) * ((2 * p ^ a + 1).totient : ZMod 3) =
      ((p : ZMod 3) - 1) * (p : ZMod 3) ^ (a - 1) + 2 := by
  have he := congrArg (fun x : ℕ => (x : ZMod 3)) h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub hp.pos,
    Nat.cast_one, Nat.cast_pow] using he

private theorem not_squarefree_of_base_one {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (he : 2 * (2 * p ^ a + 1).totient = (p - 1) * p ^ (a - 1) + 2) :
    ¬ Squarefree (2 * p ^ a + 1) := by
  let m := 2 * p ^ a + 1
  have hpZ : (p : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod p 3, hp3, Nat.cast_one]
  have hmZ : (m : ZMod 3) = 0 := by
    dsimp only [m]
    push_cast
    rw [hpZ, one_pow] <;> decide
  have h3m : 3 ∣ m := (ZMod.natCast_eq_zero_iff ..).mp hmZ
  have hmpos : 0 < m := by dsimp [m]; omega
  have hphi : (m.totient : ZMod 3) = 1 := by
    apply mul_left_cancel₀ (a := (2 : ZMod 3)) (by decide)
    simpa [m, hpZ] using cast_totient_equation hp he
  have hn3 : ¬ 3 ∣ m.totient := by
    intro h
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact (by decide : (1 : ZMod 3) ≠ 0) (hphi.symm.trans hzero)
  intro hs
  exact (by decide : (1 : ZMod 3) ≠ 2)
    (hphi.symm.trans (totient_mod_three_squarefree hmpos hs h3m hn3))

private theorem one_mod_three_factor_of_base_two {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (ha : Odd a) (he : 2 * (2 * p ^ a + 1).totient = (p - 1) * p ^ (a - 1) + 2) :
    ∃ q ∈ (2 * p ^ a + 1).primeFactors, q % 3 = 1 := by
  let m := 2 * p ^ a + 1
  have hpZ : (p : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod p 3, hp3] <;> decide
  have hmZ : (m : ZMod 3) = -1 := by
    dsimp only [m]
    push_cast
    rw [hpZ, ha.neg_one_pow] <;> decide
  have hm3 : ¬ 3 ∣ m := by
    intro h
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact (by decide : (-1 : ZMod 3) ≠ 0) (hmZ.symm.trans hzero)
  have hEven : Even (a - 1) := by
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, by omega⟩
  have hphi : (m.totient : ZMod 3) = 0 := by
    have h := cast_totient_equation hp he
    rw [hpZ, hEven.neg_one_pow, show ((-1 : ZMod 3) - 1) * 1 + 2 = 0 by decide] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have hdiv : 3 ∣ m.totient := (ZMod.natCast_eq_zero_iff ..).mp hphi
  have hprod := dvd_mul_of_dvd_left hdiv (∏ q ∈ m.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at hprod
  have hsmall := (Nat.prime_three.dvd_mul.mp hprod).resolve_left hm3
  obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q => q - 1)).mp hsmall
  have hqgt := (Nat.prime_of_mem_primeFactors hq).two_le
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hd
  exact ⟨q, hq, by omega⟩

/-- In the first residue class the exponent is at least three, and the
companion has a repeated prime factor. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → p % 4 = 3 → p % 3 = 1 → Odd a → 3 ≤ a →
    4 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ ((2 * p ^ a + 1).primeFactors.card + 1) ∣ p + 1 →
    ¬ Squarefree (2 * p ^ a + 1) → ¬ IsTerm (2 * p ^ a)

/-- In the other residue class the companion has a prime factor that is one
modulo three. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → p % 4 = 3 → p % 3 = 2 → Odd a →
    4 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ ((2 * p ^ a + 1).primeFactors.card + 1) ∣ p + 1 →
    (∃ q ∈ (2 * p ^ a + 1).primeFactors, q % 3 = 1) → ¬ IsTerm (2 * p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H1_R1.H1 := by
  intro hOne hTwo p a hp hp4 ha hcard hD hTerm
  have haMod := Nat.odd_iff.mp ha
  have he := totient_equation hp hp4 (by omega) hTerm
  have h32 := (Nat.pow_dvd_pow 2
    (show 5 ≤ (2 * p ^ a + 1).primeFactors.card + 1 by omega)).trans hD
  have hpBound := Nat.le_of_dvd (by omega : 0 < p + 1) h32
  norm_num at hpBound
  have hp0 : p % 3 ≠ 0 := by
    intro h
    have hpEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  by_cases hp1 : p % 3 = 1
  · have hn := not_squarefree_of_base_one hp hp1 he
    have ha1 : a ≠ 1 := by
      intro haEq
      subst a
      have hTermOne : IsTerm (2 * p) := by simpa only [pow_one] using hTerm
      have hSquare := exponent_one_squarefree hp hp4 hTermOne
      exact hn (by simpa only [pow_one] using hSquare)
    exact hOne p a hp hp4 hp1 ha (by omega) hcard hD hn hTerm
  · have hp2 : p % 3 = 2 := by omega
    have hfactor := one_mod_three_factor_of_base_two hp hp2 ha he
    exact hTwo p a hp hp4 hp2 ha hcard hD hfactor hTerm

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H1_R1
