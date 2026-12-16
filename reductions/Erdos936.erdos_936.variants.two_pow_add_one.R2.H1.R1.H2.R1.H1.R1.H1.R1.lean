import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/Erdos936.erdos_936.variants.two_pow_add_one.R2.H1.R1.H2.R1.H1.R1.H1

-- Credit: @TheBeems
/-!
# Noncubes and the double Wieferich restriction

If the cyclotomic value is three times a cube, the associated base
power is two modulo three. Substitution then gives a nonzero solution
of Fermat's equation at exponent three. For every prime `q` in the
parent hypothesis, LTE also gives the double Wieferich congruence.
The common-exponent argument follows the accepted LTE proof at
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos936.erdos_936.variants.two_pow_add_one.R1.H1.lean .
-/

/-!
No integer q congruent to three modulo eight between 3 and 65536
satisfies the double Wieferich congruence to base two. The finite
checks use modular binary exponentiation proved correct below.
-/

namespace OMA.Erdos936Bound

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
      let a := modPow b m f (e / 2)
      if e % 2 = 0 then (a * a) % m else ((a * a) * b) % m

private theorem modPow_correct (b m f e : ℕ) (he : e < 2 ^ f) :
    modPow b m f e = b ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst e
    simp [modPow]
  | succ f ih =>
    have htwo : 2 ^ (f + 1) = 2 * 2 ^ f := pow_succ' 2 f
    have hhalf : e / 2 < 2 ^ f := by omega
    have hexp : b ^ e = (b ^ (e / 2) * b ^ (e / 2)) * b ^ (e % 2) := calc
      b ^ e = b ^ ((e / 2) * 2 + e % 2) := by
        have hindex : e = (e / 2) * 2 + e % 2 := by omega
        exact congrArg (fun n : ℕ => b ^ n) hindex
      _ = _ := by rw [pow_add, pow_mul, pow_two]
    rw [modPow, ih (e / 2) hhalf, hexp]
    by_cases h : e % 2 = 0
    · rw [if_pos h, h, pow_zero, mul_one]
      exact (Nat.mul_mod _ _ _).symm
    · have hodd : e % 2 = 1 := by omega
      rw [if_neg h, hodd, pow_one]
      calc
        _ = (((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m * (b % m)) % m :=
          Nat.mul_mod _ _ _
        _ = ((b ^ (e / 2) * b ^ (e / 2)) % m * (b % m)) % m := by
          rw [← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m]
        _ = _ := (Nat.mul_mod _ _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked_block (c : Fin 16) :
    (List.range 512).all (fun j =>
      let q := 8 * (c.val * 512 + j) + 11
      decide (modPow 2 (q ^ 3) 17 (q - 1) ≠ 1)) = true := by
  fin_cases c <;> decide +kernel

theorem no_double_wieferich (q : ℕ) (hq : 3 < q) (hmax : q ≤ 65536)
    (hclass : q % 8 = 3) : (2 : ℕ) ^ (q - 1) % (q ^ 3) ≠ 1 := by
  let j := (q - 11) / 8
  have hj : q = 8 * j + 11 := by dsimp [j]; omega
  have hjmax : j < 8192 := by omega
  let c : Fin 16 := ⟨j / 512, by omega⟩
  have hidx : 8 * (c.val * 512 + j % 512) + 11 = q := by
    dsimp [c]
    omega
  have hmem : j % 512 ∈ List.range 512 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hcheck := of_decide_eq_true (List.all_eq_true.mp (checked_block c) _ hmem)
  dsimp only at hcheck
  rw [hidx] at hcheck
  rw [modPow_correct 2 (q ^ 3) 17 (q - 1) (by norm_num; omega)] at hcheck
  exact hcheck

end OMA.Erdos936Bound

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H1_R1

private def cyclotomicValue (p : ℕ) : ℕ := 2 ^ (2*p) - 2 ^ p + 1

private theorem no_three_mul_cube {x d : ℕ} (hx : 2 < x) :
    x^2-x+1 ≠ 3*d^3 := by
  intro hd
  have hsq : x ≤ x^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left x (show 1 ≤ x by omega)
  have hbal : x^2+1 = x+3*d^3 := by omega
  have hcast := congrArg (fun a : ℕ => (a : ZMod 3)) hbal
  change ((x^2+1 : ℕ) : ZMod 3) = ((x+3*d^3 : ℕ) : ZMod 3) at hcast
  push_cast at hcast
  have hzero : (3 : ZMod 3) = 0 := by decide
  have hres : (x : ZMod 3)^2+1 = (x : ZMod 3) := by
    simpa only [hzero, zero_mul, add_zero] using hcast
  have htest : ∀ a : ZMod 3, a^2+1 = a → a = 2 := by decide
  have hx2 := htest _ hres
  have hxMod : x%3 = 2 := by
    have h := congrArg ZMod.val hx2
    rw [ZMod.val_natCast] at h
    exact h
  let k := x/3
  have hxk : x = 3*k+2 := by
    have eq := Nat.mod_add_div x 3
    dsimp [k]
    omega
  have hk : k ≠ 0 := by omega
  have hdn : d ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at hbal
    omega
  have hcube : d^3+k^3 = (k+1)^3 := by
    rw [hxk] at hbal
    nlinarith only [hbal]
  exact fermatLastTheoremThree d k (k+1) hdn hk (by omega) hcube

private theorem no_normalized_cube (p : ℕ) (hp : 5 ≤ p) :
    ¬ ∃ d : ℕ, cyclotomicValue p = 3*d^3 := by
  rintro ⟨d,hd⟩
  have hsize : 2 < (2 : ℕ)^p := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ p by omega)
    norm_num at h
    omega
  apply no_three_mul_cube (d:=d) hsize
  rw [← pow_mul, mul_comm p 2]
  exact hd

private theorem cyclotomic_cast (m p : ℕ) :
    (cyclotomicValue p : ZMod m) = ((2 : ZMod m)^p)^2 - (2 : ZMod m)^p + 1 := by
  have hle : (2 : ℕ)^p ≤ 2^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [cyclotomicValue, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  rw [two_mul, pow_add, pow_two]

private theorem phi_zero {m p : ℕ} (h : m ∣ cyclotomicValue p) :
    ((2 : ZMod m)^p)^2 - (2 : ZMod m)^p + 1 = 0 := by
  rw [← cyclotomic_cast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h

private theorem sixth_power {m p : ℕ} (h : m ∣ cyclotomicValue p) :
    (2 : ZMod m)^(6*p) = 1 := by
  have hmul := congrArg (fun a : ZMod m => a*((2 : ZMod m)^p+1)) (phi_zero h)
  change (((2 : ZMod m)^p)^2-(2 : ZMod m)^p+1)*((2 : ZMod m)^p+1) =
    0*((2 : ZMod m)^p+1) at hmul
  have hminus : (2 : ZMod m)^(3*p) = -1 := by
    rw [mul_comm 3 p, pow_mul]
    linear_combination hmul
  rw [show 6*p = (3*p)*2 by omega, pow_mul, hminus] <;> ring

private theorem natural_cast_ne_zero {m a : ℕ} (ha : 0 < a) (hlt : a < m) :
    (a : ZMod m) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hlt) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).1 hz))

private theorem dvd_two_pow_sub_one {m n : ℕ} (h : (2 : ZMod m)^n = 1) :
    m ∣ 2^n-1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).1
  have hpow : 0 < (2 : ℕ)^n := by positivity
  rw [Nat.cast_sub (show 1 ≤ (2 : ℕ)^n by omega), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, h, sub_self]

private theorem wieferich_congruence {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₃ : 3 < q) (hq₈ : q%8 = 3) (hj : 0 < j) (hd : q^j ∣ cyclotomicValue p) :
    (2 : ℕ)^(q-1) % (q^j) = 1 := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hqPow : q ∣ q^j := dvd_pow_self q hj.ne'
  have hqValue : q ∣ cyclotomicValue p := hqPow.trans hd
  have hqNeTwo : q ≠ 2 := by omega
  have hqNotTwo : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hqNeP : q ≠ p := by
    intro he
    subst q
    have hz := phi_zero hqValue
    rw [ZMod.pow_card] at hz
    have hthree : (3 : ZMod p) ≠ 0 := natural_cast_ne_zero (a:=3) (by decide) hq₃
    exact hthree (by linear_combination hz)
  have hqNotSixP : ¬ q ∣ 6*p := by
    intro hh
    rcases hq.dvd_mul.mp hh with h6 | hP
    · have hqle := Nat.le_of_dvd (by decide : 0 < (6 : ℕ)) h6
      omega
    · exact hqNeP (((Nat.dvd_prime hp).1 hP).resolve_left hq.ne_one)
  have hp₆ : 6*p ≠ 0 := by have := hp.pos; omega
  have hpred : q-1 ≠ 0 := by omega
  have h₁ := Nat.one_lt_two_pow hp₆
  have h₂ := Nat.one_lt_two_pow hpred
  have htwo : (2 : ZMod q) ≠ 0 := natural_cast_ne_zero (a:=2) (by decide) (by omega)
  have hfermat := dvd_two_pow_sub_one (ZMod.pow_card_sub_one_eq_one htwo)
  have hcube := dvd_two_pow_sub_one (sixth_power hd)
  have lift (s t : ℕ) (hs : s ≠ 0) (ht : t ≠ 0) (hdiv : q ∣ 2^s-1) :
      padicValNat q (2^(s*t)-1) = padicValNat q (2^s-1) + padicValNat q t := by
    simpa only [← pow_mul, one_pow] using
      padicValNat.pow_sub_pow (hq.odd_of_ne_two hqNeTwo) (Nat.one_lt_two_pow hs) hdiv
        (fun h => hqNotTwo (hq.dvd_of_dvd_pow h)) ht
  have fromFactor := lift (6*p) (q-1) hp₆ hpred (hqPow.trans hcube)
  have fromFermat := lift (q-1) (6*p) hpred hp₆ hfermat
  rw [mul_comm (q-1), padicValNat.eq_zero_of_not_dvd hqNotSixP, add_zero] at fromFermat
  rw [padicValNat.eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-1) (by omega : q-1 < q)), add_zero] at fromFactor
  have hval : padicValNat q (2^(q-1)-1) = padicValNat q (2^(6*p)-1) :=
    fromFermat.symm.trans fromFactor
  have hexp : j ≤ padicValNat q (2^(6*p)-1) :=
    (padicValNat_dvd_iff_le (by omega : (2 : ℕ)^(6*p)-1 ≠ 0)).1 hcube
  have hdivide : q^j ∣ 2^(q-1)-1 :=
    (padicValNat_dvd_iff_le (by omega : (2 : ℕ)^(q-1)-1 ≠ 0)).2 (hval.symm ▸ hexp)
  have hqle : q ≤ q^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (by omega : 1 ≤ j)
  calc
    (2 : ℕ)^(q-1) % q^j = ((2^(q-1)-1)+1) % q^j := congrArg (· % q^j) (by omega)
    _ = (1 % q^j) % q^j := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdivide, zero_add]
    _ = 1 := by simp only [Nat.mod_mod, Nat.mod_eq_of_lt (show 1 < q^j by omega)]

private theorem index_lower_bound {p q j : ℕ} (hq : 65536 < q) (hj : j ≠ 0)
    (hd : q^j ∣ cyclotomicValue p) : 8*j < p := by
  have hle : (2 : ℕ)^p ≤ 2^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hone : 0 < (2 : ℕ)^p := by positivity
  have hpos : 0 < cyclotomicValue p := by unfold cyclotomicValue; omega
  have hub : cyclotomicValue p ≤ 2^(2*p) := by unfold cyclotomicValue; omega
  have hqpow : (2 : ℕ)^(16*j) < q^j := by
    rw [pow_mul, show (2 : ℕ)^16 = 65536 by decide]
    exact Nat.pow_lt_pow_left hq hj
  by_contra! hsmall
  have hpExp : (2 : ℕ)^(2*p) ≤ 2^(16*j) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge ((Nat.le_of_dvd hpos hd).trans (hub.trans hpExp))) hqpow

/-- The prime in the parent hypothesis has valuation exactly three. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p%4 = 1 → 29 ≤ p →
    (¬ ∃ d : ℕ, cyclotomicValue p = 3*d^3) →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ 65536 < q ∧ q%8 = 3 ∧
      q^3 ∣ cyclotomicValue p ∧ (2 : ℕ)^(q-1) % q^3 = 1 ∧ ¬ q^4 ∣ cyclotomicValue p) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ cyclotomicValue p ∧ ¬ t^2 ∣ cyclotomicValue p

/-- The prime in the parent hypothesis lifts to the fourth power. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p%4 = 1 → 37 ≤ p →
    (¬ ∃ d : ℕ, cyclotomicValue p = 3*d^3) →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ 65536 < q ∧ q%8 = 3 ∧
      q^4 ∣ cyclotomicValue p ∧ (2 : ℕ)^(q-1) % q^4 = 1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ cyclotomicValue p ∧ ¬ t^2 ∣ cyclotomicValue p

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hp hp₅ hp₄
  rintro ⟨q,hq,hq₃,hq₈,hcube⟩
  change q^3 ∣ cyclotomicValue p at hcube
  have hmod := wieferich_congruence hp hq hq₃ hq₈ (by decide : 0 < (3 : ℕ)) hcube
  have hqL : 65536 < q := by
    by_contra! hsmall
    exact OMA.Erdos936Bound.no_double_wieferich q hq₃ hsmall hq₈ hmod
  have hnc := no_normalized_cube p hp₅
  by_cases hfour : q^4 ∣ cyclotomicValue p
  · have hmod₄ := wieferich_congruence hp hq hq₃ hq₈ (by decide : 0 < (4 : ℕ)) hfour
    have hlow := index_lower_bound hqL (by decide : (4 : ℕ) ≠ 0) hfour
    have hpL : 37 ≤ p := by
      by_contra! hsmall
      have he : p = 33 := by omega
      exact (by decide : ¬ Nat.Prime 33) (he ▸ hp)
    exact h2 p hp hp₅ hp₄ hpL hnc ⟨q,hq,hq₃,hqL,hq₈,hfour,hmod₄⟩
  · have hlow := index_lower_bound hqL (by decide : (3 : ℕ) ≠ 0) hcube
    have hpL : 29 ≤ p := by
      by_contra! hsmall
      have he : p = 25 := by omega
      exact (by decide : ¬ Nat.Prime 25) (he ▸ hp)
    exact h1 p hp hp₅ hp₄ hpL hnc ⟨q,hq,hq₃,hqL,hq₈,hcube,hmod,hfour⟩

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H1_R1
