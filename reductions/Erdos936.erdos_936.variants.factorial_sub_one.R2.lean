import FormalConjectures.ErdosProblems.«936»
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Wilson

/-
For n ≥ 4, n!-1 ≡ 3 mod 4. The two-squares criterion detects a prime
p ≡ 3 mod 4 of odd multiplicity. If n!-1 is powerful, this multiplicity
is at least three. Wilson reflection cuts down the possible pairs (n,p).
The exceptional displacement here is p=n+2, where p always divides n!-1.
At this displacement the cubic obstruction is a Wilson quotient congruence.
The complement calculation adapts the merged LTS Erdos977 factorial R2
lemma complement (lefttosolve2/open-math-agents, 7248a2ed), for the other sign.
No abc input is required for the reduction.
-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R2
open Nat Filter

/-- A Wilson quotient congruence on the exceptional line. -/
def H1 : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → p % 4 = 3 →
    ¬ (p - 1).factorial ≡ p - 1 [MOD p ^ 3]

/-- Exclude odd cubic multiplicities only in the reflected window. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ p d : ℕ, p.Prime → p % 4 = 3 →
    p = n + 1 + d → 2 ≤ d → p ≤ d.factorial + 1 →
    Odd (padicValNat p (n.factorial - 1)) → ¬ p^3 ∣ n.factorial - 1

theorem complement {p : ℕ} (hp : p.Prime) (n d : ℕ) (eq : p=n+1+d) :
    (n.factorial : ZMod p)*((-1:ZMod p)^d*(d.factorial : ZMod p)) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction d generalizing n with
  | zero =>
    have e : p-1=n := by omega
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,e] using ZMod.wilsons_lemma p
  | succ d ih =>
    have old := ih (n+1) (by omega)
    have step : ((n+1 : ℕ) : ZMod p) = -((d+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [←Nat.cast_add,show n+1+(d+1)=p by omega,ZMod.natCast_self]
    rw [Nat.factorial_succ,Nat.cast_mul,step] at old
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    linear_combination old

theorem window {n p d : ℕ} (hp : p.Prime) (dv : p ∣ n.factorial - 1)
    (eq : p = n+1+d) (hd : d ≠ 1) : p ≤ d.factorial + 1 := by
  have cg : 1 ≡ n.factorial [MOD p] := (Nat.modEq_iff_dvd' (factorial_pos _)).mpr dv
  have he := (ZMod.natCast_eq_natCast_iff 1 n.factorial p).mpr cg
  have rel := complement hp n d eq
  rw [← he, Nat.cast_one, one_mul] at rel
  rcases Nat.even_or_odd d with heven | hodd
  · rw [heven.neg_one_pow, one_mul] at rel
    apply Nat.le_of_dvd (Nat.succ_pos _)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, rel, neg_add_cancel]
  · rw [hodd.neg_one_pow, neg_one_mul, neg_inj] at rel
    have lo := Nat.factorial_le (by have := Nat.odd_iff.mp hodd; omega : 2 ≤ d)
    change 2 ≤ d.factorial at lo
    have hc : 1 ≡ d.factorial [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one, rel])
    have := Nat.le_of_dvd (by omega : 0 < d.factorial-1)
      ((Nat.modEq_iff_dvd' (factorial_pos _)).mp hc)
    omega

theorem inert_odd {x : ℕ} (hx : x % 4 = 3) :
    ∃ p ∈ x.primeFactors, p % 4 = 3 ∧ Odd (padicValNat p x) := by
  by_contra! h
  obtain ⟨a,b,he⟩ := Nat.eq_sq_add_sq_iff.mpr fun p hp h3 =>
    Nat.not_odd_iff_even.mp (h p hp h3)
  have sqmod (z : ℕ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]
    have hz := Nat.mod_lt z (by decide : 0 < 4)
    interval_cases z % 4 <;> decide
  rw [he, Nat.add_mod] at hx
  have := sqmod a
  have := sqmod b
  omega

theorem main : H1 → H2 → type_of% @Erdos936.erdos_936.variants.factorial_sub_one := by
  intro wilson other
  obtain ⟨N,hN⟩ := eventually_atTop.mp wilson
  change ∀ᶠ n : ℕ in atTop, ¬ (n.factorial - 1).Powerful
  filter_upwards [other, eventually_ge_atTop N, eventually_ge_atTop 4] with n hn hnN hn4 hpow
  have hf := hn4.trans n.self_le_factorial
  have hm := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide : 0 < 4) hn4)
  obtain ⟨p,hp,h3,ho⟩ := inert_odd (show (n.factorial-1)%4 = 3 by omega)
  have pr := prime_of_mem_primeFactors hp
  have dv := dvd_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨pr⟩
  have hc : n.factorial-1 ≠ 0 := by omega
  have ht := (padicValNat_dvd_iff_le hc).mp (hpow p hp)
  have cube : p^3 ∣ n.factorial-1 := (padicValNat_dvd_iff_le hc).mpr
    (by have := Nat.odd_iff.mp ho; omega)
  have hnp : n < p := by
    by_contra! h
    have fd := Nat.dvd_factorial pr.pos h
    have ho := Nat.dvd_sub fd dv
    rw [Nat.sub_sub_self (show 1 ≤ n.factorial by omega)] at ho
    exact pr.not_dvd_one ho
  let d := p - (n+1)
  have he : p = n+1+d := by dsimp [d]; omega
  by_cases hd : d = 1
  · apply hN p (by omega) pr h3
    rw [show p-1=n+1 by omega, Nat.factorial_succ]
    have cg : 1 ≡ n.factorial [MOD p^3] := (Nat.modEq_iff_dvd' (factorial_pos _)).mpr cube
    simpa using cg.symm.mul_left (n+1)
  · have bound := window pr dv he hd
    have hd2 : 2 ≤ d := by
      by_contra! h
      rw [show d = 0 by omega, Nat.factorial_zero] at bound
      omega
    exact hn p d pr h3 he hd2 bound ho cube

end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R2
