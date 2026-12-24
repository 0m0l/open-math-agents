import FormalConjectures.Wikipedia.WilsonPrime

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R3 of Wilson primes
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3

open Finset

/-- First-order interpolation at zero and a square-zero element. The scaled
midpoint avoids division by two in the coefficient ring. -/
lemma midpoint {R : Type} [CommRing R] (x : R) (hx : x^2 = 0) (n : ℕ) :
    x*(∏ i ∈ range n, (x-(i+1:R))) = x*((-1)^n*(n.factorial:R)) ∧
    2*(∏ i ∈ range n, (x-2*(i+1:R))) =
      2^n*((∏ i ∈ range n, (x-(i+1:R))) + (-1)^n*(n.factorial:R)) := by
  induction n with
  | zero => simp;ring
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ,Nat.factorial_succ,pow_succ,pow_succ]
    push_cast
    constructor
    · linear_combination
        (∏ i ∈ range n, (x-(i+1:R)))*hx - ((n:R)+1)*ih.1
    · rw [←mul_assoc,ih.2]
      linear_combination -(2:R)^n*ih.1

lemma odd_product (n : ℕ) :
    2^n*n.factorial*(∏ i ∈ range n, (2*i+1)) = (2*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n),←ih,pow_succ,Nat.factorial_succ,prod_range_succ]
    ring

lemma doubled {R : Type} [CommRing R] (n : ℕ) :
    (2:R)^n*(n.factorial:R)*(∏ i ∈ range n, (↑(2*n+1:ℕ)-2*(i+1:R))) =
      ((2*n).factorial:R) := by
  rw [← odd_product n]
  push_cast
  congr 1
  rw [← prod_range_reflect (fun i : ℕ => 2*(i:R)+1) n]
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  ring

lemma upper {R : Type} [CommRing R] (n : ℕ) :
    (n.factorial:R)*(∏ i ∈ range n, (↑(2*n+1:ℕ)-(i+1:R))) = ((2*n).factorial:R) := by
  have h := Nat.factorial_mul_descFactorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega,Nat.descFactorial_eq_prod_range] at h
  rw [← h,Nat.cast_mul,Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

open Finset WilsonPrime

lemma linear_identity {R : Type} [CommRing R] (n : ℕ) (hz : (↑(2*n+1:ℕ):R)^2 = 0) :
    (2-4^n:R)*↑(2*n).factorial = 4^n*((-1)^n*(n.factorial:R)^2) := by
  have h := (midpoint _ hz n).2
  have u := upper (R := R) n
  have d := doubled (R := R) n
  rw [show (4:R)^n = (2^n:R)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num]
  linear_combination
    (2:R)^n*n.factorial*h + ((2:R)^n)^2*u - 2*d

lemma lift (n : ℕ) (hp : (2*n+1).Prime) :
    ((4:ZMod ((2*n+1)^2))^n - 1)^2 = 0 := by
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr ⟨n,rfl⟩)
  rw [Nat.add_sub_cancel, pow_mul,show 2^2=(4:ℕ) by decide] at h
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ 4^n by exact Nat.one_le_pow _ _ (by decide))).mp h.symm
  have t := (ZMod.natCast_eq_zero_iff ((4^n-1)^2) ((2*n+1)^2)).mpr (pow_dvd_pow_of_dvd hd _)
  rw [Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_one,Nat.cast_pow] at t
  norm_num at t
  exact t

lemma half_factorial (n : ℕ) (hp : (2*n+1).Prime) :
    ((2*n).factorial:ZMod ((2*n+1)^2)) = (-1)^n*(4^n*n.factorial)^2 := by
  have hz : (↑(2*n+1:ℕ):ZMod ((2*n+1)^2))^2 = 0 := by
    rw [←Nat.cast_pow,ZMod.natCast_self]
  have h := linear_identity n hz
  have hl := lift n hp
  linear_combination (4:ZMod ((2*n+1)^2))^n*h + ((2*n).factorial:ZMod ((2*n+1)^2))*hl

lemma criterion (n : ℕ) (hp : (2*n+1).Prime) :
    IsWilsonPrime (2*n+1) ↔
      (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2 = (-1)^(n+1) := by
  rw [IsWilsonPrime,and_iff_right hp,Nat.add_sub_cancel,←ZMod.natCast_eq_zero_iff,
    Nat.cast_add,Nat.cast_one,half_factorial n hp,pow_succ _ n]
  have hs : ((-1:ZMod ((2*n+1)^2))^n)^2 = 1 := by
    rw [←pow_mul,mul_comm n 2,pow_mul _ 2 n];simp
  constructor
  · intro h
    linear_combination (-1:ZMod ((2*n+1)^2))^n*h -
      (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2*hs
  · intro h
    rw [h,←mul_assoc,←sq,hs]
    ring

open WilsonPrime

/-- Exclude composite moduli via a half-length factorial. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n.factorial.Coprime ((2*n+1)^2) → (2*n+1).Prime

/-- Square hits for the sequence u(0)=1, u(n+1)=4(n+1)u(n).
No prime filter occurs in this search. -/
def H2 : Prop := ∀ L : ℕ, ∃ n : ℕ, L < n ∧
    (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2 = (-1)^(n+1)

lemma unit_test {n : ℕ}
    (h : (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2 = (-1)^(n+1)) :
    n.factorial.Coprime ((2*n+1)^2) := by
  have u : IsUnit ((4^n*(n.factorial:ZMod ((2*n+1)^2)))^2) := by
    rw [h]
    exact (isUnit_one.neg).pow _
  rw [sq (4^n*(n.factorial:ZMod ((2*n+1)^2)))] at u
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right
    (isUnit_of_mul_isUnit_left u))

theorem necessary (h : type_of% @WilsonPrime.infinitely_many_wilson_primes) : H2 := by
  intro L
  obtain ⟨p,hp,hl⟩ := Set.infinite_iff_exists_gt.mp h (2*L+2)
  change IsWilsonPrime p at hp
  obtain ⟨n,rfl⟩ := hp.1.odd_of_ne_two (by omega)
  exact ⟨n,by omega,(criterion n hp.1).mp hp⟩

theorem main : H1 → H2 → type_of% @WilsonPrime.infinitely_many_wilson_primes := by
  intro h₁ h₂
  apply Set.infinite_iff_exists_gt.mpr
  intro L
  obtain ⟨n,hn,h⟩ := h₂ L
  have hp := h₁ n (by omega) (unit_test h)
  exact ⟨2*n+1,(criterion n hp).mpr h,by omega⟩

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3
