import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1
import Mathlib

/-!
Sun's primitive roots among products of consecutive integers (OEIS A241492,
https://oeis.org/A241492, https://arxiv.org/abs/1405.0290). The parent H3
concerns an odd prime with multiplicity at least two in p-1.

For arbitrary exponents a,b suppose every k(k+1), 1 ≤ k ≤ 152, has either
a-th or b-th power 1. Then one of the two exponents works simultaneously
for all 19-smooth positive integers. At the step adjoining r we use products
k(k+1) divisible by r exactly once with all other prime factors smaller.
Their valuation vectors form a unimodular matrix. If the old exponent fails
on r, each product must pass the other test. The integer inverse gives
multiplicative identities recovering all primes so far for this other test.
The proof checks these identities by natural number arithmetic.

For smaller moduli we verify all p = 1 + 2 q² m in (1000, 23256] with
q odd and at least 3, even without assuming primality in the finite table.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1

theorem combine {p t x y : ℕ} (a : (x : ZMod p)^t=1) (b : (y : ZMod p)^t=1) :
    ((↑(x*y) : ZMod p)^t)=1 := by
  rw [Nat.cast_mul,mul_pow,a,b,one_mul]

theorem repeatPow {p t x : ℕ} (n : ℕ) (a : (x : ZMod p)^t=1) :
    (↑(x^n) : ZMod p)^t=1 := by
  rw [Nat.cast_pow,← pow_mul,mul_comm n t,pow_mul,a,one_pow]

theorem removeFactor {p t x z : ℕ} (y : ℕ) (a : (x : ZMod p)^t=1)
    (b : (↑z : ZMod p)^t=1) (eq : x*y=z) : (y : ZMod p)^t=1 := by
  rw [← eq,Nat.cast_mul,mul_pow,a,one_mul] at b
  exact b

theorem raise3 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1) := by
    have x2 := prev
    by_cases test : (↑(3 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,test⟩
    right
    have v2 : (↑(6 : ℕ) : ZMod p)^j=1 :=
      (get 2 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 3 x2 h (by decide))
    have v3 : (↑(12 : ℕ) : ZMod p)^j=1 :=
      (get 3 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 3 (repeatPow 2 x2) h (by decide))
    exact ⟨
      removeFactor 2 v2
        v3 (by decide),
      removeFactor 3 v3
        (repeatPow 2 v2) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise5 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3⟩ := prev
    by_cases test : (↑(5 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,test⟩
    right
    have v4 : (↑(20 : ℕ) : ZMod p)^j=1 :=
      (get 4 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 5 (repeatPow 2 x2) h (by decide))
    have v5 : (↑(30 : ℕ) : ZMod p)^j=1 :=
      (get 5 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 5 (combine x2 x3) h (by decide))
    have v9 : (↑(90 : ℕ) : ZMod p)^j=1 :=
      (get 9 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 5 (combine x2 (repeatPow 2 x3)) h (by decide))
    exact ⟨
      removeFactor 2 (repeatPow 2 v5)
        (combine v4 v9) (by decide),
      removeFactor 3 v5
        v9 (by decide),
      removeFactor 5 (combine v4 (repeatPow 2 v9))
        (repeatPow 4 v5) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise7 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1 ∧ (↑(7 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3,x5⟩ := prev
    by_cases test : (↑(7 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,x5,test⟩
    right
    have v6 : (↑(42 : ℕ) : ZMod p)^j=1 :=
      (get 6 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 7 (combine x2 x3) h (by decide))
    have v7 : (↑(56 : ℕ) : ZMod p)^j=1 :=
      (get 7 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 7 (repeatPow 3 x2) h (by decide))
    have v14 : (↑(210 : ℕ) : ZMod p)^j=1 :=
      (get 14 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 7 (combine (combine x2 x3) x5) h (by decide))
    have v20 : (↑(420 : ℕ) : ZMod p)^j=1 :=
      (get 20 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 7 (combine (combine (repeatPow 2 x2) x3) x5) h (by decide))
    exact ⟨
      removeFactor 2 v14
        v20 (by decide),
      removeFactor 3 (combine v7 (repeatPow 2 v14))
        (combine v6 (repeatPow 2 v20)) (by decide),
      removeFactor 5 v6
        v14 (by decide),
      removeFactor 7 (repeatPow 3 v20)
        (combine v7 (repeatPow 3 v14)) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise11 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1 ∧ (↑(7 : ℕ) : ZMod p)^j=1 ∧ (↑(11 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3,x5,x7⟩ := prev
    by_cases test : (↑(11 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,x5,x7,test⟩
    right
    have v10 : (↑(110 : ℕ) : ZMod p)^j=1 :=
      (get 10 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 11 (combine x2 x5) h (by decide))
    have v11 : (↑(132 : ℕ) : ZMod p)^j=1 :=
      (get 11 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 11 (combine (repeatPow 2 x2) x3) h (by decide))
    have v21 : (↑(462 : ℕ) : ZMod p)^j=1 :=
      (get 21 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 11 (combine (combine x2 x3) x7) h (by decide))
    have v44 : (↑(1980 : ℕ) : ZMod p)^j=1 :=
      (get 44 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 11 (combine (combine (repeatPow 2 x2) (repeatPow 2 x3)) x5) h (by decide))
    have v98 : (↑(9702 : ℕ) : ZMod p)^j=1 :=
      (get 98 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 11 (combine (combine x2 (repeatPow 2 x3)) (repeatPow 2 x7)) h (by decide))
    exact ⟨
      removeFactor 2 (combine (repeatPow 4 v21) v44)
        (combine (combine v10 (repeatPow 2 v11)) (repeatPow 2 v98)) (by decide),
      removeFactor 3 (combine (combine v10 v11) v98)
        (combine (repeatPow 2 v21) v44) (by decide),
      removeFactor 5 (repeatPow 2 v21)
        (combine v10 v98) (by decide),
      removeFactor 7 (combine (repeatPow 3 v21) v44)
        (combine (combine v10 v11) (repeatPow 2 v98)) (by decide),
      removeFactor 11 (combine (combine v10 (repeatPow 2 v11)) (repeatPow 3 v98))
        (combine (repeatPow 6 v21) v44) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise13 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1 ∧ (↑(13 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1 ∧ (↑(7 : ℕ) : ZMod p)^j=1 ∧ (↑(11 : ℕ) : ZMod p)^j=1 ∧ (↑(13 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3,x5,x7,x11⟩ := prev
    by_cases test : (↑(13 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,x5,x7,x11,test⟩
    right
    have v13 : (↑(182 : ℕ) : ZMod p)^j=1 :=
      (get 13 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine x2 x7) h (by decide))
    have v25 : (↑(650 : ℕ) : ZMod p)^j=1 :=
      (get 25 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine x2 (repeatPow 2 x5)) h (by decide))
    have v26 : (↑(702 : ℕ) : ZMod p)^j=1 :=
      (get 26 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine x2 (repeatPow 3 x3)) h (by decide))
    have v39 : (↑(1560 : ℕ) : ZMod p)^j=1 :=
      (get 39 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine (combine (repeatPow 3 x2) x3) x5) h (by decide))
    have v64 : (↑(4160 : ℕ) : ZMod p)^j=1 :=
      (get 64 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine (repeatPow 6 x2) x5) h (by decide))
    have v65 : (↑(4290 : ℕ) : ZMod p)^j=1 :=
      (get 65 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 13 (combine (combine (combine x2 x3) x5) x11) h (by decide))
    exact ⟨
      removeFactor 2 (combine (combine v25 v26) v64)
        (repeatPow 3 v39) (by decide),
      removeFactor 3 (combine (combine (repeatPow 3 v25) (repeatPow 3 v26)) (repeatPow 4 v64))
        (repeatPow 10 v39) (by decide),
      removeFactor 5 (combine (combine (repeatPow 4 v25) (repeatPow 5 v26)) (repeatPow 6 v64))
        (repeatPow 15 v39) (by decide),
      removeFactor 7 (combine (combine (repeatPow 9 v25) (repeatPow 10 v26)) (repeatPow 12 v64))
        (combine v13 (repeatPow 30 v39)) (by decide),
      removeFactor 11 (combine (combine (repeatPow 2 v25) (repeatPow 2 v26)) (repeatPow 2 v64))
        (combine (repeatPow 5 v39) v65) (by decide),
      removeFactor 13 (repeatPow 33 v39)
        (combine (combine (repeatPow 10 v25) (repeatPow 11 v26)) (repeatPow 13 v64)) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise17 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1 ∧ (↑(17 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1 ∧ (↑(17 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1 ∧ (↑(13 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1 ∧ (↑(13 : ℕ) : ZMod p)^i=1 ∧ (↑(17 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1 ∧ (↑(7 : ℕ) : ZMod p)^j=1 ∧ (↑(11 : ℕ) : ZMod p)^j=1 ∧ (↑(13 : ℕ) : ZMod p)^j=1 ∧ (↑(17 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3,x5,x7,x11,x13⟩ := prev
    by_cases test : (↑(17 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,x5,x7,x11,x13,test⟩
    right
    have v16 : (↑(272 : ℕ) : ZMod p)^j=1 :=
      (get 16 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (repeatPow 4 x2) h (by decide))
    have v33 : (↑(1122 : ℕ) : ZMod p)^j=1 :=
      (get 33 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine x2 x3) x11) h (by decide))
    have v34 : (↑(1190 : ℕ) : ZMod p)^j=1 :=
      (get 34 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine x2 x5) x7) h (by decide))
    have v51 : (↑(2652 : ℕ) : ZMod p)^j=1 :=
      (get 51 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine (repeatPow 2 x2) x3) x13) h (by decide))
    have v84 : (↑(7140 : ℕ) : ZMod p)^j=1 :=
      (get 84 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine (combine (repeatPow 2 x2) x3) x5) x7) h (by decide))
    have v119 : (↑(14280 : ℕ) : ZMod p)^j=1 :=
      (get 119 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine (combine (repeatPow 3 x2) x3) x5) x7) h (by decide))
    have v135 : (↑(18360 : ℕ) : ZMod p)^j=1 :=
      (get 135 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 17 (combine (combine (repeatPow 3 x2) (repeatPow 3 x3)) x5) h (by decide))
    exact ⟨
      removeFactor 2 v84
        v119 (by decide),
      removeFactor 3 (combine v34 v119)
        (repeatPow 2 v84) (by decide),
      removeFactor 5 (combine v16 (repeatPow 7 v84))
        (combine (combine (repeatPow 3 v34) (repeatPow 4 v119)) v135) (by decide),
      removeFactor 7 (combine (combine (repeatPow 2 v34) v119) v135)
        (repeatPow 4 v84) (by decide),
      removeFactor 11 (combine v16 (repeatPow 5 v84))
        (combine (combine v33 v34) (repeatPow 4 v119)) (by decide),
      removeFactor 13 (combine v16 (repeatPow 4 v84))
        (combine (combine v34 v51) (repeatPow 3 v119)) (by decide),
      removeFactor 17 (repeatPow 4 v119)
        (combine v16 (repeatPow 4 v84)) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem raise19 {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1)
    (prior : ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1 ∧ (↑(17 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1 ∧ (↑(17 : ℕ) : ZMod p)^b=1)) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1 ∧ (↑(17 : ℕ) : ZMod p)^a=1 ∧ (↑(19 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1 ∧ (↑(17 : ℕ) : ZMod p)^b=1 ∧ (↑(19 : ℕ) : ZMod p)^b=1) := by
  have step (i j : ℕ) (get : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^i=1 ∨ (↑(k*(k+1)) : ZMod p)^j=1)
      (prev : ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1 ∧ (↑(13 : ℕ) : ZMod p)^i=1 ∧ (↑(17 : ℕ) : ZMod p)^i=1)) :
      ((↑(2 : ℕ) : ZMod p)^i=1 ∧ (↑(3 : ℕ) : ZMod p)^i=1 ∧ (↑(5 : ℕ) : ZMod p)^i=1 ∧ (↑(7 : ℕ) : ZMod p)^i=1 ∧ (↑(11 : ℕ) : ZMod p)^i=1 ∧ (↑(13 : ℕ) : ZMod p)^i=1 ∧ (↑(17 : ℕ) : ZMod p)^i=1 ∧ (↑(19 : ℕ) : ZMod p)^i=1) ∨
        ((↑(2 : ℕ) : ZMod p)^j=1 ∧ (↑(3 : ℕ) : ZMod p)^j=1 ∧ (↑(5 : ℕ) : ZMod p)^j=1 ∧ (↑(7 : ℕ) : ZMod p)^j=1 ∧ (↑(11 : ℕ) : ZMod p)^j=1 ∧ (↑(13 : ℕ) : ZMod p)^j=1 ∧ (↑(17 : ℕ) : ZMod p)^j=1 ∧ (↑(19 : ℕ) : ZMod p)^j=1) := by
    obtain ⟨x2,x3,x5,x7,x11,x13,x17⟩ := prev
    by_cases test : (↑(19 : ℕ) : ZMod p)^i=1
    · exact .inl ⟨x2,x3,x5,x7,x11,x13,x17,test⟩
    right
    have v18 : (↑(342 : ℕ) : ZMod p)^j=1 :=
      (get 18 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine x2 (repeatPow 2 x3)) h (by decide))
    have v19 : (↑(380 : ℕ) : ZMod p)^j=1 :=
      (get 19 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (repeatPow 2 x2) x5) h (by decide))
    have v38 : (↑(1482 : ℕ) : ZMod p)^j=1 :=
      (get 38 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine x2 x3) x13) h (by decide))
    have v56 : (↑(3192 : ℕ) : ZMod p)^j=1 :=
      (get 56 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine (repeatPow 3 x2) x3) x7) h (by decide))
    have v75 : (↑(5700 : ℕ) : ZMod p)^j=1 :=
      (get 75 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine (repeatPow 2 x2) x3) (repeatPow 2 x5)) h (by decide))
    have v76 : (↑(5852 : ℕ) : ZMod p)^j=1 :=
      (get 76 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine (repeatPow 2 x2) x7) x11) h (by decide))
    have v132 : (↑(17556 : ℕ) : ZMod p)^j=1 :=
      (get 132 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine (combine (repeatPow 2 x2) x3) x7) x11) h (by decide))
    have v152 : (↑(23256 : ℕ) : ZMod p)^j=1 :=
      (get 152 (by decide) (by decide)).resolve_left fun h =>
        test (removeFactor 19 (combine (combine (repeatPow 3 x2) (repeatPow 2 x3)) x17) h (by decide))
    exact ⟨
      removeFactor 2 (combine (combine v18 v75) (repeatPow 3 v76))
        (combine (repeatPow 2 v19) (repeatPow 3 v132)) (by decide),
      removeFactor 3 v76
        v132 (by decide),
      removeFactor 5 (combine v19 v132)
        (combine v75 v76) (by decide),
      removeFactor 7 (combine (repeatPow 4 v19) (repeatPow 5 v132))
        (combine (combine (combine v18 v56) (repeatPow 2 v75)) (repeatPow 5 v76)) (by decide),
      removeFactor 11 (combine (combine (combine v18 v56) v75) (repeatPow 3 v76))
        (combine (repeatPow 2 v19) (repeatPow 4 v132)) (by decide),
      removeFactor 13 (combine v18 v76)
        (combine v38 v132) (by decide),
      removeFactor 17 (combine (repeatPow 4 v19) (repeatPow 6 v132))
        (combine (combine (combine v18 (repeatPow 2 v75)) (repeatPow 6 v76)) v152) (by decide),
      removeFactor 19 (combine (repeatPow 2 v19) (repeatPow 5 v132))
        (combine (combine (repeatPow 2 v18) v75) (repeatPow 5 v76)) (by decide)⟩

  rcases prior with ha|hb
  · exact step a b cover ha
  · exact (step b a (fun k pos bound => (cover k pos bound).symm) hb).symm

theorem dichotomy {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) :
    ((↑(2 : ℕ) : ZMod p)^a=1 ∧ (↑(3 : ℕ) : ZMod p)^a=1 ∧ (↑(5 : ℕ) : ZMod p)^a=1 ∧ (↑(7 : ℕ) : ZMod p)^a=1 ∧ (↑(11 : ℕ) : ZMod p)^a=1 ∧ (↑(13 : ℕ) : ZMod p)^a=1 ∧ (↑(17 : ℕ) : ZMod p)^a=1 ∧ (↑(19 : ℕ) : ZMod p)^a=1) ∨
      ((↑(2 : ℕ) : ZMod p)^b=1 ∧ (↑(3 : ℕ) : ZMod p)^b=1 ∧ (↑(5 : ℕ) : ZMod p)^b=1 ∧ (↑(7 : ℕ) : ZMod p)^b=1 ∧ (↑(11 : ℕ) : ZMod p)^b=1 ∧ (↑(13 : ℕ) : ZMod p)^b=1 ∧ (↑(17 : ℕ) : ZMod p)^b=1 ∧ (↑(19 : ℕ) : ZMod p)^b=1) := by
  apply raise19 cover
  apply raise17 cover
  apply raise13 cover
  apply raise11 cover
  apply raise7 cover
  apply raise5 cover
  apply raise3 cover
  exact cover 1 (by decide) (by decide)


set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem table :
    ∀ i : Fin 53, let q := 2*i.val+3
    ∀ m : Fin (23256/(2*q^2)+1), let p := 1 + 2*q^2*m.val
    1000 < p → ∃ k : Fin 31,
      let x := (k.val+1)*(k.val+2)
      x^((p-1)/2) % p ≠ 1 ∧ x^((p-1)/q) % p ≠ 1 := by
  decide +kernel

theorem small (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (big : 1000 < p)
    (smallp : p ≤ 23256) (h : 2 < q) (dv : q^2 ∣ p-1) :
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1 := by
  have eqp : 1+(p-1)=p := by omega
  have ho := hq.odd_of_ne_two (by omega)
  have hp2 := hp.odd_of_ne_two (by omega)
  have co : Nat.Coprime 2 (q^2) := (Nat.coprime_two_left.mpr ho).pow_right 2
  obtain ⟨m, hm⟩ := co.mul_dvd_of_dvd_of_dvd (show 2 ∣ p-1 by
    rw [Nat.odd_iff] at hp2
    omega) dv
  have lim : 2*q^2 ≤ p-1 := Nat.le_of_dvd (by omega) ⟨m,hm⟩
  have qlim : q < 108 := by nlinarith [show p-1 ≤ 23255 by omega]
  have mlim : m ≤ 23256/(2*q^2) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,← hm]
    omega
  obtain ⟨i,hi⟩ := ho
  let u : Fin 53 := ⟨i-1, by omega⟩
  have eq : 2*u.val+3=q := by simp [u];omega
  have tab := table u
  dsimp only at tab
  rw [eq] at tab
  have yy := tab ⟨m,by omega⟩
  dsimp only at yy
  rw [← hm,eqp] at yy
  obtain ⟨k,hk⟩ := yy big
  refine ⟨k.val+1,by omega,?_,?_,?_⟩
  · have := k.isLt
    nlinarith
  · rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod _),Ne,ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (show 1<p by omega)]
    exact hk.1
  · rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod _),Ne,ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (show 1<p by omega)]
    exact hk.2

theorem smoothPowers {p t : ℕ} (hs : ((↑(2 : ℕ) : ZMod p)^t=1 ∧ (↑(3 : ℕ) : ZMod p)^t=1 ∧ (↑(5 : ℕ) : ZMod p)^t=1 ∧ (↑(7 : ℕ) : ZMod p)^t=1 ∧ (↑(11 : ℕ) : ZMod p)^t=1 ∧ (↑(13 : ℕ) : ZMod p)^t=1 ∧ (↑(17 : ℕ) : ZMod p)^t=1 ∧ (↑(19 : ℕ) : ZMod p)^t=1)) :
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^t = 1) := by
  obtain ⟨h2,h3,h5,h7,h11,h13,h17,h19⟩ := hs
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro pos fac
    by_cases unit : x=1
    · simp [unit]
    obtain ⟨r,hr,div⟩ := Nat.exists_prime_and_dvd unit
    have le := fac r hr div
    have test : (r : ZMod p)^t=1 := by
      interval_cases r <;> norm_num at hr
      all_goals first | exact h2 | exact h3 | exact h5 | exact h7 | exact h11 | exact h13 | exact h17 | exact h19
    obtain ⟨z,rfl⟩ := div
    have zp : 0 < z := Nat.pos_of_ne_zero fun hz => by simp [hz] at pos
    have lt : z < r*z := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt zp
    exact combine test (ih z lt zp fun s pr dv => fac s pr (dvd_mul_of_dvd_right dv r))

theorem smoothDichotomy {p a b : ℕ} (cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) :
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^a = 1) ∨
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^b = 1) := by
  exact (dichotomy cover).imp smoothPowers smoothPowers

def H1 : Prop :=
  ∀ p q : ℕ, 23256 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^((p-1)/2) = 1) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

def H2 : Prop :=
  ∀ p q : ℕ, 23256 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^((p-1)/q) = 1) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H1_R1.H3 := by
  intro left right p q big hp hq odd dv factors
  by_cases low : p ≤ 23256
  · exact small p q hp hq big low odd dv
  have large : 23256 < p := by omega
  by_contra miss
  have cover : ∀ k : ℕ, 0 < k → k ≤ 152 →
      (↑(k*(k+1)) : ZMod p)^((p-1)/2)=1 ∨ (↑(k*(k+1)) : ZMod p)^((p-1)/q)=1 := by
    intro k pos le
    by_contra! both
    exact miss ⟨k,pos,by nlinarith,both⟩
  rcases smoothDichotomy cover with ha | hb
  · exact miss (left p q large hp hq odd dv factors ha)
  · exact miss (right p q large hp hq odd dv factors hb)

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1
