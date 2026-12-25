import OMAReductions.R_OeisA245212_conjecture_R2
import Mathlib

/-!
# Two simultaneous divisibility tests for the odd core

Write B for the deficit of the divisor sum from m times the divisor
count and C for the weighted proper divisor sum. With P = 2^(a+1),
the balance forces B = a*C + u, where P*u = B+C and
(P-1)*u = (a+1)*C. Thus two coprime moduli screen a candidate
before the final quotient comparison. No divisor sum at 2^a*m
is needed in the second step.
-/

namespace OMA.R_OeisA245212_conjecture_R2_H2_R3
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Separate the dyadic factor by multiplicativity, without any height bounds. -/
def H1 : Prop := ∀ a m : ℕ, Odd m → 1 < m →
    OeisA245212.a (2^a*m) = (σ 1 (2^a*m) : ℤ) →
    let B := m * σ 0 m - σ 1 m
    let C := ∑ d ∈ m.properDivisors, d * d.divisors.card
    let P : ℕ := 2^(a+1)
    B + C + P * (a*C) = P * B

/-- Only odd cores surviving both divisibility tests need a quotient check. -/
def H2 : Prop := ∀ t : ℕ, ∀ a < t*(2*Nat.log 2 (8*t^3)+2),
    ∀ m ≤ ((2^(a+1)-1)*(a+2)*t^2)^(t-1), Odd m → 1 < m → m.divisors.card = t →
    let B := m * σ 0 m - σ 1 m
    let C := ∑ d ∈ m.properDivisors, d * d.divisors.card
    let P : ℕ := 2^(a+1)
    P ∣ B+C → P-1 ∣ (a+1)*C → B ≠ a*C + (B+C)/P

lemma sharedQuotient (a B C P : ℕ) (hp : 0 < P)
    (h : B+C + P*(a*C) = P*B) :
    P ∣ B+C ∧ P-1 ∣ (a+1)*C ∧ B = a*C + (B+C)/P := by
  have hab : a*C ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact le_trans (Nat.le_add_left _ _) h.le
  let u := B - a*C
  have hu : u + a*C = B := Nat.sub_add_cancel hab
  have hpu : B+C = P*u := by
    suffices B+C + P*(a*C) = P*u + P*(a*C) from Nat.add_right_cancel this
    rw [h, ← Nat.mul_add, hu]
  have hv : (a+1)*C = (P-1)*u := by
    rw [Nat.sub_mul, one_mul, ← hpu, Nat.add_mul, one_mul]
    omega
  refine ⟨⟨u, hpu⟩, ⟨u, hv⟩, ?_⟩
  rw [hpu, Nat.mul_div_cancel_left _ hp, Nat.add_comm (a*C) u]
  exact hu.symm

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2.H2 := by
  intro balance screen t a ha m hm hodd hgt hcount he
  have h := balance a m hodd hgt he
  obtain ⟨hd, hd', heq⟩ := sharedQuotient a (m * σ 0 m - σ 1 m)
    (∑ d ∈ m.properDivisors, d * d.divisors.card) (2^(a+1)) (by positivity) h
  exact screen t a ha m hm hodd hgt hcount hd hd' heq

end OMA.R_OeisA245212_conjecture_R2_H2_R3
