import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1
import Mathlib

-- Credit: @mattdax

/-
# A fixed bound on the number of factors in the parity estimate

Use X=N^5. The bilinear sum V with exponent 3/5 satisfies
T = V + R + o(X), where T is the true weighted twin count.
For a cutoff J just above the square root, Q is a short signed
divisor sum restricted to squarefree shifts. Its model M satisfies
2 M - R = S X + o(X), with S the finite singular product.

Move Q to the precise square root of each shift m=p+2. The two
complementary halves of the divisor sum give half the prime weight
when m is prime and zero when m is composite with μ(m)=-1. The
residual E is taken only over μ(m)=1. The cutoff minFac(m)^K > X
retains just the shifts with all prime factors above X^(1/K).
For fixed K and large X this leaves at most K prime factors.

H1 concerns distribution, H2 is arithmetic, and H3 moves the cutoff
and controls the contribution from small factors. H4 is the open
one-sided estimate. Its gap δ must be uniform in K, even though
the threshold on N may depend on K.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1_H3_R1
open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-- One-sided comparisons with the models for two short divisor sums. -/
def H1 : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let J := ⌈4 * Real.sqrt X * Real.log (2*X:ℕ)^b⌉₊
    let L := ⌈Real.log X ^ 14⌉₊
    let B := ⌊(X:ℝ)^(3/5:ℝ)⌋₊
    let P := (Ioc X (2*X)).filter Nat.Prime
    let T := ∑ p ∈ P with (p+2).Prime, Real.log p * Real.log (p+2:ℕ)
    let V := ∑ k ∈ Ioc 1 B, Real.log k *
      ∑ d ∈ Ioc 0 (2*X+2) with X+2 < d*k ∧ d*k ≤ 2*X+2 ∧ (d*k-2).Prime,
        (μ d:ℝ) * Real.log (d*k-2:ℕ)
    let R := ∑ n ∈ Ioc X (2*X),
      ∑ d ∈ (Icc 1 ((n+1)/B)).filter (fun d => Odd d),
        (μ d:ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
    let Q := ∑ p ∈ P, Real.log p * ((μ (p+2):ℝ)^2 *
      ∑ d ∈ (p+2).divisors with d*J < p+2,
        (μ d:ℝ) * (Real.log (p+2:ℕ) - Real.log J - Real.log d))
    let M := ∑ n ∈ Ioc X (2*X),
      ∑ r ∈ (Icc 1 L).filter (fun r => Odd r ∧ Squarefree r),
        (μ r:ℝ) * (∑ d ∈ (Icc 1 ((n+1)/J)).filter (fun d => Odd d),
          ((μ d:ℝ) * ((r*r).gcd d).totient / d.totient) *
            (Real.log (n+2:ℕ) - Real.log J - Real.log d)) / (r*r).totient
    T ≤ V + R + ε*X ∧ M ≤ Q + ε*X

/-- The arithmetic main term from all integers. -/
def H2 : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let J := ⌈4 * Real.sqrt X * Real.log (2*X:ℕ)^b⌉₊
    let L := ⌈Real.log X ^ 14⌉₊
    let B := ⌊(X:ℝ)^(3/5:ℝ)⌋₊
    let R := ∑ n ∈ Ioc X (2*X),
      ∑ d ∈ (Icc 1 ((n+1)/B)).filter (fun d => Odd d),
        (μ d:ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
    let M := ∑ n ∈ Ioc X (2*X),
      ∑ r ∈ (Icc 1 L).filter (fun r => Odd r ∧ Squarefree r),
        (μ r:ℝ) * (∑ d ∈ (Icc 1 ((n+1)/J)).filter (fun d => Odd d),
          ((μ d:ℝ) * ((r*r).gcd d).totient / d.totient) *
            (Real.log (n+2:ℕ) - Real.log J - Real.log d)) / (r*r).totient
    let S := ∏ q ∈ N.primesBelow,
      (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
    (S-ε)*X ≤ 2*M - R

/-- Reflection at the center, with a uniform bound for discarded shifts. -/
def H3 : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let J := ⌈4 * Real.sqrt X * Real.log (2*X:ℕ)^b⌉₊
    let P := (Ioc X (2*X)).filter Nat.Prime
    let T := ∑ p ∈ P with (p+2).Prime, Real.log p * Real.log (p+2:ℕ)
    let Q := ∑ p ∈ P, Real.log p * ((μ (p+2):ℝ)^2 *
      ∑ d ∈ (p+2).divisors with d*J < p+2,
        (μ d:ℝ) * (Real.log (p+2:ℕ) - Real.log J - Real.log d))
    let E := ∑ p ∈ (P.filter fun p => μ (p+2) = 1) with X < (p+2).minFac^K,
      Real.log p * ∑ d ∈ (p+2).divisors, (μ d:ℝ) *
        max (Real.log (p+2:ℕ)/2 - Real.log d) 0
    |Q - T/2 - E| ≤ ε*X

/-- Only squarefree composites with an even number of factors, all large. -/
def H4 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let P := (Ioc X (2*X)).filter Nat.Prime
    let S := ∏ q ∈ N.primesBelow,
      (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
    let E := ∑ p ∈ (P.filter fun p => μ (p+2) = 1) with X < (p+2).minFac^K,
      Real.log p * ∑ d ∈ (p+2).divisors, (μ d:ℝ) *
        max (Real.log (p+2:ℕ)/2 - Real.log d) 0
    E ≤ (S-δ)*X

lemma comparison {X S T V R Q M E δ : ℝ}
    (h₁ : T ≤ V + R + (δ/6)*X) (h₂ : M ≤ Q + (δ/6)*X)
    (h₃ : (S-δ/6)*X ≤ 2*M-R) (h₄ : |Q-T/2-E| ≤ (δ/6)*X)
    (h₅ : E ≤ (S-δ)*X) : (δ-S)*X ≤ V := by
  linarith only [h₁,h₂,h₃,(abs_le.mp h₄).2,h₅]

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1.H3 := by
  rintro ⟨b,hb,h₁⟩ h₂ h₃ ⟨δ,hδ,h₄⟩
  obtain ⟨K,hK,h₃'⟩ := (h₄.and_eventually (h₃ b hb (δ/6) (by positivity))).exists
  refine ⟨3/5,δ,by norm_num,by norm_num,hδ,?_⟩
  filter_upwards [h₁ (δ/6) (by positivity),h₂ b hb (δ/6) (by positivity),h₃',hK]
    with N ha hc hd he
  let X := N^5
  let J := ⌈4 * Real.sqrt X * Real.log (2*X:ℕ)^b⌉₊
  let L := ⌈Real.log X ^ 14⌉₊
  let B := ⌊(X:ℝ)^(3/5:ℝ)⌋₊
  let P := (Ioc X (2*X)).filter Nat.Prime
  let T := ∑ p ∈ P with (p+2).Prime, Real.log p * Real.log (p+2:ℕ)
  let V := ∑ k ∈ Ioc 1 B, Real.log k *
    ∑ d ∈ Ioc 0 (2*X+2) with X+2 < d*k ∧ d*k ≤ 2*X+2 ∧ (d*k-2).Prime,
      (μ d:ℝ) * Real.log (d*k-2:ℕ)
  let R := ∑ n ∈ Ioc X (2*X),
    ∑ d ∈ (Icc 1 ((n+1)/B)).filter (fun d => Odd d),
      (μ d:ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
  let Q := ∑ p ∈ P, Real.log p * ((μ (p+2):ℝ)^2 *
    ∑ d ∈ (p+2).divisors with d*J < p+2,
      (μ d:ℝ) * (Real.log (p+2:ℕ) - Real.log J - Real.log d))
  let M := ∑ n ∈ Ioc X (2*X),
    ∑ r ∈ (Icc 1 L).filter (fun r => Odd r ∧ Squarefree r),
      (μ r:ℝ) * (∑ d ∈ (Icc 1 ((n+1)/J)).filter (fun d => Odd d),
        ((μ d:ℝ) * ((r*r).gcd d).totient / d.totient) *
          (Real.log (n+2:ℕ) - Real.log J - Real.log d)) / (r*r).totient
  let S := ∏ q ∈ N.primesBelow,
    (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
  let E := ∑ p ∈ (P.filter fun p => μ (p+2) = 1) with X < (p+2).minFac^K,
    Real.log p * ∑ d ∈ (p+2).divisors, (μ d:ℝ) *
      max (Real.log (p+2:ℕ)/2 - Real.log d) 0
  exact comparison (X:=X) (S:=S) (T:=T) (V:=V) (R:=R) (Q:=Q) (M:=M) (E:=E) (δ:=δ)
    ha.1 ha.2 hc hd he

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1_H3_R1
