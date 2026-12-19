import OMAReductions.R_OeisA243512_conjecture_R2
import Mathlib

-- Reduction OeisA243512.conjecture.R2.H2.R1 of step OeisA243512.conjecture.R2.H2
-- Credit: @EN1AK

/-!
The two final conditions on a witness are consequences of the other data.
If `e = 1`, divisibility of `σ 1 m` by `p` follows from the excluded linear
case.  The bound on `p ^ e` follows by combining `m + 1 ≤ σ 1 m` and
`p ^ e ≤ ∑ j ∈ range (e + 1), p ^ j` with the witness equation, then bounding
both gcd factors.  This leaves the actual construction of a normalized witness
as one step and each of the two derivations as an independent algebraic step.
-/

namespace OMA.R_OeisA243512_conjecture_R2_H2_R1

open Finset OeisA243512
open scoped ArithmeticFunction.sigma

/-- Construct a normalized witness, without the two conditions derived below. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ p e : ℕ, p.Prime → 0 < e → (∑ j ∈ range e, p ^ j) ≠ n) →
    (∀ m p : ℕ, 1 < m → p.Prime → ¬ p ∣ m → ¬ p ∣ σ 1 m →
      n * m.gcd (σ 1 m * (p + 1)) + m * p ≠ σ 1 m * (p + 1)) →
    ∃ m p e : ℕ, 1 < m ∧ p.Prime ∧ ¬ p ∣ m ∧ 0 < e ∧
      (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
      let s := σ 1 m
      let u := ∑ j ∈ range (e + 1), p ^ j
      n * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u

/-- The excluded linear case gives the divisor condition when `e = 1`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ m p : ℕ, 1 < m → p.Prime → ¬ p ∣ m → ¬ p ∣ σ 1 m →
      n * m.gcd (σ 1 m * (p + 1)) + m * p ≠ σ 1 m * (p + 1)) →
    ∀ m p e : ℕ, 1 < m → p.Prime → ¬ p ∣ m → 0 < e →
      (let s := σ 1 m
       let u := ∑ j ∈ range (e + 1), p ^ j
       n * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u) →
      1 < e ∨ p ∣ σ 1 m

/-- Every witness equation implies the stated polynomial bound on `p ^ e`. -/
def H3 : Prop :=
  ∀ n m p e : ℕ, 1 < m → p.Prime → 0 < e →
    (let s := σ 1 m
     let u := ∑ j ∈ range (e + 1), p ^ j
     n * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u) →
    p ^ e ≤ n * m * σ 1 m

theorem main : H1 → H2 → H3 → OMA.R_OeisA243512_conjecture_R2.H2 := by
  intro hcore hlinear hbound n hn hpow hlin
  obtain ⟨m, p, e, hm, hp, hpm, he, hlargest, heq⟩ := hcore n hn hpow hlin
  exact ⟨m, p, e, hm, hp, hpm, he, hlargest,
    hlinear n hlin m p e hm hp hpm he heq,
    hbound n m p e hm hp he heq, heq⟩

end OMA.R_OeisA243512_conjecture_R2_H2_R1
