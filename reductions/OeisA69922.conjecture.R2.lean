import FormalConjectures.OEIS.«69922»
import Mathlib

-- Reduction OeisA69922.conjecture.R2
-- Credit: @vubui

/-! A short interval can raise the lcm of 1,…,x at a prime or at a higher
prime power. For each exponent k≥2, spacing leaves at most one possible
base: the integer kth root of the right endpoint. Removing those higher
prime-power factors gives an exact integer test for the presence of a prime. -/

namespace OMA.R_OeisA69922_conjecture_R2
open Finset

/-- The initial interval witnesses. -/
def H1 : Prop := ∀ n : ℕ, 0<n → n≤40 → 1 ≤ OeisA69922.a n

/-- Exact short-interval lcm criterion, including any proper prime powers in the interval. -/
def H2 : Prop := ∀ x h : ℕ, h^2≤x → 0<x+h →
  let K := (Icc 2 (Nat.log 2 (x+h))).filter fun k =>
    x < (Nat.nthRoot k (x+h))^k ∧ (Nat.nthRoot k (x+h)).Prime
  (∃ p ∈ Ioc x (x+h), p.Prime) ↔
    Nat.lcmUpto x * (∏ k ∈ K, Nat.nthRoot k (x+h)) < Nat.lcmUpto (x+h)

/-- The outstanding lcm-growth inequality along the self-powers. -/
def H3 : Prop := ∀ n : ℕ, 40<n →
  let x := n^n
  let h := n^2
  let K := (Icc 2 (Nat.log 2 (x+h))).filter fun k =>
    x < (Nat.nthRoot k (x+h))^k ∧ (Nat.nthRoot k (x+h)).Prime
  Nat.lcmUpto x * (∏ k ∈ K, Nat.nthRoot k (x+h)) < Nat.lcmUpto (x+h)

theorem main : H1 → H2 → H3 → type_of% @OeisA69922.conjecture := by
  intro small criterion growth n positive
  by_cases bound : n≤40
  · exact small n positive bound
  have size : (n^2)^2 ≤ n^n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right positive (by omega)
  have hyp : 0<n^n+n^2 := by positivity
  obtain ⟨p,mem,hp⟩ := (criterion (n^n) (n^2) size hyp).mpr (growth n (by omega))
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ioc.mp mem).1.le,
    (mem_Ioc.mp mem).2⟩,hp⟩⟩

end OMA.R_OeisA69922_conjecture_R2
