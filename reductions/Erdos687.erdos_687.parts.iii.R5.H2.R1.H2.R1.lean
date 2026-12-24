import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1
import Mathlib

/-!
# A diagonal empty-interval frequency criterion for the primorial sieve

Write E(N) for the number of phases modulo the N-primorial at which the
integers from 1 through N are all covered. H1 counts the lifts of a covering
at a smaller prime cutoff. H2 asks for a bound on E(N) at the single scale
where the interval length equals the prime cutoff. Its denominator is the
primorial through x, where N is a dyadic rounding of x^(1+1/k).

Chinese remaindering and the rounding inequality below turn the
finite-to-probabilistic comparison back into the original subquadratic
power bound. No fixed positive exponential rate at length x log x is needed.
The underlying distributional estimate remains open.
-/

open scoped BigOperators Classical
open Finset Filter

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1

/-- A covering at the smaller cutoff supplies an entire family of empty phases. -/
def H1 : Prop :=
  ∀ x X : ℕ, x ≤ X →
    let P := (Finset.range (x+1)).filter Nat.Prime
    let Q := (Finset.range (X+1)).filter Nat.Prime
    let px := ∏ p ∈ P, p
    let pq := ∏ p ∈ Q, p
    (∃ b < px, ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ P, m % p = b % p) →
      pq ≤ px * ((Finset.range pq).filter fun t =>
        ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ Q, m % p = t % p).card

/-- The diagonal empty-window probability is below the reciprocal small primorial. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ x : ℕ in Filter.atTop,
    let X := x * 2 ^ (Nat.log 2 x / k)
    let P := (Finset.range (x+1)).filter Nat.Prime
    let Q := (Finset.range (X+1)).filter Nat.Prime
    let px := ∏ p ∈ P, p
    let pq := ∏ p ∈ Q, p
    px * ((Finset.range pq).filter fun t =>
      ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ Q, m % p = t % p).card < pq

/-- An interval is coverable exactly when it has a phase modulo the primorial. -/
lemma common_phase_iff (x u : ℕ) :
    let P := (Finset.range (x + 1)).filter Nat.Prime
    let Q := ∏ p ∈ P, p
    (∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 u, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) ↔
      (∃ b < Q, ∀ m ∈ Icc 1 u, ∃ p ∈ P, m % p = b % p) := by
  classical
  let P := (range (x + 1)).filter Nat.Prime
  let Q := ∏ p ∈ P, p
  constructor
  · rintro ⟨a, ha⟩
    have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp h).2
    have hn : ∀ p ∈ P, (fun q : ℕ => q) p ≠ 0 := fun p h => (hp p h).ne_zero
    have cop : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime fun q => q) :=
      fun p h q h' hne => (Nat.coprime_primes (hp p h) (hp q h')).mpr hne
    let b := Nat.chineseRemainderOfFinset a (fun q => q) P hn cop
    have hb : (b : ℕ) < Q := Nat.chineseRemainderOfFinset_lt_prod _ _ hn cop
    refine ⟨(b : ℕ), hb, ?_⟩
    intro m hm
    obtain ⟨p, hpx, hprime, hmatch⟩ := ha m hm
    have hP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
    exact ⟨p, hP, hmatch.trans (b.2 p hP).symm⟩
  · intro h
    obtain ⟨b, _, hb⟩ := h
    refine ⟨fun _ => b, ?_⟩
    intro m hm
    obtain ⟨p, hp, he⟩ := hb m hm
    obtain ⟨hpx, hprime⟩ := mem_filter.mp hp
    exact ⟨p, Nat.le_of_lt_succ (mem_range.mp hpx), hprime, he⟩

/-- Dyadic rounding keeps the required test interval inside every violating interval. -/
lemma rounded_pow_le {k x : ℕ} (hx : 0 < x) :
    (x * 2 ^ (Nat.log 2 x / k)) ^ k ≤ x ^ (k+1) := by
  rw [mul_pow, ← pow_mul, pow_succ]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hx.ne')

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1.H2 := by
  intro lift rate k hk
  obtain ⟨x₀, h₀⟩ := eventually_atTop.mp (rate k hk)
  refine ⟨x₀, ?_⟩
  intro x hx hx₀ y _ witness
  obtain ⟨a, _, ha, _⟩ := witness
  by_contra! bad
  let X := x * 2 ^ (Nat.log 2 x / k)
  have hXy : X ≤ y := by
    by_contra! h
    exact bad.not_ge ((Nat.pow_le_pow_left h.le k).trans (rounded_pow_le (k := k) (x := x) (by omega)))
  have hxX : x ≤ X := by
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
  have cover : ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 X, ∃ p ≤ x, p.Prime ∧ m % p = a p % p := by
    refine ⟨a, fun m hm => ha m ?_⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hXy⟩
  have lower := lift x X hxX ((common_phase_iff x X).mp cover)
  exact (h₀ x hx₀).not_ge lower

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1
