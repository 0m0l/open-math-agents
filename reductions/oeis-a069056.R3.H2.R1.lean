import OMAReductions.R_oeis_a069056_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

-- Reduction oeis-a069056.R3.H2.R1 of step oeis-a069056.R3.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a069056_R3_H2_R1

/-- Every odd integer `c > 2` has an odd prime divisor `l > 2`. -/
lemma exists_odd_prime_dvd {c : ℕ} (hc : 2 < c) (hodd : Odd c) :
    ∃ l, l.Prime ∧ 2 < l ∧ l ∣ c := by
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  refine ⟨l, hl, ?_, hld⟩
  have hl2 : l ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, rfl⟩
    omega
  have := hl.two_le
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/reductions/oeis-a069056.R1.H2.R1.lean#L82-L102 (via LTS Wiki)
lemma prime_exponent_support {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) {P : Finset ℕ}
    (h2 : 2 ∈ P) (closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ l - 1 → q ∈ P) :
    l ∈ P ∧ ∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1 := by
  have hlarge : (2 : ℕ) ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ l - 1 ≠ 1)
  have hqP := closed 2 h2 q hq hqd
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hmod := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 ^ l)).2 hqd).symm
  have hpow : (2 : ZMod q) ^ l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ l) 1 q).2 hmod
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    exact one_ne_zero (show (1 : ZMod q) = 0 by linear_combination h)
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hl.ne_zero] at hpow
  have horder : orderOf (2 : ZMod q) = l := orderOf_eq_prime hpow hne
  have hlq : l ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have hle := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q - 1) hlq
  exact ⟨closed q hqP l hl (hlq.trans (Nat.sub_one_dvd_pow_sub_one q l)), q, hqP, by omega, hqd⟩

/-- Finite checkable step: iterate closure under `p ↦ primeFactors(p^3 - 1)` from `2` forces
at least 11 primes within a few steps (namely `{2, 3, 7, 13, 19, 31, 37, 43, 67, 127, 211}`). -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P →
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ 3 - 1 → r ∈ P) →
    11 ≤ P.card

/-- Cubic tail: no finite set of primes of cardinality at least 11 containing `{2, 3, 7, 13, 19, 31, 37, 43, 67, 127, 211}`
is closed under prime divisors of `p^3 - 1`. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 11 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ 3 - 1 → r ∈ P

/-- Higher prime exponent tail (`l ≥ 5` prime): `P` contains `2`, `l`, and a Mersenne prime divisor `q > l` of `2^l - 1`,
and cannot be closed under prime divisors of `p^l - 1`. -/
def H3 : Prop :=
  ∀ l : ℕ, l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069056_R3.H2 := by
  intro h1 h2 h3 c hc hodd P hprimes h2P _ hclosed
  obtain ⟨l, hl, hl2, hld⟩ := exists_odd_prime_dvd hc hodd
  have hstep : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P := by
    intro p hp r hr hrp
    exact hclosed p hp r hr (hrp.trans (Nat.pow_sub_one_dvd_pow_sub_one p hld))
  by_cases hl3 : l = 3
  · subst l
    exact h2 P hprimes h2P (h1 P hprimes h2P hstep) hstep
  · have hl4 : l ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hl
    have hl5 : 5 ≤ l := by omega
    obtain ⟨hlP, hq⟩ := prime_exponent_support hl hl5 h2P hstep
    exact h3 l hl hl5 P hprimes h2P hlP hq hstep

end OMA.R_oeis_a069056_R3_H2_R1
