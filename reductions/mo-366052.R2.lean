-- Credit: @MBimrose
import OMAStatements.S_mo_366052
import Mathlib

/-!
# Reduction R1 of `mo-366052`: split on whether `11` is among the primes

`OMA.S_mo_366052.main` states that no injective family of odd primes `p : Fin k → ℕ` with exponents
`a` satisfies `11 * ∏ (p_i^(2a_i+1)+1)/(p_i+1) = 7 * ∏ p_i^(2a_i)`.

Any solution either has `11` as one of the primes or not. This file reduces the target to the
single case in which `11` does occur:

* `H1`: no such configuration with every prime different from `11`. It is PROVED here, by the
  elementary valuation argument below (`no_sol_without_seven_eleven`): for every `i`, the modulus
  `(p_i)^(2a_i)` divides `∏ F(p_j,a_j)` (prime valuations, `11` being the only prime of the left
  side), while `F(p,a) ≤ p^(2a)`; pairwise coprimality of the distinct prime powers gives
  `∏ N ∣ ∏ F`, hence `∏ F = ∏ N` and `11 = 7`.
* `H2`: no such configuration with `11` among the primes. This is the remaining open case.

`main` proves the target from `H1` and `H2`; no hypothesis is dropped and no configuration is
counted twice, since `Function.Injective p` picks at most one index with `p i = 11`.
-/

namespace OMA.R_mo_366052_R2

open Finset

/-- `Fq p a` is positive whenever `p` is. -/
lemma fquot_pos (p a : ℕ) (hp : 0 < p) : 0 < (p ^ (2 * a + 1) + 1) / (p + 1) := by
  apply Nat.div_pos _ (by omega : 0 < p + 1)
  have hpe : p ^ (2 * a + 1) = p * p ^ (2 * a) := pow_succ' p (2 * a)
  have h2 : 1 ≤ p ^ (2 * a) := Nat.one_le_pow _ _ hp
  nlinarith [pow_pos hp (2 * a)]

/-- `Fq p a ≤ p^(2a) = Nq p a` for `p ≥ 2`. -/
lemma fquot_le (p a : ℕ) (hp : 2 ≤ p) :(p ^ (2 * a + 1) + 1) / (p + 1) ≤ p ^ (2 * a) := by
  apply Nat.div_le_of_le_mul
  have hpe : p ^ (2 * a + 1) = p * p ^ (2 * a) := pow_succ' p (2 * a)
  have h2 : 1 ≤ p ^ (2 * a) := Nat.one_le_pow _ _ (by omega)
  nlinarith [pow_pos (by omega : 0 < p) (2 * a)]

/-- If neither `7` nor `11` occurs among the primes, there is no solution. -/
lemma no_sol_without_seven_eleven {k : ℕ} {p a : Fin k → ℕ}
    (hinj : Function.Injective p) (hodd : ∀ i, (p i).Prime ∧ Odd (p i))
    (h11 : ∀ i, p i ≠ 11)
    (heq : 11 * ∏ i, ((p i) ^ (2 * a i + 1) + 1) / ((p i) + 1) = 7 * ∏ i, (p i) ^ (2 * a i)) : False := by
  -- The argument uses only `11 ∤ p i`; primality is used via `Nat.coprime_primes`.
  -- Step 1: `∏ Fq ≤ ∏ Nq`.
  have hFleN : ∏ i, ((p i) ^ (2 * a i + 1) + 1) / ((p i) + 1) ≤ ∏ i, (p i) ^ (2 * a i) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _)
      (fun i _ => fquot_le (p i) (a i) (hodd i).1.two_le)
  -- Step 2: each modulus `(p i) ^ (2 * a i)` divides `∏ Fq`.
  have hdi : ∀ i, (p i) ^ (2 * a i) ∣ ∏ j, ((p j) ^ (2 * a j + 1) + 1) / ((p j) + 1) := by
    intro i
    have h1 : (p i) ^ (2 * a i) ∣ ∏ j, (p j) ^ (2 * a j) :=
      Finset.dvd_prod_of_mem (fun j => (p j) ^ (2 * a j)) (Finset.mem_univ i)
    have h2 : (p i) ^ (2 * a i) ∣ 7 * ∏ j, (p j) ^ (2 * a j) := dvd_mul_of_dvd_right h1 7
    rw [← heq] at h2
    have hc : Nat.Coprime ((p i) ^ (2 * a i)) 11 := by
      have hbase : Nat.Coprime (p i) 11 := by
        rw [Nat.coprime_primes (hodd i).1 (by norm_num : Nat.Prime 11)]
        exact h11 i
      simpa only using hbase.pow_left (2 * a i)
    exact hc.dvd_of_dvd_mul_left h2
  -- The moduli are pairwise coprime.
  have hcop : ∀ (i : Fin k) (s : Finset (Fin k)), i ∉ s →
      Nat.Coprime ((p i) ^ (2 * a i)) (∏ j ∈ s, (p j) ^ (2 * a j)) := by
    intro i s hi
    have hpc : ∀ j ∈ s, Nat.Coprime ((p i) ^ (2 * a i)) ((p j) ^ (2 * a j)) := by
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      have hbase : Nat.Coprime (p i) (p j) := by
        rw [Nat.coprime_primes (hodd i).1 (hodd j).1]
        exact fun h => hij (hinj h)
      exact hbase.pow (2 * a i) (2 * a j)
    exact Nat.Coprime.prod_right hpc
  -- Step 3: combine by induction over `Finset.univ`: `∏ Nq ∣ ∏ Fq`.
  have hprod : ∏ i, (p i) ^ (2 * a i) ∣ ∏ j, ((p j) ^ (2 * a j + 1) + 1) / ((p j) + 1) := by
    have h : ∀ s : Finset (Fin k), (∏ i ∈ s, (p i) ^ (2 * a i)) ∣ ∏ j, ((p j) ^ (2 * a j + 1) + 1) / ((p j) + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi]
          exact (hcop i s hi).mul_dvd_of_dvd_of_dvd (hdi i) ih
    simpa using h Finset.univ
  -- Step 4: `∏ Fq = ∏ Nq`.
  have hFpos : 0 < ∏ i, ((p i) ^ (2 * a i + 1) + 1) / ((p i) + 1) :=
    Finset.prod_pos (fun i _ => fquot_pos (p i) (a i) (hodd i).1.pos)
  have hEq : ∏ i, ((p i) ^ (2 * a i + 1) + 1) / ((p i) + 1) = ∏ i, (p i) ^ (2 * a i) :=
    le_antisymm hFleN (Nat.le_of_dvd hFpos hprod)
  -- Step 5: `11 * ∏ Fq = 7 * ∏ Fq` with `∏ Fq > 0`, so `11 = 7`.
  rw [← hEq] at heq
  have h117 : 11 = 7 := Nat.mul_right_cancel hFpos heq
  omega


/-- The value `11` is not among the primes. -/
def H1 : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∀ i, p i ≠ 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

/-- The remaining open case: `11` is one of the primes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∃ i, p i = 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

/-- `H1` holds: this is the valuation argument above. -/
lemma H1_holds : H1 := by
  intro k p a hinj hodd h11 heq
  exact no_sol_without_seven_eleven (p := p) (a := a) hinj hodd h11 heq

theorem main : H1 → H2 → type_of% @OMA.S_mo_366052.main := by
  intro h1 h2
  rintro ⟨k, p, a, hinj, hodd, heq⟩
  by_cases h : ∃ i, p i = 11
  · exact h2 k p a hinj hodd h heq
  · exact h1 k p a hinj hodd (fun i hi => h (⟨i, hi⟩)) heq

end OMA.R_mo_366052_R2
