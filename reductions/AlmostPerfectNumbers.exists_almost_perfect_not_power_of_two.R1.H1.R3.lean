import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1

/-!
# Reduction of step `AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1` (second split)

The step (`…R1.H1`) says: for `a ≥ 1` and odd `m > 1`, the almost perfect equation
`1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)` has no solution. Whether it has one is **open**
(Antalan & Dris, arXiv:1602.04248v2 §1: "It is currently an open problem to determine if the only even
almost perfect numbers are those of the form 2^k").

**What this file proves** (so the open case is genuinely narrowed):

* `main` derives, kernel-checked and *from the equation itself*, that `m` must be a perfect square:
  the equation forces `σ 1 m` to be odd, and an odd number has odd divisor sum only if it is a square
  (`Odd (σ 1 m) ↔ IsSquare m`, proved below from the Euler product over the prime factors).
  So every odd non-square `m > 1` is excluded outright.
* `prime_power_case` excludes every `m = p ^ e` (`e ≥ 1`): from `σ (p ^ e) = 1 + p + … + p ^ e` and
  `(p - 1) * (1 + p + … + p ^ (e - 1)) = p ^ e - 1` the equation gives `2 ^ (a + 1) - 1 = p - 1`,
  i.e. `p = 2 ^ (a + 1)` even, contradicting `Odd (p ^ e)`.

`H1` (prime powers) and the squareness of `m` are therefore *proved*, and the remaining hypothesis `H2`
is the open case: `m` an odd square with at least two distinct prime factors. (The sibling reduction
`…R1.H1.R2` stopped at "not a prime power"; this one additionally removes all non-squares.)

**Attribution.** The `prime_power_case` argument adapts BigBastid's `no_odd_prime_power`
argument recorded in the 2026-12-01 problem brief for this problem; the square /
non-prime-power narrowing is Antalan–Tagle's result as reported in Antalan–Dris,
arXiv:1602.04248v2 §1. Both are cited by source; the Lean text in this file is ours.
-/

-- Credit: @MBimrose

open Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3


/-- A product of natural numbers is odd iff every factor is odd. -/
lemma odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, Nat.odd_mul, ih]; simp

/-- `1 + p + … + p ^ e` is odd iff `e` is even, for odd `p`. -/
lemma odd_geom_sum {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ k ∈ range (e + 1), p ^ k) ↔ Even e := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  have hset : {k ∈ range (e + 1) | Odd (p ^ k)} = range (e + 1) := by
    ext k
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.1, fun h => ⟨h, Odd.pow hp⟩⟩
  rw [hset, card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- If `p` is a prime factor of an odd `m`, then `p` is odd. -/
lemma odd_of_mem_primeFactors {m p : ℕ} (hm : Odd m) (hp : p ∈ m.primeFactors) : Odd p := by
  have hpne : m.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
  exact Odd.of_dvd_nat hm (Nat.dvd_of_factorization_pos hpne)

/-- For odd `m ≠ 0`: `σ 1 m` is odd iff all prime exponents of `m` are even. -/
lemma odd_sigma_iff {m : ℕ} (hm : m ≠ 0) (hmo : Odd m) :
    Odd (σ 1 m) ↔ ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm]
  simp only [mul_one]
  rw [odd_prod_iff]
  constructor
  · intro h p hp
    exact (odd_geom_sum (odd_of_mem_primeFactors hmo hp) _).mp (h p hp)
  · intro h p hp
    exact (odd_geom_sum (odd_of_mem_primeFactors hmo hp) _).mpr (h p hp)

/-- For `m ≠ 0`: all prime exponents of `m` are even iff every exponent is even. -/
lemma forall_even_factorization {m : ℕ} :
    (∀ p ∈ m.primeFactors, Even (m.factorization p)) ↔ ∀ p, Even (m.factorization p) := by
  refine ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p ∈ m.primeFactors
  · exact h p hp
  · have hz : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    rw [hz]
    exact ⟨0, rfl⟩

/-- For `m ≠ 0`: `m` is a square iff all its prime exponents are even. -/
theorem isSquare_iff_forall_even_factorization {m : ℕ} (hm : m ≠ 0) :
    IsSquare m ↔ ∀ p, Even (m.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; simp at hm
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    classical
    let g : ℕ →₀ ℕ := m.factorization.mapRange (fun e => e / 2) (by simp)
    let r : ℕ := g.prod (fun p e => p ^ e)
    have hgfac : ∀ p ∈ g.support, p.Prime := by
      intro p hp
      refine Nat.prime_of_mem_primeFactors (n := m) ?_
      have hp' : p ∈ m.factorization.support :=
        Finsupp.support_mapRange (f := fun e => e / 2) (hf := by simp) (g := m.factorization) hp
      simpa [Nat.support_factorization] using hp'
    have hrfac : r.factorization = g := Nat.prod_pow_factorization_eq_self hgfac
    have hrne : r ≠ 0 := by
      change g.prod (fun p e => p ^ e) ≠ 0
      rw [Finsupp.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (hgfac p hp).ne_zero
    have hfac2 : (2 : ℕ) • g = m.factorization := by
      ext p
      simp only [Finsupp.smul_apply]
      exact Nat.mul_div_cancel' (h p).two_dvd
    have hsq : (r ^ 2).factorization = m.factorization := by
      rw [Nat.factorization_pow, hrfac, hfac2]
    refine ⟨r, ?_⟩
    exact (Nat.eq_of_factorization_eq' (pow_ne_zero 2 hrne) hm hsq).symm.trans (pow_two r)

/-- **Main theorem.** For odd `m ≠ 0`, `σ 1 m` is odd iff `m` is a perfect square. -/
theorem odd_sigma_iff_isSquare {m : ℕ} (hm : m ≠ 0) (hmo : Odd m) :
    Odd (σ 1 m) ↔ IsSquare m := by
  rw [odd_sigma_iff hm hmo, forall_even_factorization, isSquare_iff_forall_even_factorization hm]

/-- **Contrapositive form.** An odd non-square `m ≠ 0` has even divisor sum. -/
theorem even_sigma_of_odd_not_isSquare {m : ℕ} (hm : m ≠ 0) (hmo : Odd m) (hs : ¬ IsSquare m) :
    Even (σ 1 m) :=
  Nat.not_odd_iff_even.mp fun h => hs ((odd_sigma_iff_isSquare hm hmo).mp h)


/-- Geometric series identity over `ℕ`: `(p - 1) * (1 + p + ... + p ^ (e - 1)) = p ^ e - 1` for `p ≥ 2`. -/
theorem sub_one_mul_sum_pow {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * ∑ i ∈ Finset.range e, p ^ i = p ^ e - 1 := by
  rw [Nat.geomSum_eq hp e]
  exact Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one p e)

/-- `2 * (2 ^ a * m) = 2 ^ (a + 1) * m`. -/
theorem two_mul_two_pow_mul (a m : ℕ) : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by
  rw [← mul_assoc, ← pow_succ']

/-- The divisor sum of a prime power, split as `(1 + p + ... + p ^ (e - 1)) + p ^ e`. -/
theorem sigma_prime_pow_split {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = (∑ i ∈ Finset.range e, p ^ i) + p ^ e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ]

/-- **Prime-power case, proved.** No odd prime power `m = p ^ e` (`e ≥ 1`) solves the equation. -/
theorem prime_power_case :
    ∀ a p e : ℕ, 1 ≤ a → p.Prime → Odd (p ^ e) → 1 ≤ e →
      ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (p ^ e) = 2 * (2 ^ a * p ^ e)) := by
  intro a p e ha hp hodd he hEq
  set S : ℕ := ∑ i ∈ Finset.range e, p ^ i with hS
  have hSpow : σ 1 (p ^ e) = S + p ^ e := sigma_prime_pow_split hp
  have hSpos : 0 < S := by
    have hmem : (0 : ℕ) ∈ Finset.range e := Finset.mem_range.mpr (by omega)
    have hle : p ^ 0 ≤ S :=
      Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _) hmem
    exact Nat.zero_lt_one.trans_le hle
  set D : ℕ := 2 ^ (a + 1) - 1 with hD
  have hD1 : D + 1 = 2 ^ (a + 1) := by
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hRHS : 2 * (2 ^ a * p ^ e) = 2 ^ (a + 1) * p ^ e := by
    rw [← mul_assoc, ← pow_succ']
  rw [hRHS, hSpow] at hEq
  have hexp : D * (S + p ^ e) = D * S + D * p ^ e := Nat.mul_add D S (p ^ e)
  have hexp2 : (D + 1) * p ^ e = D * p ^ e + p ^ e := by rw [Nat.add_mul, Nat.one_mul]
  rw [← hD1, hexp2] at hEq
  have hkey : D * S = p ^ e - 1 := by omega
  have hgeo : (p - 1) * S = p ^ e - 1 := sub_one_mul_sum_pow hp.two_le e
  have hcancel : D = p - 1 := by
    have hmul : D * S = (p - 1) * S := by rw [hkey, hgeo]
    exact Nat.mul_right_cancel hSpos hmul
  have hpeven : p = 2 ^ (a + 1) := by omega
  have hev : Even (p ^ e) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (a + 1) * e ≠ 0 by positivity)
    refine ⟨2 ^ k, ?_⟩
    rw [hpeven, ← pow_mul, hk, pow_succ']
    ring
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨mm, hm⟩ := hev
  omega

/-- **Prime-power case** of the step. -/
def H1 : Prop :=
  ∀ a p e : ℕ, 1 ≤ a → p.Prime → Odd (p ^ e) → 1 ≤ e →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (p ^ e) = 2 * (2 ^ a * p ^ e))

/-- **The remaining case** (open): `m` is an odd square with at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m → IsSquare m →
    ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

theorem h1_proved : H1 := prime_power_case

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1.H1 := by
  intro h1 h2 a m ha hm hm1 hEq
  by_cases hex : ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e
  · obtain ⟨p, e, hp, he, rfl⟩ := hex
    exact h1 a p e ha hp hm he hEq
  · -- `m` is a square: the equation forces `σ 1 m` to be odd
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm1
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hsigma_odd : Odd (σ 1 m) := by
      -- `D * σ 1 m = 2 ^ (a + 1) * m - 1`, and the right-hand side is odd
      have hkey : (2 ^ (a + 1) - 1) * σ 1 m = 2 ^ (a + 1) * m - 1 := by
        rw [two_mul_two_pow_mul] at hEq
        omega
      have hodd_rhs : Odd (2 ^ (a + 1) * m - 1) := by
        obtain ⟨j, hj⟩ : ∃ j, 2 ^ (a + 1) * m - 1 = 2 * j + 1 := by
          refine ⟨2 ^ a * m - 1, ?_⟩
          have h1le : 1 ≤ 2 ^ a * m := by
            have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
            exact le_trans h2a (Nat.le_mul_of_pos_right (2 ^ a) hmpos)
          rw [← two_mul_two_pow_mul]
          omega
        exact ⟨j, hj⟩
      have hDsig : Odd ((2 ^ (a + 1) - 1) * σ 1 m) := by
        rw [hkey]
        exact hodd_rhs
      exact (Nat.odd_mul.mp hDsig).2
    have hsq : IsSquare m := (odd_sigma_iff_isSquare hm0 hm).mp hsigma_odd
    exact h2 a m ha hm hm1 hsq hex hEq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3
