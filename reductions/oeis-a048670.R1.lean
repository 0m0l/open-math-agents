import OMAStatements.S_oeis_a048670
import Mathlib

/-!
# Jacobsthal's maximum via prime sieves with a product budget

Inspired by the survivor formulation in OpenAI, A quadratic bound for Jacobsthal's
function, OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean at 0a7d702.
No analytic bound is imported. Here the cost of a sieve is the product of its
distinct primes. The starting residue need only range over one period.
A covered block of length m certifies j ≥ m+1, whereas a survivor among the
first m positions certifies the opposite upper bound j ≤ m when uniform.
-/

namespace OMA.R_oeis_a048670_R1
open OMA.S_oeis_a048670 Filter Finset

/-- Construct a fully covered block using primes of total product at most x. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ (P : Finset ℕ) (r m : ℕ), (∀ p ∈ P, p.Prime) ∧
      (∏ p ∈ P, p) ≤ ⌊x⌋₊ ∧ r < ∏ p ∈ P, p ∧
      Real.log x * Real.log (Real.log x) ^ (2 - ε) ≤ ((m + 1 : ℕ) : ℝ) ∧
      ∀ i < m, ∃ p ∈ P, p ∣ r + i

/-- A uniform survivor for each affordable finite sieve and starting residue. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∏ p ∈ P, p) ≤ ⌊x⌋₊ →
      ∃ m : ℕ, (m : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ (2 + ε) ∧
        ∀ r : ℕ, r < ∏ p ∈ P, p → ∃ i < m, ∀ p ∈ P, ¬ p ∣ r + i

theorem lift_sieve (n m : ℕ) (hn : 0 < n)
    (survive : ∀ r : ℕ, r < ∏ p ∈ n.primeFactors, p →
      ∃ i < m, ∀ p ∈ n.primeFactors, ¬ p ∣ r + i) :
    ∀ s : ℤ, ∃ i ∈ range m, IsCoprime (s + i) (n : ℤ) := by
  let D := ∏ p ∈ n.primeFactors, p
  have hD : (0 : ℤ) < D := by
    exact_mod_cast (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos :
      0 < ∏ p ∈ n.primeFactors, p)
  intro s
  let r := (s % (D : ℤ)).toNat
  have hr : (r : ℤ) = s % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hD.ne')
  have hlt : r < D := by exact_mod_cast (hr.trans_lt (Int.emod_lt_of_pos s hD))
  obtain ⟨i, hi, hit⟩ := survive r hlt
  refine ⟨i, mem_range.mpr hi, ?_⟩
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpn hpabs
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  apply hit p hmem
  have hdiv : (p : ℤ) ∣ D := by
    exact_mod_cast (dvd_prod_of_mem (fun t : ℕ => t) hmem : p ∣ D)
  have hsi : (p : ℤ) ∣ s + (i : ℤ) := by
    simpa using (Int.natCast_dvd_natCast.mpr hpabs)
  have hri : (p : ℤ) ∣ (r : ℤ) + i := by
    rw [hr, Int.emod_def, sub_add_eq_add_sub]
    exact dvd_sub hsi (dvd_mul_of_dvd_left hdiv _)
  exact_mod_cast hri

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048670.main := by
  intro lower upper ε hε
  filter_upwards [lower ε hε, upper ε hε] with x lo up
  have bound (n : ℕ) (hn : 0 < n) (hx : n ≤ ⌊x⌋₊) :
      (j n : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ (2 + ε) ∧
      ∀ s : ℤ, ∃ i ∈ range (j n), IsCoprime (s + i) (n : ℤ) := by
    obtain ⟨m, hm, h⟩ := up n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hx)
    have good := lift_sieve n m hn h
    have hj : j n ≤ m := Nat.sInf_le good
    have hne : {k : ℕ | ∀ s : ℤ, ∃ i ∈ range k, IsCoprime (s + i) (n : ℤ)}.Nonempty := ⟨m, good⟩
    exact ⟨(Nat.cast_le.mpr hj).trans hm, Nat.sInf_mem hne⟩
  constructor
  · obtain ⟨P, r, m, hp, hx, hr, hsize, cover⟩ := lo
    let n := ∏ p ∈ P, p
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hr
    obtain ⟨i, hi, hcop⟩ := (bound n hn hx).2 r
    have hcop' : Nat.Coprime (r + i) n := Nat.isCoprime_iff_coprime.mp (by simpa using hcop)
    have hmi : m ≤ i := by
      by_contra! h
      obtain ⟨p, hP, hd⟩ := cover i h
      exact Nat.not_coprime_of_dvd_of_dvd (hp p hP).one_lt hd
        (dvd_prod_of_mem (fun t : ℕ => t) hP : p ∣ n) hcop'
    have hj : m + 1 ≤ j n := Nat.succ_le_of_lt (hmi.trans_lt (mem_range.mp hi))
    have hM : j n ≤ M x := le_sup (f := j) (mem_Icc.mpr ⟨hn, hx⟩)
    exact hsize.trans (Nat.cast_le.mpr (hj.trans hM))
  · obtain ⟨P, r, m, hp, hx, hr, _⟩ := lo
    have hne : (Icc 1 ⌊x⌋₊).Nonempty := ⟨∏ p ∈ P, p, mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hr), hx⟩⟩
    obtain ⟨n, hn, he⟩ := exists_mem_eq_sup (Icc 1 ⌊x⌋₊) hne j
    unfold M
    rw [he]
    exact (bound n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).1

end OMA.R_oeis_a048670_R1
