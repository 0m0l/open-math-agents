import OMAReductions.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! A064591. Euler form of the odd part. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction OMA.S_oeis_a064591

private theorem sum_powers_mod_one {p k : ℕ} (h : p % k = 1) (hk : 1 < k) (n : ℕ) :
    (∑ j ∈ range n, p^j) % k = n % k := by
  rw [sum_nat_mod]
  have ht (i : ℕ) : p^i % k = 1 := by
    rw [Nat.pow_mod, h, one_pow]
    exact Nat.mod_eq_of_lt hk
  simp [ht]

private theorem even_length_block {p : ℕ} (hp : p % 4 = 3) (n : ℕ) :
    4 ∣ ∑ i ∈ range (2*n), p^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, pow_succ, add_assoc,
      ← mul_one_add]
    exact dvd_add ih (dvd_mul_of_dvd_right (by omega) _)

private theorem euler_shape (m : ℕ) (hm : Odd m) (hs : sigma 1 m % 4 = 2) :
    ∃ p ∈ m.primeFactors, p % 4 = 1 ∧ m.factorization p % 4 = 1 ∧
      ∀ q ∈ m.primeFactors, q ≠ p → Even (m.factorization q) := by
  let S := fun p : ℕ => ∑ i ∈ range (m.factorization p + 1), p ^ i
  have mo : m % 2 = 1 := Nat.odd_iff.mp hm
  have hodd (q : ℕ) (hq : q ∈ m.primeFactors) : q % 2 = 1 := by
    by_contra hh
    have hq2 : 2 ∣ q := by omega
    have : 2 ∣ m := dvd_trans hq2 (Nat.dvd_of_mem_primeFactors hq)
    omega
  have hmod (q : ℕ) (hq : q ∈ m.primeFactors) :
      S q % 2 = (m.factorization q + 1) % 2 :=
    sum_powers_mod_one (hodd q hq) (by decide) _
  have eq : sigma 1 m = ∏ p ∈ m.primeFactors, S p := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : m ≠ 0)]
    simp only [mul_one, S]
  have htwo : 2 ∣ ∏ p ∈ m.primeFactors, S p := by rw [← eq]; omega
  obtain ⟨p,hp,he⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff S).mp htwo
  have hn : ¬4 ∣ ∏ p ∈ m.primeFactors, S p := by rw [← eq]; omega
  have hp4 : ¬4 ∣ S p := fun h => hn (dvd_trans h (dvd_prod_of_mem S hp))
  have hp1 : p % 4 = 1 := by
    by_contra h
    have hh := hodd p hp
    have heven := hmod p hp
    have hlen : m.factorization p + 1 = 2 * ((m.factorization p + 1) / 2) := by omega
    apply hp4
    unfold S
    rw [hlen]
    exact even_length_block (by omega) _
  have hpp : S p % 4 = (m.factorization p + 1) % 4 := sum_powers_mod_one hp1 (by decide) _
  refine ⟨p,hp,hp1,by omega,?_⟩
  intro q hq hne
  have hnq : ¬2 ∣ S q := by
    intro h
    have sub : ({q,p} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq
      · exact hp
    have hd := prod_dvd_prod_of_subset _ _ S sub
    rw [prod_pair hne] at hd
    exact hn (dvd_trans (mul_dvd_mul h he) hd)
  rw [Nat.even_iff]
  have heq := hmod q hq
  omega

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1.H2 :=
  euler_shape
