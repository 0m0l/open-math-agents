import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2
import Mathlib

/-! A two-stage sieve for prime Euclid numbers. The first stage excludes factors through the cube root. Every remaining composite contributes exactly one prime divisor through the square root. The resulting finite counting identity separates the two analytic estimates. -/

namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1

open Finset EuclidNumbers

theorem rough_composite {v : ℕ} (hv : 1 < v) (rough : v < v.minFac ^ 3)
    (hc : ¬v.Prime) : (v / v.minFac).Prime := by
  let p := v.minFac
  let u := v / p
  have hpu : p ≤ u := Nat.minFac_le_div (by omega) hc
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have ep : p * u = v := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have ud : u ∣ v := ⟨p, by simpa [mul_comm] using ep.symm⟩
  change u.Prime
  by_contra hn
  have := pp.two_le
  have qp := Nat.minFac_prime (by omega : u ≠ 1)
  have ple : p ≤ u.minFac :=
    Nat.minFac_le_of_dvd qp.two_le ((Nat.minFac_dvd u).trans ud)
  have ps : p^2 ≤ u :=
    (Nat.pow_le_pow_left ple 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  have key : p^3 ≤ v := by
    calc p^3 = p*(p^2) := by ring
         _ ≤ p*u := Nat.mul_le_mul_left _ ps
         _ = v := ep
  exact (Nat.not_le_of_gt rough) key

theorem middle_singleton {v : ℕ} (hv : 1 < v) (hr : v < v.minFac ^ 3)
    (hc : ¬v.Prime) :
    (v.primeFactors.filter fun q => q^2 ≤ v) = {v.minFac} := by
  let p := v.minFac
  let u := v / p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have up : u.Prime := rough_composite hv hr hc
  have pu : p ≤ u := Nat.minFac_le_div (by omega) hc
  have ep : p*u = v := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  ext q
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hm,hs⟩
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hm
    rw [←ep] at qd
    rcases qp.dvd_mul.mp qd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq qp pp).mp h
    · obtain rfl : q = u := (Nat.prime_dvd_prime_iff_eq qp up).mp h
      have le : u ≤ p := by
        rw [←ep, pow_two] at hs
        exact Nat.le_of_mul_le_mul_right hs up.pos
      exact Nat.le_antisymm le pu
  · rintro rfl
    exact ⟨Nat.mem_primeFactors.mpr ⟨pp,Nat.minFac_dvd _,by omega⟩,
      Nat.minFac_sq_le_self (by omega) hc⟩

theorem sift_identity (v : ℕ) (hv : 1 < v) :
    (if v < v.minFac^3 then 1 else 0 : ℕ) =
    (if v.Prime then 1 else 0) +
      (if v < v.minFac^3 then (v.primeFactors.filter fun q => q^2 ≤ v).card else 0) := by
  by_cases prime : v.Prime
  · have cube : v < v.minFac^3 := by
      rw [prime.minFac_eq]
      nlinarith [Nat.mul_self_le_mul_self (by omega : 2 ≤ v),
        Nat.mul_le_mul_left (v^2) (by omega : 2 ≤ v)]
    have empty : (v.primeFactors.filter fun q => q^2 ≤ v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      rw [mem_filter,prime.primeFactors,mem_singleton] at hq
      obtain ⟨rfl,hs⟩ := hq
      nlinarith [Nat.mul_le_mul_left q (by omega : 2 ≤ q)]
    simp only [if_pos prime,if_pos cube,empty,card_empty,Nat.add_zero]
  · by_cases hr : v < v.minFac^3
    · simp [prime,hr,middle_singleton hv hr prime]
    · simp [prime,hr]

theorem euclid_gt_one (n : ℕ) : 1 < Euclid n := by
  unfold Euclid
  have pos := Finset.prod_pos (s := Finset.range n)
    (fun i _ => (Nat.prime_nth_prime i).pos)
  omega

theorem count_identity (N : ℕ) :
    ((range N).filter fun n => Euclid n < (Euclid n).minFac^3).card =
    ((range N).filter fun n => (Euclid n).Prime).card +
    ∑ n ∈ (range N).filter (fun n => Euclid n < (Euclid n).minFac^3),
      ((Euclid n).primeFactors.filter fun q => q^2 ≤ Euclid n).card := by
  classical
  calc
    _ = ∑ n ∈ range N, (if Euclid n < (Euclid n).minFac^3 then 1 else 0 : ℕ) := by simp
    _ = ∑ n ∈ range N, ((if (Euclid n).Prime then 1 else 0 : ℕ) +
        (if Euclid n < (Euclid n).minFac^3 then
          ((Euclid n).primeFactors.filter fun q => q^2 ≤ Euclid n).card else 0)) :=
      sum_congr rfl (fun n _ => sift_identity _ (euclid_gt_one n))
    _ = _ := by rw [sum_add_distrib, sum_filter]; simp

theorem prefix_ncard (N : ℕ) :
    (({n : ℕ | (Euclid n).Prime}) ∩ Set.Iio N).ncard =
      ((range N).filter fun n => (Euclid n).Prime).card := by
  rw [←Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- Arbitrarily many Euclid numbers have no prime factor at most their cube root. -/
def H1 : Prop := ∀ t : ℕ, ∃ N : ℕ, t ≤
  ((range N).filter fun n => Euclid n < (Euclid n).minFac^3).card

/-- Medium prime divisor hits occupy a proportion bounded away from one of the
sifted indices, up to a fixed additive constant. -/
def H2 : Prop := ∃ k C : ℕ, ∀ N : ℕ,
  (k+1) * (∑ n ∈ (range N).filter (fun n => Euclid n < (Euclid n).minFac^3),
    ((Euclid n).primeFactors.filter fun q => q^2 ≤ Euclid n).card) ≤
    k * ((range N).filter fun n => Euclid n < (Euclid n).minFac^3).card + C

theorem main : H1 → H2 → OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2.H2 := by
  intro abundance budget m
  obtain ⟨k,C,hbound⟩ := budget
  obtain ⟨N,hN⟩ := abundance ((k+1)*m+C+1)
  refine ⟨N,?_⟩
  rw [prefix_ncard]
  let P := ((range N).filter fun n => (Euclid n).Prime).card
  let B := ∑ n ∈ (range N).filter (fun n => Euclid n < (Euclid n).minFac^3),
    ((Euclid n).primeFactors.filter fun q => q^2 ≤ Euclid n).card
  have hlarge : (k+1)*m+C+1 ≤ P+B := by simpa only [count_identity] using hN
  have hle : (k+1)*B ≤ k*(P+B)+C := by
    simpa only [count_identity] using hbound N
  have upper : P+B ≤ (k+1)*P+C := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at hle ⊢
    omega
  change m ≤ P
  by_contra! smaller
  have := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt smaller)
  omega

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1
