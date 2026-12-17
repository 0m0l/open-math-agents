import OMAReductions.R_mo_507228_R3

-- Reduction mo-507228.R3.H1.R1 of step mo-507228.R3.H1
-- Credit: @ordinarybob

namespace OMA.R_mo_507228_R3_H1_R1

open OMA.S_mo_507228
open scoped BigOperators

/-- For a fixed consecutive product, use the product itself, a divisor of its
first factor, and ones. Each choice of divisor gives another attainable sum. -/
theorem divisor_witness (m r y : ℕ) (hr : 0 < r) (hy : 0 < y) (hd : y ∣ r) :
    sumWithLcm (m + 2) ((∏ i : Fin (m + 2), (r + i.val)) + y + m) := by
  let D := ∏ i : Fin (m + 2), (r + i.val)
  have hrD : r ∣ D := by
    simpa [D] using (Finset.dvd_prod_of_mem (fun i : Fin (m + 2) => r + i.val)
      (Finset.mem_univ (0 : Fin (m + 2))))
  have hD : 0 < D := Finset.prod_pos fun i _ => Nat.add_pos_left hr i.val
  let x : Fin (m + 2) → ℕ := Fin.cons D (Fin.cons y (fun _ : Fin m => 1))
  refine ⟨r, hr, x, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hD (fun j => ?_) i
    exact Fin.cases hy (fun _ => Nat.zero_lt_one) j
  · simp [x, Fin.sum_univ_succ, D, Nat.add_assoc]
  · apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      refine Fin.cases (dvd_refl D) (fun j => ?_) i
      exact Fin.cases (hd.trans hrD) (fun _ => one_dvd D) j
    · exact Finset.dvd_lcm (f := x) (Finset.mem_univ (0 : Fin (m + 2)))

/-- Every progression starting above k − 2 contains an attainable sum. -/
theorem hits_progression (k n d : ℕ) (hk : 2 ≤ k) (hn : k - 2 < n) (hd : 0 < d) :
    ∃ t : ℕ, sumWithLcm k (n + d * t) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let y := n - m
  have hy : 0 < y := by dsimp [y]; omega
  let r := d * y
  have hr : 0 < r := Nat.mul_pos hd hy
  have h := divisor_witness m r y hr hy (dvd_mul_left y d)
  have hrD : r ∣ ∏ i : Fin (m + 2), (r + i.val) := by
    simpa using (Finset.dvd_prod_of_mem (fun i : Fin (m + 2) => r + i.val)
      (Finset.mem_univ (0 : Fin (m + 2))))
  obtain ⟨t, ht⟩ := (dvd_mul_right d y).trans hrD
  refine ⟨t, ?_⟩
  rw [ht] at h
  have hy' : y + m = n := by dsimp [y]; omega
  simpa only [Nat.add_assoc, hy', Nat.add_comm (d * t) n] using h

/-- For each k this concerns only the finite interval below Sun's bound. -/
def H1 : Prop := ∀ k n : ℕ, 5 ≤ k →
  k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ n →
  n < 2 ^ k - 2 → sumWithLcm k n

/-- Above the bound, it suffices to move backwards by one positive step,
which may depend on k. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ d : ℕ, 0 < d ∧
  ∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k (n + d) → sumWithLcm k n

theorem main : H1 → H2 → OMA.R_mo_507228_R3.H1 := by
  intro small tail k n hk attainable
  have lower := (OMA.R_mo_507228_R3.isLeast_sumWithLcm k).2 attainable
  change k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ n at lower
  by_cases h : n + 1 < 2 ^ k - 2
  · exact small k (n + 1) hk (by omega) h
  obtain ⟨d, hd, back⟩ := tail k hk
  obtain ⟨t, ht⟩ := hits_progression k (n + 1) d (by omega) (by omega) hd
  have descend (j : ℕ) : sumWithLcm k ((n + 1) + d * j) → sumWithLcm k (n + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      apply back ((n + 1) + d * j) (by omega)
      simpa only [Nat.mul_succ, Nat.add_assoc] using hj
  exact descend t ht

end OMA.R_mo_507228_R3_H1_R1
