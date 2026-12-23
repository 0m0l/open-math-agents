import OMAReductions.R_arxiv_2605_12793_R1

/-!
# Infinite groups and the rank of the return sequence

The finite-group case has a rational series. In the other direction,
every finite Hankel matrix of the return sequence of an infinite group is
positive definite. A rational expression would annihilate one of these
matrices, even when the denominator has zero constant coefficient.
This removes the rational case from the algebraic cogrowth implication.
-/

namespace OMA.R_arxiv_2605_12793_R1_H4_R1

open OMA.S_arxiv_2605_12793 PowerSeries Finset

/-- A rational series would have an eventually vanishing convolution. -/
private lemma convolution {f : PowerSeries ℚ} {d v : Polynomial ℚ}
    (eq : (d : PowerSeries ℚ) * f = v) {m : ℕ}
    (hd : d.natDegree ≤ m) (hv : v.natDegree < m) (k : ℕ) :
    ∑ i ∈ range (m+1), d.coeff i * coeff (m-i+k) f = 0 := by
  have he := congrArg (coeff (m+k)) eq
  rw [coeff_mul, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
    (by omega : v.natDegree < m+k)] at he
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simp only [Polynomial.coeff_coe] at he
  calc
    _ = ∑ i ∈ range (m+1), d.coeff i * coeff (m+k-i) f := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show m-i+k = m+k-i by omega]
    _ = ∑ i ∈ range (m+k+1), d.coeff i * coeff (m+k-i) f := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      rw [mem_range] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < i), zero_mul]
    _ = 0 := he

/-- Strict positivity for all sizes and all nonzero rational vectors.
Reversing the indices puts a potential denominator in coefficient order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (a : ℕ) (p : FreeGroup (Fin a) →* G),
    Function.Surjective p → ∀ (m : ℕ) (d : ℕ → ℚ), (∃ i ≤ m, d i ≠ 0) →
      0 < ∑ j ∈ range (m+1), d j *
        ∑ i ∈ range (m+1), d i * coeff (m-i+(m-j)) (cogrowthSeries p)

/-- The remaining implication for algebraic series that are not rational. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (a : ℕ), 2 ≤ a →
    ∀ p : FreeGroup (Fin a) →* G, Function.Surjective p →
      IsAlgebraic (Polynomial ℚ) (cogrowthSeries p) →
      (∀ d v : Polynomial ℚ, d ≠ 0 →
        (d : PowerSeries ℚ) * cogrowthSeries p ≠ (v : PowerSeries ℚ)) →
      VirtuallyFree G

theorem main : H1 → H2 → OMA.R_arxiv_2605_12793_R1.H4 := by
  intro positive rest G inst inf a ha p hp alg
  refine rest G a ha p hp alg ?_
  intro d v hd eq
  let m := d.natDegree + v.natDegree + 1
  have hd' : d.natDegree ≤ m := by dsimp [m]; omega
  have hv : v.natDegree < m := by dsimp [m]; omega
  have h := positive G a p hp m d.coeff
    ⟨d.natDegree, hd', Polynomial.leadingCoeff_ne_zero.mpr hd⟩
  have zero := convolution eq hd' hv
  simp only [zero, mul_zero, sum_const_zero, lt_self_iff_false] at h

end OMA.R_arxiv_2605_12793_R1_H4_R1
