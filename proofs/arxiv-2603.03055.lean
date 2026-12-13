import OMAStatements.S_arxiv_2603_03055
import Mathlib

open Polynomial
theorem OMA.trunc_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : p ≤ n) :
    (OMA.S_arxiv_2603_03055.truncatedPeriod p).coeff n = 0 := by
  unfold OMA.S_arxiv_2603_03055.truncatedPeriod
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have : j < p := Finset.mem_range.mp hj
  rw [Polynomial.coeff_monomial, if_neg (by omega)]

theorem OMA.hw_coeff (p : ℕ) [Fact p.Prime] :
    (OMA.S_arxiv_2603_03055.legendreHW p).coeff ((p-1)/2) = 1 := by
  unfold OMA.S_arxiv_2603_03055.legendreHW
  simp only
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single ((p-1)/2)]
  · simp [Polynomial.coeff_monomial]
  · intro b _ hb
    rw [Polynomial.coeff_monomial, if_neg hb]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem OMA.hw_natDegree (p : ℕ) [Fact p.Prime] :
    (OMA.S_arxiv_2603_03055.legendreHW p).natDegree = (p-1)/2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold OMA.S_arxiv_2603_03055.legendreHW
    simp only
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have : j < (p-1)/2 + 1 := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · rw [OMA.hw_coeff]; exact one_ne_zero

theorem OMA.param_natDegree (p : ℕ) [Fact p.Prime] :
    (OMA.S_arxiv_2603_03055.parameter p).natDegree = 3 := by
  unfold OMA.S_arxiv_2603_03055.parameter
  compute_degree!

theorem OMA.param_lc (p : ℕ) [Fact p.Prime] :
    (OMA.S_arxiv_2603_03055.parameter p).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, OMA.param_natDegree]
  unfold OMA.S_arxiv_2603_03055.parameter
  simp [Polynomial.coeff_X]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p hfact hp
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hfact.out.odd_of_ne_two (by omega))
  have h1 : ((OMA.S_arxiv_2603_03055.legendreHW p).comp
      (OMA.S_arxiv_2603_03055.parameter p)).coeff ((p-1)/2 * 3) = 1 := by
    have := Polynomial.coeff_comp_degree_mul_degree
      (p := OMA.S_arxiv_2603_03055.legendreHW p)
      (q := OMA.S_arxiv_2603_03055.parameter p) (by rw [OMA.param_natDegree]; norm_num)
    rw [OMA.hw_natDegree, OMA.param_natDegree] at this
    rw [this, Polynomial.leadingCoeff, OMA.hw_natDegree, OMA.hw_coeff, OMA.param_lc]
    simp
  have h0 : (OMA.S_arxiv_2603_03055.truncatedPeriod p).coeff ((p-1)/2 * 3) = 0 :=
    OMA.trunc_coeff p _ (by omega)
  constructor
  · intro h
    rw [h, h0] at h1
    exact zero_ne_one h1
  · intro h
    rw [h, Polynomial.coeff_neg, h0, neg_zero] at h1
    exact zero_ne_one h1
