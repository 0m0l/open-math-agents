import OMAStatements.S_arxiv_2103_11947
import Mathlib

namespace OMA.P_arxiv_2103_11947

open OMA.S_arxiv_2103_11947

lemma term_nat (q θ : ℝ) (n : ℕ) :
    spectralTerm q θ (n : ℤ) =
      ((q : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ^ n := by
  unfold spectralTerm
  rw [Int.natAbs_natCast, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma term_neg (q θ : ℝ) (n : ℕ) :
    spectralTerm q θ (-((n : ℤ) + 1)) =
      ((q : ℂ) * Complex.exp (-((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1) := by
  unfold spectralTerm
  have h1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  rw [h1, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma norm_qexp (q : ℝ) (x : ℂ) (hx : x.re = 0) :
    ‖(q : ℂ) * Complex.exp x‖ = |q| := by
  rw [norm_mul, Complex.norm_exp, hx, Real.exp_zero, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem solution_main : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  set c : ℂ := ((2 * Real.pi * θ : ℝ) : ℂ) with hc
  set w : ℂ := Complex.exp (c * Complex.I) with hw
  set v : ℂ := Complex.exp (-c * Complex.I) with hv
  have hwre : (c * Complex.I).re = 0 := by simp [hc]
  have hvre : (-c * Complex.I).re = 0 := by simp [hc]
  have hnw : ‖(q : ℂ) * w‖ < 1 := by rw [hw, norm_qexp q _ hwre]; exact hq
  have hnv : ‖(q : ℂ) * v‖ < 1 := by rw [hv, norm_qexp q _ hvre]; exact hq
  have hs1 : Summable fun n : ℕ => spectralTerm q θ (n : ℤ) := by
    simp_rw [term_nat]
    exact summable_geometric_of_norm_lt_one hnw
  have hs2 : Summable fun n : ℕ => spectralTerm q θ (-((n : ℤ) + 1)) := by
    simp_rw [term_neg]
    simp_rw [pow_succ]
    exact (summable_geometric_of_norm_lt_one hnv).mul_right _
  have e1 : (∑' n : ℕ, spectralTerm q θ (n : ℤ)) = (1 - q * w)⁻¹ := by
    have : (fun n : ℕ => spectralTerm q θ (n : ℤ)) = fun n => ((q : ℂ) * w) ^ n := by
      funext n; rw [term_nat]
    rw [this, tsum_geometric_of_norm_lt_one hnw]
  have e2 : (∑' n : ℕ, spectralTerm q θ (-((n : ℤ) + 1))) = q * v * (1 - q * v)⁻¹ := by
    have : (fun n : ℕ => spectralTerm q θ (-((n : ℤ) + 1))) =
        fun n => ((q : ℂ) * v) * ((q : ℂ) * v) ^ n := by
      funext n; rw [term_neg, pow_succ']
    rw [this, tsum_mul_left, tsum_geometric_of_norm_lt_one hnv]
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, e1, e2]
  have hwv : w * v = 1 := by
    rw [hw, hv, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hcos : 2 * ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) = w + v := by
    rw [Complex.ofReal_cos, ← hc, hw, hv, Complex.two_cos]
  have h1 : (1 : ℂ) - q * w ≠ 0 := by
    intro h
    have : (q : ℂ) * w = 1 := by linear_combination -h
    rw [this, norm_one] at hnw
    exact lt_irrefl _ hnw
  have h2 : (1 : ℂ) - q * v ≠ 0 := by
    intro h
    have : (q : ℂ) * v = 1 := by linear_combination -h
    rw [this, norm_one] at hnv
    exact lt_irrefl _ hnv
  have hden : (1 : ℂ) - 2 * q * ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) + (q : ℂ) ^ 2
      = (1 - q * w) * (1 - q * v) := by
    linear_combination (-(q : ℂ)) * hcos - (q : ℂ) ^ 2 * hwv
  rw [hden]
  field_simp
  linear_combination (-(q : ℂ) ^ 2) * hwv

end OMA.P_arxiv_2103_11947

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main :=
  OMA.P_arxiv_2103_11947.solution_main
