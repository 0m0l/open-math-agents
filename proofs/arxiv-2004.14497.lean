import OMAStatements.S_arxiv_2004_14497
import Mathlib

namespace OMA.P_arxiv_2004_14497

open Filter MeasureTheory
open OMA.S_arxiv_2004_14497

theorem weighted_holder {n : ℕ} (a x y : Fin n → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i, a i * (x i * y i) ≤
      (∑ i, a i * x i ^ p) ^ (1 / p) * (∑ i, a i * y i ^ q) ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have key := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => a i ^ (1 / p) * x i) (g := fun i => a i ^ (1 / q) * y i) hpq
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (hx i))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (hy i))
  have e1 : ∀ i, a i * (x i * y i) = (a i ^ (1 / p) * x i) * (a i ^ (1 / q) * y i) := by
    intro i
    have h : a i ^ (1 / p + 1 / q) = a i ^ (1 / p) * a i ^ (1 / q) := by
      apply Real.rpow_add' (ha i)
      rw [one_div, one_div, hpq.inv_add_inv_eq_one]
      norm_num
    rw [one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one] at h
    rw [one_div, one_div]
    calc a i * (x i * y i) = (a i ^ p⁻¹ * a i ^ q⁻¹) * (x i * y i) := by rw [← h]
      _ = _ := by ring
  have e2 : ∀ (r : ℝ) (hr : 0 < r) (z : ℝ) (hz : 0 ≤ z) (i : Fin n),
      (a i ^ (1 / r) * z) ^ r = a i * z ^ r := by
    intro r hr z hz i
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i) _) hz, ← Real.rpow_mul (ha i)]
    rw [one_div_mul_cancel hr.ne', Real.rpow_one]
  simp only [e1]
  simp only [e2 p hp _ (hx _), e2 q hq _ (hy _)] at key
  exact key

theorem bound {n : ℕ} (w u v : Fin n → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * weightedNorm w u p * weightedNorm w v q := by
  have hW : 0 ≤ weightMass w := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
  have h1 : |∑ i, w i * (u i * v i)| ≤ ∑ i, |w i| * (|u i| * |v i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_mul]
  rcases hW.lt_or_eq with hpos | hzero
  · have h2 : ∑ i, |w i| * (|u i| * |v i|) =
        weightMass w * ∑ i, (|w i| / weightMass w) * (|u i| * |v i|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    have h3 := weighted_holder (fun i => |w i| / weightMass w) (fun i => |u i|) (fun i => |v i|)
      p q hpq (fun i => div_nonneg (abs_nonneg _) hW) (fun i => abs_nonneg _)
      (fun i => abs_nonneg _)
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hW
  · have hw0 : ∀ i, |w i| = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).1
        (show ∑ i, |w i| = 0 from hzero.symm) i (Finset.mem_univ _)
      exact this
    have : ∑ i, |w i| * (|u i| * |v i|) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hw0 i, zero_mul]
    rw [this] at h1
    rw [← hzero, zero_mul, zero_mul]
    exact h1

theorem norm_nonneg' {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) : 0 ≤ weightedNorm w u p := by
  unfold weightedNorm
  apply Real.rpow_nonneg
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · exact div_nonneg (abs_nonneg _)
      (Finset.sum_nonneg (fun i _ => abs_nonneg (w i)))
  · exact Real.rpow_nonneg (abs_nonneg _) _

theorem pointwise (C c W A B S : ℝ) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : |S| ≤ W * A * B) (h : C * |c * A * B| < |S|) : C * |c| < |W| := by
  rw [abs_of_nonneg hW]
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB] at h
  by_contra hc'
  have hc := not_lt.mp hc'
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have : W * (A * B) ≤ C * |c| * (A * B) := mul_le_mul_of_nonneg_right hc hAB
  nlinarith

theorem solution_main : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hW ε hε
  obtain ⟨C, hC, hev⟩ := hW ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  exact pointwise C (c n) (weightMass (w n ω)) _ _ _
    (Finset.sum_nonneg (fun i _ => abs_nonneg (w n ω i)))
    (norm_nonneg' _ _ _) (norm_nonneg' _ _ _) (bound _ _ _ p q hpq) hω

end OMA.P_arxiv_2004_14497

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main :=
  OMA.P_arxiv_2004_14497.solution_main
