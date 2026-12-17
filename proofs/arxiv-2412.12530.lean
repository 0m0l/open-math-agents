import OMAStatements.S_arxiv_2412_12530
import Mathlib

open OMA.S_arxiv_2412_12530 in
lemma oma2412_hk (lam : ℝ) :
    kink lam = fun y => lam * (Real.sinh (lam * y) / Real.cosh (lam * y)) := by
  funext y
  simp [kink, Real.tanh_eq_sinh_div_cosh]

open OMA.S_arxiv_2412_12530 in
lemma oma2412_hd (lam x : ℝ) :
    HasDerivAt (kink lam) (lam ^ 2 / Real.cosh (lam * x) ^ 2) x := by
  have hl : HasDerivAt (fun y : ℝ => lam * y) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h1 := hl.sinh
  have h2 := hl.cosh
  have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
  have hcs := Real.cosh_sq (lam * x)
  have h := (h1.div h2 hc).const_mul lam
  rw [oma2412_hk]
  refine h.congr_deriv ?_
  rw [show Real.cosh (lam * x) * lam * Real.cosh (lam * x) -
      Real.sinh (lam * x) * (Real.sinh (lam * x) * lam) = lam by linear_combination lam * hcs]
  ring

open OMA.S_arxiv_2412_12530 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12530.main := by
  intro lam hlam
  constructor
  · funext x
    have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hS : Real.sinh (lam * x) ^ 2 = Real.cosh (lam * x) ^ 2 - 1 := by
      linear_combination -(Real.cosh_sq (lam * x))
    simp only [miuraMinus, Pi.zero_apply]
    rw [(oma2412_hd lam x).deriv, oma2412_hk]
    beta_reduce
    rw [mul_pow, div_pow, hS]
    field_simp
    ring
  · funext x
    have hc : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hS : Real.sinh (lam * x) ^ 2 = Real.cosh (lam * x) ^ 2 - 1 := by
      linear_combination -(Real.cosh_sq (lam * x))
    simp only [miuraPlus, soliton]
    rw [(oma2412_hd lam x).deriv, oma2412_hk]
    beta_reduce
    rw [mul_pow, div_pow, hS]
    field_simp
    ring
