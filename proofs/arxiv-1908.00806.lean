import OMAStatements.S_arxiv_1908_00806
import Mathlib

-- Problem: Macdonald operators and quantum Q-systems for classical types
-- Upstream: formal-conjectures statements/arxiv-1908.00806.lean:0 (declaration OMA.S_arxiv_1908_00806.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a ha1 haN k f z
  unfold OMA.S_arxiv_1908_00806.differenceOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I hI => ?_)
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  set P : ℂ := ∏ i ∈ I, Complex.exp (z i) with hP
  set X : ℂ := Complex.exp ((a : ℂ) * h / 2) with hXdef
  set E : ℂ := OMA.S_arxiv_1908_00806.gaussian h z with hE
  have hG : OMA.S_arxiv_1908_00806.gaussian h (OMA.S_arxiv_1908_00806.shift h I z) = E * (P * X) := by
    rw [hE, hP, hXdef]
    unfold OMA.S_arxiv_1908_00806.gaussian OMA.S_arxiv_1908_00806.gaussianExponent
      OMA.S_arxiv_1908_00806.shift
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hterm : ∀ i, (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
        z i ^ 2 / (2 * h) + if i ∈ I then z i + h / 2 else 0 := by
      intro i
      split_ifs
      · field_simp
        ring
      · simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEk : E ^ (-k) * E ^ k = 1 := by
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hE0)]
  have hXk : Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * X ^ k = 1 := by
    rw [hXdef, ← Complex.exp_int_mul, ← Complex.exp_add]
    rw [show -(a : ℂ) * (k : ℂ) * h / 2 + (k : ℂ) * ((a : ℂ) * h / 2) = 0 by ring, Complex.exp_zero]
  simp only []
  rw [hG, zpow_zero, mul_zpow, mul_zpow]
  linear_combination (-(E ^ (-k) * E ^ k * P ^ k * OMA.S_arxiv_1908_00806.weight z I *
      f (OMA.S_arxiv_1908_00806.shift h I z))) * hXk +
    (-(P ^ k * OMA.S_arxiv_1908_00806.weight z I * f (OMA.S_arxiv_1908_00806.shift h I z))) * hEk

