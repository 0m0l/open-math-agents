import OMAStatements.S_arxiv_1908_00806
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_1908_00806

private lemma shiftExponent {N : ℕ} (h : ℂ) (hh : h ≠ 0) (I : Finset (Fin N)) (z : Fin N → ℂ) :
    gaussianExponent h (shift h I z) = gaussianExponent h z + ((∑ i ∈ I, z i) + I.card * (h / 2)) := by
  classical
  unfold gaussianExponent shift
  have e (i : Fin N) : (z i + (if i ∈ I then h else 0)) ^ 2 / (2*h) = z i ^ 2 / (2*h) + (if i ∈ I then z i + h/2 else 0) := by
    by_cases hi : i ∈ I
    · simp only [hi, if_true]; field_simp; ring
    · simp [hi]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  classical
  intro N h hh a ha1 haN k f z
  unfold differenceOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hc : I.card = a := Finset.mem_powersetCard_univ.mp hI
  have e : (∏ i ∈ I, Complex.exp (z i)) ^ k = Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) * gaussian h (shift h I z) ^ k := by
    unfold gaussian
    rw [← Complex.exp_sum, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, shiftExponent h hh, hc]
    congr 1
    push_cast
    ring
  rw [e]
  simp only [zpow_zero, one_mul]
  ring
