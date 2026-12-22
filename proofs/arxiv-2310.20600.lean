import OMAStatements.S_arxiv_2310_20600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have hL : (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card =
      ∏ i ∈ S, (q i ^ e i * (1 + 1 / q i) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hL, ge_iff_le, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro i _
    norm_num
  · intro i hi
    have hq1 := hq i hi
    have hqe : q i ≤ q i ^ e i := le_self_pow₀ (by linarith) (by have := he i hi; omega)
    have hpos : 0 < 1 + 1 / q i := by positivity
    have h1 : q i * (1 + 1 / q i) = q i + 1 := by
      field_simp
    have h2 : q i * (1 + 1 / q i) ≤ q i ^ e i * (1 + 1 / q i) :=
      mul_le_mul_of_nonneg_right hqe hpos.le
    linarith
