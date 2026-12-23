import OMAReductions.R_arxiv_2512_17451_R2
import Mathlib
open Finset OMA.S_arxiv_2512_17451
open scoped ENNReal NNReal Classical

private theorem nonneg (β : ℝ≥0) (V : Finset ℤ) (s : Finset (ℤ × ℤ)) :
    0 ≤ weight β V s := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro e _
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem OMA.solution : OMA.R_arxiv_2512_17451_R2.H3 := by
  intro β witness half
  obtain ⟨A,c,hc,exist⟩ := witness
  have sm (v : ℤ) : ∃ r : ℕ, (⨆ n, escapeProbability false β v r n) < c := by
    exact iInf_lt_iff.mp (by rw [half v]; exact hc)
  choose r small using sm
  obtain ⟨n,x,hx,y,far,lower⟩ := exist (A.sup r)
  apply (not_le_of_gt (small x))
  apply le_trans _ (le_iSup (fun n => escapeProbability false β x (r x) n) n)
  apply le_trans lower
  unfold escapeProbability
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun s _ => nonneg β _ s)
  apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => nonneg β _ s)
  intro s hs
  obtain ⟨mem,a,b,ax,by',conn⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem,a,b,ax,by rw [by']; exact lt_of_le_of_lt (le_sup hx) far,conn⟩
