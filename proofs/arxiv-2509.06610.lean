import OMAStatements.S_arxiv_2509_06610
import Mathlib

-- Credit: @Oceanswave
-- The two entropy factors differ by the sum of the centered eigenvalues,
-- which vanishes by the prescribed trace. A non-isotropic direction makes
-- the common factor strictly positive, so it may be cancelled.
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ pos trace neq hp hμ hτ
  let a := ∑ i, (1 / ev i - 1)
  let b := ∑ i, (1 / ev i - 1)^2 * ev i
  have same : b = a := by
    have term (i) : (1/ev i-1)^2*ev i = (1/ev i-1)+(ev i-1) := by
      field_simp [(pos i).ne'];ring
    dsimp only [b,a]
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,trace]
    norm_num
  have positive : 0 < b := by
    obtain ⟨j,hj⟩ := neq
    have diff : 1/ev j-1 ≠ 0 := by
      intro h
      apply hj
      have hh : 1/ev j = 1 := by linarith
      have := (div_eq_iff (pos j).ne').mp hh
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (pos i).le)
      ⟨j,Finset.mem_univ j,mul_pos (sq_pos_of_ne_zero diff) (pos j)⟩
  change -(p/(2*μ))*a = -(1/τ)*b ↔ τ=2*μ/p
  rw [←same,mul_left_inj' positive.ne',neg_inj]
  constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
