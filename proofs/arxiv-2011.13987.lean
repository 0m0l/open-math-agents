import OMAStatements.S_arxiv_2011_13987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ h J hJ
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hμ : (fun _ : Fin d₂ => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, h⟩
    simp at this
  have h1 := hJ _ hμ
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    Odd.neg_pow hodd] at h2
  have hs : (0 : ℝ) < ∑ i : Fin d₂, (1 : ℝ) ^ 2 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact_mod_cast h
  nlinarith [mul_self_nonneg (J fun _ => (1 : ℝ)).det, pow_pos hs d₁]
