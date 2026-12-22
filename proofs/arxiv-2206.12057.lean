import OMAStatements.S_arxiv_2206_12057

-- Problem: arxiv-2206.12057
-- Statement: statements/arxiv-2206.12057.lean (declaration OMA.S_arxiv_2206_12057.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

set_option maxHeartbeats 20000000 in
theorem OMA.aux_key (t s w : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) (hw : w = (-1 + s) / 2) :
    (OMA.S_arxiv_2206_12057.adoMatrix t s) ^ 3 = -w • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (w / t ^ 2 - 1 + t ^ 2) • (OMA.S_arxiv_2206_12057.adoMatrix t s) ^ 2 +
      (w / t ^ 2 - w + t ^ 2) • (OMA.S_arxiv_2206_12057.adoMatrix t s) := by
  subst hw
  have h3 : s ^ 3 = -3 * s := by linear_combination s * hs
  have h4 : s ^ 4 = 9 := by linear_combination (s^2 - 3) * hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, OMA.S_arxiv_2206_12057.adoMatrix] <;>
    field_simp <;> ring_nf <;> simp only [hs, h3] <;> ring_nf

theorem OMA.aux_rad : OMA.S_arxiv_2206_12057.radical ^ 2 = -3 := by
  unfold OMA.S_arxiv_2206_12057.radical
  rw [mul_pow, Complex.I_sq]
  have : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow]; simp
  rw [this]; norm_num

theorem OMA.aux_root : OMA.S_arxiv_2206_12057.root ^ 2 = (-1 + OMA.S_arxiv_2206_12057.radical) / 2 := by
  have h1 : OMA.S_arxiv_2206_12057.root = (1 + OMA.S_arxiv_2206_12057.radical) / 2 := by
    unfold OMA.S_arxiv_2206_12057.root OMA.S_arxiv_2206_12057.radical
    rw [Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [h1]
  have := OMA.aux_rad
  linear_combination (1/4) * this

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  exact OMA.aux_key t _ _ ht OMA.aux_rad OMA.aux_root
