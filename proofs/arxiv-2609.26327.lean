import OMAStatements.S_arxiv_2609_26327

open OMA.S_arxiv_2609_26327

/-- Fold derivatives and the two bifurcation-locus identities of Lemmas 2 and 4 and Corollary 5. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327.main := by
  intro δ β₂ γ₂ α₂ γ₁ β₁ α₁ hd hB hg ha hj
  have hx : γ₂ ≠ 0 := hg.ne'
  have hy : β₂ ≠ 0 := hB.ne'
  have hd' : δ + 1 / 2 ≠ 0 := by positivity
  have hd'' : 2 * δ + 1 ≠ 0 := by positivity
  -- Differentiate once as a function, so its derivative can also be evaluated at the fold.
  have df : deriv (fun m => f δ β₂ γ₂ m (β₂ / (4*γ₂))) =
      fun m => 3*β₂*m^2 + 2*β₂*(δ-1)*m + β₂/4 - β₂*δ := by
    funext m
    simp (disch := fun_prop) [f]
    field_simp
    ring
  refine ⟨⟨?_, ?_, ?_, by positivity, ?_, by positivity⟩, ⟨?_, fun h h' => ?_⟩, ?_⟩
  · unfold f; field_simp; ring
  · rw [df]; ring
  · simp (disch := fun_prop) [f]; ring
  · rw [df]
    simp (disch := fun_prop); ring
  · unfold snBeta; field_simp; ring
  · unfold H at h h'
    simp (disch := first | fun_prop | positivity) at h'
    rw [eq_div_iff (by positivity)]
    -- Eliminate the supply term from H = 0 and its derivative at the fold.
    linear_combination (-4 : ℝ)*h + (4*(1/2+δ))*h'
  · unfold H
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · rw [h]; field_simp; ring
