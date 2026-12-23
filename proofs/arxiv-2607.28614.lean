import OMAStatements.S_arxiv_2607_28614

-- Problem: Equilibrium of the renewal-time drift
-- Upstream: formal-conjectures statements/arxiv-2607.28614.lean:0 (declaration OMA.S_arxiv_2607_28614.main)
-- Credit: @Faisven22

open OMA.S_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hts : t + s ≠ 0 := by linarith
  have hden : t + s - (2 * p - 1) * t ≠ 0 := by
    have hp1 : p ≤ 1 := hp.2
    nlinarith
  simp only [funext_iff, Fin.forall_fin_two, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, driftMatrix, driftOffset, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.of_apply,
    Matrix.cons_val']
  constructor
  · rintro ⟨h0, h1⟩
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hden]
      have h0' : ((2 * p - 1) * t - (t + s)) * x 0 + (2 * l - 1) * t * s = 0 := by
        have := congrArg (fun r => r * (t + s)) h0
        field_simp [hts] at this
        linarith
      linarith
    refine ⟨hx0, ?_⟩
    rw [hx0] at h1
    have hx1 : x 1 = (2 * p - 1) * s / (t + s) *
        ((2 * l - 1) * t * s / (t + s - (2 * p - 1) * t)) +
        (2 * l - 1) * s ^ 2 / (t + s) := by linarith
    rw [hx1]
    field_simp [hts, hden]
    ring
  · rintro ⟨hx0, hx1⟩
    rw [hx0, hx1]
    constructor <;> (field_simp [hts, hden]; ring)
