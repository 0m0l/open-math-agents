import OMAStatements.S_mo_253296

open OMA.S_mo_253296

theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ
  dsimp only
  let A := G.adjMatrix R
  change (_ * A * _ = _) ∧ (_ * A = A * _ ↔ _)
  have left : σ.permMatrix R * A = A.submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ A
  have right : A * σ.permMatrix R = A.submatrix id σ.symm :=
    PEquiv.mul_toMatrix_toPEquiv A σ
  constructor
  · rw [left, Matrix.transpose_permMatrix]
    change A.submatrix σ id * (σ⁻¹ : Equiv.Perm V).toPEquiv.toMatrix = _
    rw [PEquiv.mul_toMatrix_toPEquiv]
    ext u v
    change A (σ u) (σ v) = (G.comap σ).adjMatrix R u v
    rfl
  · rw [left, right]
    have entry (u v : V) : (A u v = A (σ u) (σ v)) ↔
        (G.Adj u v ↔ G.Adj (σ u) (σ v)) := by
      simp only [A, SimpleGraph.adjMatrix_apply]
      by_cases h₁ : G.Adj u v <;> by_cases h₂ : G.Adj (σ u) (σ v) <;>
        simp [h₁, h₂]
    constructor
    · intro h u v
      have e := congrArg (fun M : Matrix V V R => M u (σ v)) h
      change A (σ u) (σ v) = A u (σ.symm (σ v)) at e
      rw [σ.symm_apply_apply] at e
      exact (entry u v).mp e.symm
    · intro h
      ext u v
      change A (σ u) v = A u (σ.symm v)
      have e := (entry u (σ.symm v)).mpr (h u (σ.symm v))
      rw [σ.apply_symm_apply] at e
      exact e.symm
