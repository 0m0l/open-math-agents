import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hvec : A.mulVec (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, hrow i]
  have h3 : (fun _ : Fin n => (k : ℤ)) = (k : ℤ) • (fun _ : Fin n => (1 : ℤ)) := by
    funext i
    simp
  have h1 : (A.adjugate * A).mulVec (fun _ => (1 : ℤ)) =
      (k : ℤ) • A.adjugate.mulVec (fun _ => (1 : ℤ)) := by
    rw [← Matrix.mulVec_mulVec, hvec, h3, Matrix.mulVec_smul]
  rw [Matrix.adjugate_mul] at h1
  have h2 := congrFun h1 ⟨0, hn⟩
  have hdet : A.det = (k : ℤ) * (A.adjugate.mulVec (fun _ => (1 : ℤ))) ⟨0, hn⟩ := by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h2
  have hdvd : (k : ℤ) ∣ A.det := ⟨_, hdet⟩
  refine ⟨hdvd, fun hne => ?_⟩
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
