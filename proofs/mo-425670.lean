import OMAStatements.S_mo_425670
import Mathlib
theorem OMA.W268.aux_mulVec {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin v = Sum.elim v (A.mulVec v) := by
  ext i
  rcases i with i | i <;> simp [Matrix.fromRows_mulVec]

theorem OMA.W268.aux_inj {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Function.Injective (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin := by
  intro v w h
  rw [OMA.W268.aux_mulVec, OMA.W268.aux_mulVec] at h
  funext i
  exact congrFun h (Sum.inl i)

theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  constructor
  · unfold OMA.S_mo_425670.colSpace
    rw [LinearMap.finrank_range_of_inj (OMA.W268.aux_inj A)]
    simp
  · intro h
    have key : ∀ v : Fin k → ℝ, A.mulVec v = B.mulVec v := by
      intro v
      have hv : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin v ∈
          OMA.S_mo_425670.colSpace B := by
        rw [← h]; exact LinearMap.mem_range_self _ v
      obtain ⟨w, hw⟩ := hv
      rw [OMA.W268.aux_mulVec, OMA.W268.aux_mulVec] at hw
      have hwv : w = v := by
        funext i; exact congrFun hw (Sum.inl i)
      subst hwv
      funext i
      exact (congrFun hw (Sum.inr i)).symm
    exact Matrix.toLin'.injective (LinearMap.ext key)
