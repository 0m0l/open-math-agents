import OMAStatements.S_mo_459818

open OMA.S_mo_459818 Matrix

-- Expand D v in the standard basis (lemma c), fold the sums back with c, and compare the
-- bilinear map (a, b) mapsto D (g x a) b with its flip on basis vectors via LinearMap.ext_basis.
theorem OMA.solution : type_of% @OMA.S_mo_459818.main := by
  intro n g _ _ x
  have c v j k : fderiv ℝ g x v j k = ∑ s, v s * fderiv ℝ g x (Pi.single s 1) j k := by
    conv_lhs => rw [← (Pi.basisFun ℝ _).sum_repr v]
    simp [Matrix.sum_apply]
  simp [← c, sub_eq_zero, ← col_apply']
  let T := mulVecBilin ℝ ℝ ∘ₗ (fderiv ℝ g x).1 ∘ₗ (g x).mulVecLin
  exact ⟨fun h a b => LinearMap.congr_fun₂ (LinearMap.ext_basis (Pi.basisFun _ _) (Pi.basisFun _ _) fun i k => funext fun j => by simpa [T] using h i j k : T = T.flip) a b, fun h i j k => by simpa using congrFun (h (Pi.single i 1) (Pi.single k 1)) j⟩
