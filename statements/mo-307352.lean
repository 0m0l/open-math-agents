import Mathlib

/-!
# The inclusion U(1) = SO(2) into SL(2,R) is a homotopy equivalence
Source: https://mathoverflow.net/questions/307352
Question 3 of the asker asks why shrinking the structure group SL(2,R) to U(1) = SO(2) does not
change the quantization of the first Chern class.  The reason is that the rotation embedding
`rot : U(1) -> SL(2,R)` is a homotopy equivalence (so it induces isomorphisms on all homotopy
groups and on the cohomology of classifying spaces).  The claim below: `rot` is a group
homomorphism (the standard embedding of the circle as the rotation matrices) and it is a
homotopy equivalence, `U(1) ≃ₕ SL(2,R)`, with `rot` as the forward map.
-/

namespace OMA.S_mo_307352

/-- The rotation matrix attached to a point of the unit circle. -/
noncomputable def rot (z : Circle) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    rw [Matrix.det_fin_two_of]
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    linarith⟩

theorem main : (∀ z w : Circle, rot (z * w) = rot z * rot w) ∧
    ∃ e : ContinuousMap.HomotopyEquiv Circle (Matrix.SpecialLinearGroup (Fin 2) ℝ),
      ∀ z, e z = rot z := by
  sorry

end OMA.S_mo_307352
