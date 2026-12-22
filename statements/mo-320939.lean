import Mathlib
/-! # Properties of Direct Integral
https://mathoverflow.net/questions/320939

Test (4) for the infinite cyclic group and the direct integral target itself.
On the arc parametrized by [0,1], the generator acts by exp(ix). A fiber
intertwiner from a character line is identified with its value at 1.
We test even the underlying bijection implied by a vector space isomorphism.
-/
namespace OMA.S_mo_320939
open MeasureTheory
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
noncomputable abbrev V := Lp ℂ 2 μ
noncomputable def χ (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
noncomputable def U (f : V) : V := MemLp.toLp (fun x => χ x * f x) (by
  apply (Lp.memLp f).of_le
  · exact (Continuous.aestronglyMeasurable (by unfold χ; fun_prop : Continuous χ)).mul (Lp.memLp f).1
  · filter_upwards with x
    simp [χ, Complex.norm_exp])
noncomputable def Sections := {s : Lp V 2 μ // ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, χ y * s x y = χ x * s x y}
noncomputable def Comm := {T : V →L[ℂ] V // ∀ f, T (U f) = U (T f)}
theorem main : Nonempty (Sections ≃ Comm) := by sorry
end OMA.S_mo_320939
