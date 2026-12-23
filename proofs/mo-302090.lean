import OMAStatements.S_mo_302090

open OMA.S_mo_302090

namespace OMA.P_mo_302090

open MeasureTheory


lemma chain {n m : ℕ} (f : E n → ℝ) (hf : Differentiable ℝ f) (L : E m →L[ℝ] E n)
    (x : E n) (θ u : E m) :
    fderiv ℝ (fun a => f (x - L a)) θ u = - fderiv ℝ f (x - L θ) (L u) := by
  have h1 : HasFDerivAt (fun a : E m => x - L a) (0 - L) θ :=
    (hasFDerivAt_const x θ).sub L.hasFDerivAt
  have h2 : HasFDerivAt (fun a => f (x - L a)) ((fderiv ℝ f (x - L θ)).comp (0 - L)) θ :=
    (hf (x - L θ)).hasFDerivAt.comp θ h1
  rw [h2.fderiv]
  simp

lemma part1 {n m : ℕ} (f : E n → ℝ) (hf : Differentiable ℝ f) (L : E m →L[ℝ] E n)
    (θ u v : E m) : parameterForm f L θ u v = spatialForm f (L u) (L v) := by
  unfold parameterForm spatialForm
  simp_rw [chain f hf L, neg_mul_neg]
  exact integral_sub_right_eq_self
    (fun y => fderiv ℝ f y (L u) * fderiv ℝ f y (L v) / f y) (L θ)

end OMA.P_mo_302090

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  refine ⟨fun n m f hf L θ u v => OMA.P_mo_302090.part1 f hf L θ u v, ?_⟩
  intro n f hf b hint θ
  simp only [OMA.P_mo_302090.part1 f hf, ContinuousLinearMap.id_apply, spatialForm, ← sq]
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
  congr 1
  funext x
  rw [Finset.sum_div]
