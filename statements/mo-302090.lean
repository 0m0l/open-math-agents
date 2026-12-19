import Mathlib

/-!
# What is the relationship between the Fisher Information and the Fisher Information metric?

Source: https://mathoverflow.net/questions/302090
Credit: @marcusbuffett

For the location model p(θ,x) = f(x − Lθ), the parameter Fisher–Rao
form is the pullback along L of the spatial derivative form of f.
For all translations, the trace of the form is the spatial Fisher
information in any orthonormal coordinate system.
-/

namespace OMA.S_mo_302090

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def parameterForm {n m : ℕ}
    (f : E n → ℝ) (L : E m →L[ℝ] E n) (θ u v : E m) : ℝ :=
  ∫ x : E n,
    fderiv ℝ (fun a => f (x - L a)) θ u *
      fderiv ℝ (fun a => f (x - L a)) θ v / f (x - L θ)

noncomputable def spatialForm {n : ℕ} (f : E n → ℝ) (u v : E n) : ℝ :=
  ∫ x : E n, fderiv ℝ f x u * fderiv ℝ f x v / f x

theorem main :
    (∀ (n m : ℕ) (f : E n → ℝ), Differentiable ℝ f →
      ∀ (L : E m →L[ℝ] E n) (θ u v : E m),
        parameterForm f L θ u v = spatialForm f (L u) (L v)) ∧
    (∀ (n : ℕ) (f : E n → ℝ), Differentiable ℝ f →
      ∀ (b : OrthonormalBasis (Fin n) ℝ (E n)),
      (∀ i, Integrable (fun x => (fderiv ℝ f x (b i)) ^ 2 / f x)) →
      ∀ θ : E n,
        (∑ i, parameterForm f (ContinuousLinearMap.id ℝ (E n)) θ (b i) (b i)) =
          ∫ x : E n, (∑ i, (fderiv ℝ f x (b i)) ^ 2) / f x) := by
  sorry

end OMA.S_mo_302090
