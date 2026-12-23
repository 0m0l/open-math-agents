import Mathlib

/-!
# Random matrices with exact limiting Wigner spacing density

Alex R. asks for a growing random matrix ensemble whose probability of an empty
eigenvalue interval has the Wigner surmise as its second derivative in the limit.
We exhibit the spin n/2 Hamiltonian of dimension n+1 in an isotropic Gaussian field with an
independent Gaussian scalar shift. The same limit holds for every fixed left
endpoint of the interval.

Source: https://mathoverflow.net/questions/182477
-/

open Set Filter MeasureTheory Real ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace OMA.S_mo_182477
noncomputable section

def fieldVariance : ℝ≥0 := ⟨2 / Real.pi, by positivity⟩

def fieldLaw : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun v ↦ ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-(Real.pi/4) * ‖v‖ ^ 2)))

abbrev FieldSpace := EuclideanSpace ℝ (Fin 3)

def gapProbability {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure FieldSpace) (M : FieldSpace → ℝ → Matrix ι ι ℂ) (b s : ℝ) : ℝ :=
  (μ.prod (gaussianReal 0 1)).real {p : FieldSpace × ℝ |
    ¬ ∃ y : ℝ, y ∈ Ioo b (b+s) ∧ (y:ℂ) ∈ spectrum ℂ (M p.1 p.2)}

/-- The spin-(n/2) Hermitian matrix in a three-component real field, with scalar translation. -/
noncomputable def spinPencil (n : ℕ) (t x y z : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  let w (k : Fin (n+1)) : ℂ := (Real.sqrt (n.choose k) : ℝ)
  let b : ℂ := ((x:ℂ) + Complex.I * y) / 2
  fun i j =>
    (if i = j then (Real.sqrt n * t : ℝ) else 0 : ℂ) +
    (w i)⁻¹ * (
      (if i.val = j.val then ((n:ℂ) - 2*(j.val:ℂ)) * ((z/2:ℝ):ℂ) else 0) +
      (if i.val = j.val+1 then ((n:ℂ) - (j.val:ℂ)) * b else 0) +
      (if i.val+1 = j.val then (j.val:ℂ) * star b else 0)) * w j

/-- The three field coordinates and the independent scalar determine one matrix. -/
def spinSample (n : ℕ) (v : FieldSpace) (t : ℝ) :=
  spinPencil n t (v 0) (v 1) (v 2)

/-- In every matrix dimension the samples are jointly Gaussian and Hermitian, and the field
components have scalar common commutant. Every fixed interval has the stated limiting void
probability, whose second derivative is Wigner’s density. -/
theorem main :
    fieldLaw.map WithLp.ofLp = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 fieldVariance) ∧
    (∀ n v t, (spinSample n v t).IsHermitian) ∧
    (∀ n, HasGaussianLaw (E := Fin (n+1) → Fin (n+1) → ℂ)
      (fun (p : FieldSpace × ℝ) i j => spinSample n p.1 p.2 i j)
      (fieldLaw.prod (gaussianReal 0 1))) ∧
    (∀ (n : ℕ) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ),
      Commute B (spinPencil n 0 1 0 0) → Commute B (spinPencil n 0 0 0 1) →
        ∃ c : ℂ, B = c • 1) ∧
    ∃ E : ℝ → ℝ, (∀ (b s : ℝ), 0 ≤ s →
      Tendsto (fun n => gapProbability fieldLaw (spinSample n) b s) atTop (𝓝 (E s))) ∧
      (∀ s : ℝ, 0 ≤ s → E s = 1 - ∫ x in (0:ℝ)..s, Real.exp (-(Real.pi / 4) * x^2)) ∧
      ∀ (s : ℝ), 0 < s → HasDerivAt E (-Real.exp (-(Real.pi / 4) * s^2)) s ∧
        HasDerivAt (deriv E) ((Real.pi / 2) * s * Real.exp (-(Real.pi / 4) * s^2)) s := by sorry

end
end OMA.S_mo_182477
