import Mathlib

namespace OMA.S_mo_134019

def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

def orthant {n : ℕ} (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 < signVal (σ i) * x i}

noncomputable def integrand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) +
    (∑ i : Fin n, b i * x i) - ∑ i : Fin n, |x i|)

noncomputable def orthantIntegrand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (σ : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) +
    ∑ i : Fin n, (b i - signVal (σ i)) * x i)

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      MeasureTheory.Integrable (integrand A b) MeasureTheory.volume →
      ∫ x : Fin n → ℝ, integrand A b x =
        ∑ σ : Fin n → Bool, ∫ x in orthant σ, orthantIntegrand A b σ x := by
  sorry

end OMA.S_mo_134019
