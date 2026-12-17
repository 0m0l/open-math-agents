import OMAStatements.S_arxiv_2101_01961
import Mathlib

open OMA.S_arxiv_2101_01961

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01961.main := by
  rintro ⟨r, ⟨a, b, c⟩, h⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun w : R × R × R => w.2.1) h
  change x₁ ^ 16 = r * x₁ ^ 2 + x₂ ^ 12 * a at h₁
  change 5 * x₁ ^ 15 * x₂ = r * (-(x₁ * x₂)) + x₂ ^ 12 * b at h₂
  have he : (6 : R) * x₁ ^ 16 * x₂ = x₂ ^ 12 * (x₂ * a + x₁ * b) := by
    linear_combination x₂ * h₁ + x₁ * h₂
  let f : R →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom (algebraMap ℚ (Polynomial ℚ))
      (fun i : Bool => if i then Polynomial.X else 1)
  have f₁ : f x₁ = 1 := by simp [f]
  have f₂ : f x₂ = Polynomial.X := by simp [f]
  have hp : (6 : Polynomial ℚ) * Polynomial.X =
      Polynomial.X ^ 12 * f (x₂ * a + x₁ * b) := by
    simpa only [map_mul, map_pow, map_ofNat, f₁, f₂, one_pow, mul_one]
      using congrArg f he
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 1) hp
  norm_num [show (6 : Polynomial ℚ) = Polynomial.C (6 : ℚ) by simp only [map_ofNat],
    Polynomial.coeff_C_mul, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
    Polynomial.coeff_X_pow] at hc
