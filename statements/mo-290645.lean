import Mathlib

/-!
# The top eigenvalue of a uniform symmetric random matrix

Source: https://mathoverflow.net/questions/290645
Credit: @romechenko

The diagonal is zero and the independent entries above the diagonal
have the uniform law on [0,1]. The centered largest eigenvalue tends
to a Gaussian of variance 1/6. The shift 1/6 on top of (n-1)/2 is the
variance-to-mean correction in the Füredi–Komlós theorem.
-/

namespace OMA.S_mo_290645

open Filter MeasureTheory
open scoped BigOperators

abbrev UpperPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def symmetricMatrix {n : ℕ} (u : UpperPair n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if h : i < j then u ⟨(i, j), h⟩
    else if h' : j < i then u ⟨(j, i), h'⟩ else 0

noncomputable def largestEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {t | ∃ v : Fin n → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
    t = ∑ i, ∑ j, v i * A i j * v j}

noncomputable def centeredCDF (n : ℕ) (x : ℝ) : ℝ :=
  (volume (Set.pi Set.univ (fun _ : UpperPair n => Set.Icc (0 : ℝ) 1) ∩
    {u | largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) ≤ x})).toReal

noncomputable def gaussianCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, Real.sqrt (3 / Real.pi) * Real.exp (-3 * t ^ 2)

theorem main :
    ∀ x : ℝ, Tendsto (fun n : ℕ => centeredCDF n x) atTop (nhds (gaussianCDF x)) := by
  sorry

end OMA.S_mo_290645
