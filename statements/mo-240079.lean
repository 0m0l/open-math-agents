import Mathlib

/-!
Source: https://mathoverflow.net/questions/240079
Credit: @Kay0k1

Exact mathematical content for the once-punctured torus family S * T^k in SL(2, Z),
where S = !![0, -1; 1, 0] is the flip and T = !![1, 1; 0, 1] is the shear.
For every integer k with |k| >= 3, M_k = S * T^k is hyperbolic (Anosov, inducing a
pseudo-Anosov map on the once-punctured torus) with det = 1, tr = k, characteristic
polynomial X^2 - k*X + 1, exact stretch factor lambda_k = (|k| + sqrt(k^2 - 4))/2 > 1,
positive topological entropy log(lambda_k) > 0, and the Gaussian integral evaluated at
the discriminant a = tr(M_k)^2 - 4 = k^2 - 4 > 0 satisfies
integral x : Real, exp (-a * x^2) = sqrt (pi / a).
-/

namespace OMA.S_mo_240079

/-- The modular flip matrix S = [[0, -1], [1, 0]]. -/
def matS : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The modular shear matrix T = [[1, 1], [0, 1]]. -/
def matT : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- The pseudo-Anosov family M_k = S * T^k on the once-punctured torus. -/
def matST (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  matS * !![1, k; 0, 1]

/-- Stretch factor (dilatation) of M_k for |k| >= 3. -/
noncomputable def stretchFactor (k : ℤ) : ℝ :=
  (|(k : ℝ)| + Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2

/-- For every integer k with |k| >= 3, M_k = S * T^k lies in SL(2, Z), has trace k,
    its stretch factor lambda_k > 1 satisfies the characteristic equation
    lambda^2 - |k|*lambda + 1 = 0 with positive entropy log(lambda_k) > 0,
    and the 1D Gaussian integral at the discriminant d = (tr M_k)^2 - 4 equals sqrt(pi / d). -/
theorem main :
    ∀ k : ℤ, 3 ≤ |k| →
      (matST k).det = 1 ∧
      (matST k).trace = k ∧
      1 < stretchFactor k ∧
      0 < Real.log (stretchFactor k) ∧
      (stretchFactor k) ^ 2 - |(k : ℝ)| * stretchFactor k + 1 = 0 ∧
      (stretchFactor k)⁻¹ = (|(k : ℝ)| - Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2 ∧
      (∫ x : ℝ, Real.exp (-((((matST k).trace : ℝ) ^ 2 - 4) * x ^ 2))) =
        Real.sqrt (Real.pi / (((matST k).trace : ℝ) ^ 2 - 4)) := by
  sorry

end OMA.S_mo_240079
