import Mathlib

/-!
# Hardness of counting local maxima of a Gaussian mixture

Source: https://mathoverflow.net/questions/43335 (r a)
Credit: @RiverMint78

We give an explicit many-one reduction from binary PARTITION to deciding
whether a Gaussian mixture has at least two distinct local maxima.
The dimension is part of the input. Local maxima use the ordinary
nonstrict definition on the whole Euclidean space.

We specify a mixture by a positive sum of exponentials of strictly concave
quadratics, up to a common normalizing factor. Coefficients of the expanded
quadratics and the positive multipliers are rational. This convention
specifies the unnormalized density exactly. It does not require rational
mixing probabilities in a list of individually normalized Gaussians.

Indeed, expanding cosh gives two terms per coordinate with exponents
  -(d ‖x‖₂² + (a·x)² + (1-c) xᵢ²)/2 ± xᵢ
and multiplier 1/2. The remaining term has exponent
  -((d+D) ‖x‖₂² + (a·x)²)/2
and multiplier b. We include positivity of all precision parameters in
the conclusion. The common factor used for normalization has no effect on
the local maxima. For n input integers, all 2n+1 quadratics are specified
below by sums, products, and a fixed number of rational operations on n
and 1 + ∑ aᵢ. Thus even the dense representation has polynomial size and
is computable in polynomial time in the binary input length.
-/

namespace OMA.S_mo_43335

noncomputable section

def Balanced {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ s : Fin n → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, (a i : ℤ) * s i = 0

structure Coeff where
  c : ℝ
  d : ℝ
  D : ℝ
  b : ℝ

def parameters {n : ℕ} (a : Fin n → ℕ) : Coeff :=
  let e : ℝ := 1 / (256 * (n : ℝ) * (1 + ∑ i, (a i : ℝ))^2)
  let c : ℝ := e / (1000 * (n : ℝ))
  let d : ℝ := c / (2 * (n : ℝ))
  let D : ℝ := 4 * (1 + e) / (3 * (n : ℝ) * c)
  ⟨c, d, D, c / (2 * (D + d))⟩

def mixture {n : ℕ} (p : Coeff) (a : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  let S := ∑ i, (x i)^2
  let U := (∑ i, (a i : ℝ) * x i)^2
  Real.exp (-(p.d*S + U)/2) *
    ((∑ i, Real.exp (-(1-p.c)*(x i)^2/2) * Real.cosh (x i)) +
      p.b * Real.exp (-p.D*S/2))

theorem main : ∀ (n : ℕ), 0 < n → ∀ a : Fin n → ℕ,
    let p := parameters a
    let f := mixture p a
    (0 < p.c ∧ p.c < 1 ∧ 0 < p.d ∧ 0 < p.D ∧ 0 < p.b) ∧
    (Balanced a ↔ ∃ x y, x ≠ y ∧ IsLocalMax f x ∧ IsLocalMax f y) := by
  sorry

end
end OMA.S_mo_43335
