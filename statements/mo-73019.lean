import Mathlib

/-!
# Certified approximation of Mercer eigenfunctions through three derivatives

Tom LaGatta, https://mathoverflow.net/questions/73019 (CC BY-SA).
Formalization and error certificate by @thomasharvey94.
Nyström reconstruction is classical; see Atkinson,
https://doi.org/10.1137/0712020.

On a rectangle take normalized uniform measure; a rectangular midpoint mesh
approximates a smooth covariance kernel by its values at the cell centers.
Here k and kh are the exact and approximate integral operator rows. A kernel
sup error eta implies an induced operator error eta. At every location the
ten rows are the original kernel and its nine mixed partials of positive
order at most three. The approximate rows keep the output location free
and replace only the variable of integration by its cell center.

The computable separation hypothesis can be checked from the finite symmetric
cell matrix by taking sep=G-eta, where G>2 eta is the nearest distance from the
target eigenvalue theta to another numerical eigenvalue or zero. Min-max and
the spectral theorem identify the true unit eigenfunction f, its eigenvalue
lam and the displayed separation on its orthogonal complement. Polarity is
fixed by nonnegative inner product. The theorem proves the integral-operator
error estimate internally and then controls all ten derivative reconstruction
errors uniformly. The bound applies to each separated positive eigenvalue
and tends to zero as the grid and row errors vanish at fixed spectral gap.
The probability normalization avoids unnecessary factors of rectangle area.
-/
open scoped InnerProductSpace ENNReal
open MeasureTheory Real
noncomputable section
namespace OMA.S_mo_73019


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E




abbrev State {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

/-- A row represents the kernel, or one of its partial derivatives in
the output variable, as a square-integrable function of the integration variable. -/
def observe {X : Type*} [MeasurableSpace X] {μ : Measure X} (k v : State μ) : ℝ :=
  ∫ y, k y * v y ∂μ


theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A B : Op (State μ)) (k kh : X → State μ)
    (rows approx : Fin 10 → X → State μ) (q f : State μ)
    (theta lam eta sep : ℝ) (M e : Fin 10 → ℝ)
    (nonneg : 0≤eta) (bound : ∀ x, ∀ᵐ y ∂μ, |k x y-kh x y|≤eta)
    (hA : ∀ v, ∀ᵐ x ∂μ, A v x=observe (k x) v)
    (hB : ∀ v, ∀ᵐ x ∂μ, B v x=observe (kh x) v)
    (unitq : ‖q‖=1) (unitf : ‖f‖=1) (sign : 0≤⟪q,f⟫_ℝ)
    (mode : B q=theta • q) (truth : A f=lam • f)
    (sa : ∀ u v, ⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)
    (hs : 0<sep) (gap : ∀ w, ⟪w,f⟫_ℝ=0 → sep*‖w‖ ≤ ‖A w-theta • w‖)
    (evalErr : |lam-theta|≤eta) (ht : eta<theta)
    (hM : ∀ a, 0≤M a) (he : ∀ a, 0≤e a)
    (size : ∀ a x, ∀ᵐ y ∂μ, |rows a x y|≤M a)
    (modulus : ∀ a x, ∀ᵐ y ∂μ, |approx a x y-rows a x y|≤e a),
    ‖q-f‖ ≤ 2*eta/sep ∧ ∀ a x,
      |observe (approx a x) q/theta-observe (rows a x) f/lam| ≤
        (e a+M a*(2*eta/sep))/theta + M a*eta/(theta*(theta-eta)) := by
  sorry

end OMA.S_mo_73019
