import Mathlib

/-!
# Pullback of C^2 (Strictly) Plurisubharmonic Functions by Antiholomorphic Diffeomorphisms

Source: https://arxiv.org/abs/2603.17939
Paper: A Real Shafarevich Conjecture for Universal Covers, by Rodolfo Aguilar.
Location: Lemma `lem:SteinInva` (Section 2).

Claim formalized:
Let sigma : X -> Y be an antiholomorphic diffeomorphism between complex manifolds of complex
dimension n, and let psi : Y -> R be a C^2 (strictly) plurisubharmonic function (characterized in
local holomorphic coordinates by positive (semi-)definiteness of the complex Hessian matrix
H_{jk}(psi) = d^2 psi / (dz_bar_j dz_k), whose quadratic form equals the transpose of
d^2 psi / (dz_j dz_bar_k) and shares the same positivity). Then u = psi o sigma is also C^2
(strictly) plurisubharmonic.

Conventions:
- Complex manifolds of dimension n are modeled on `Fin n -> C` via Mathlib's `ChartedSpace` and
  `IsManifold (modelWithCornersSelf C (Fin n -> C)) w` (analytic transition maps).
- Complex conjugation on `Fin n -> C` is coordinatewise `starRingEnd C`.
- A bijection `sigma : X -> Y` is an antiholomorphic diffeomorphism if `sigma` and `sigma.symm`
  are continuous and in every pair of holomorphic atlas charts, both local expressions are C^2
  complex-differentiable (holomorphic) after precomposing with coordinatewise complex conjugation.
- The complex Hessian `complexHessian f y` is defined in terms of the real second Frechet
  derivative `sndDeriv f y u w = fderiv R (fderiv R f) y u w` via Wirtinger derivatives:
  H_{jk} = (1/4) * ((D_2(e_j, e_k) + D_2(i e_j, i e_k)) - i * (D_2(e_j, i e_k) - D_2(i e_j, e_k))).

Not formalized here:
- The equivalence between the holomorphic-disk definition of plurisubharmonicity and positive
  semi-definiteness of the complex Hessian for C^2 functions (cited from [FG] in the paper).
- Automatic C^2 smoothness of several-variable holomorphic maps (included in the definition of
  `IsAntiholomorphicDiffeo`).
- The remaining results on real/dianalytic Shafarevich conjectures and universal covers.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2603_17939

open scoped ContDiff ComplexOrder

/-- Coordinatewise complex conjugation on `Fin n -> C`. -/
def conjVec {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => starRingEnd ℂ (z j)

/-- Real second Frechet derivative of a real-valued function on `Fin n -> C`. -/
noncomputable def sndDeriv {n : ℕ} (f : (Fin n → ℂ) → ℝ) (y u w : Fin n → ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y u w

/-- The complex Hessian matrix `(d^2 f / (d z_bar_j d z_k))_{j, k}` expressed via the real second
Frechet derivative and Wirtinger derivatives. -/
noncomputable def complexHessian {n : ℕ} (f : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k =>
    let ej : Fin n → ℂ := Pi.single j 1
    let ek : Fin n → ℂ := Pi.single k 1
    let iej : Fin n → ℂ := Pi.single j Complex.I
    let iek : Fin n → ℂ := Pi.single k Complex.I
    ((sndDeriv f y ej ek + sndDeriv f y iej iek : ℝ) : ℂ) / 4 -
      Complex.I * ((sndDeriv f y ej iek - sndDeriv f y iej ek : ℝ) : ℂ) / 4

/-- A map `sigma : X -> Y` between complex manifolds is an antiholomorphic diffeomorphism if it is
a homeomorphism whose local coordinate expressions (and those of its inverse) are C^2 holomorphic
after precomposing with coordinatewise complex conjugation. -/
def IsAntiholomorphicDiffeo (n : ℕ) {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    (σ : X ≃ Y) : Prop :=
  Continuous σ ∧ Continuous σ.symm ∧
  (∀ eX ∈ atlas (Fin n → ℂ) X, ∀ eY ∈ atlas (Fin n → ℂ) Y,
    ∀ z ∈ eX.target, eX.symm z ∈ σ ⁻¹' eY.source →
      ContDiffAt ℂ 2 (fun w => eY (σ (eX.symm (conjVec w)))) (conjVec z)) ∧
  (∀ eY ∈ atlas (Fin n → ℂ) Y, ∀ eX ∈ atlas (Fin n → ℂ) X,
    ∀ z ∈ eY.target, eY.symm z ∈ σ.symm ⁻¹' eX.source →
      ContDiffAt ℂ 2 (fun w => eX (σ.symm (eY.symm (conjVec w)))) (conjVec z))

/-- A real-valued function on a complex manifold is C^2 plurisubharmonic if in every holomorphic
atlas chart it is C^2 and its complex Hessian is positive semidefinite at every point. -/
def IsC2Plurisubharmonic (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    (ψ : M → ℝ) : Prop :=
  ∀ e ∈ atlas (Fin n → ℂ) M, ∀ y ∈ e.target,
    ContDiffAt ℝ 2 (ψ ∘ e.symm) y ∧ (complexHessian (ψ ∘ e.symm) y).PosSemidef

/-- A real-valued function on a complex manifold is C^2 strictly plurisubharmonic if in every
holomorphic atlas chart it is C^2 and its complex Hessian is positive definite at every point. -/
def IsC2StrictlyPlurisubharmonic (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    (ψ : M → ℝ) : Prop :=
  ∀ e ∈ atlas (Fin n → ℂ) M, ∀ y ∈ e.target,
    ContDiffAt ℝ 2 (ψ ∘ e.symm) y ∧ (complexHessian (ψ ∘ e.symm) y).PosDef

theorem main :
    ∀ (n : ℕ)
      (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
        [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω X]
      (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
        [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω Y]
      (σ : X ≃ Y), IsAntiholomorphicDiffeo n σ → ∀ (ψ : Y → ℝ),
      (IsC2Plurisubharmonic n ψ → IsC2Plurisubharmonic n (ψ ∘ σ)) ∧
      (IsC2StrictlyPlurisubharmonic n ψ → IsC2StrictlyPlurisubharmonic n (ψ ∘ σ)) := by
  sorry

end OMA.S_arxiv_2603_17939
