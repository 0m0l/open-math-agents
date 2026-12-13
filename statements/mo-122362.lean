import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order PDE solution methods and the notation for characteristics

Source: https://mathoverflow.net/questions/122362
Credit: @yuanli19960805

The answer by Bazin (https://mathoverflow.net/a/122554) explains the transport
and quasilinear cases. We also treat the fully nonlinear characteristic
equations, variations of the initial data, and the distinction between a
complete integral and a general solution.

* **Differential ratios.** Pulling back dxᵢ along γ gives γᵢ′ dt. Equating
  the ratios dxᵢ/aᵢ prescribes a tangent direction wherever the field is
  nonzero. Cross multiplication handles zero components. The speed factor
  is free, and a change of parameter multiplies the velocity by the derivative
  of the change. Taking the common ratio to be dt fixes the speed factor at
  one. A regular change requires a nonvanishing derivative.
* **Lagrange and Cauchy.** For the quasilinear equation Du(a(x,u)) = b(x,u),
  Lagrange's auxiliary equations describe the curves with velocity (a,b)
  in (x,z) space. A regular zero level F(x,u(x)) = 0 with F_z ≠ 0 solves the
  equation exactly when (a,b) is tangent to that level. Prescribing data
  on an initial section selects the relevant solution. We prove the integral
  formula on a single arc, then the equivalence for a covering family.
  With smooth transverse labels the homogeneous problem has a unique solution
  for each differentiable datum.
* **Complete versus general.** For u_t = 0 the general solution is g(y).
  The two-parameter family ay+b realizes every value and first derivative
  at any given y, yet misses the datum y². Cauchy data can select this
  latter solution just as well.
* **Charpit and Jacobi.** For F(x,z,p) = 0, with p = Du, lift the curve
  to (x,z,p). Writing (A,B,C) for (F_x,F_z,F_p), the characteristic equations
  are x′ = C, z′ = p(C), p′ = −A − Bp. The rule works in any dimension.
  For F = p(a) − b it gives the Lagrange velocity on F = 0. Texts differ
  in naming the higher-dimensional procedure and its complete-integral
  construction. The same curves can be used with or without prescribed data.

In the variation formula ξ, ζ, η are variations of x, z, p with respect to
one label. W is ξ′. Differentiating z′ and F = 0 gives the two input
relations. The contact defect ζ − p(ξ) evolves by multiplication by −B in
its differential equation. Thus compatible initial data stay compatible.
The last implication recovers the PDE at a regular graph projection. It
uses a differentiable graph where available and makes no global existence
claim across intersecting characteristics.
-/

namespace OMA.S_mo_122362

open Filter Topology

abbrev V (n : ℕ) := Fin n → ℝ
abbrev D (n : ℕ) := V n →L[ℝ] ℝ

variable {n : ℕ}

/-- Cross-multiplied differential ratios. This also makes sense if a component
of the vector field is zero. -/
def Parallel (a v : V n) : Prop := ∀ i j, v i * a j = v j * a i

/-- A family of parameterized integral curves covering the domain considered. -/
def Family {Y : Type} (a : V n → V n) (φ : ℝ → Y → V n) : Prop :=
  (∀ x, ∃ t y, φ t y = x) ∧ ∀ t y, HasDerivAt (fun s => φ s y) (a (φ t y)) t

/-- The equation a · Du = f with data g on the initial section. -/
def Cauchy {Y : Type} (a : V n → V n) (φ : ℝ → Y → V n) (f u : V n → ℝ) (g : Y → ℝ) : Prop :=
  (∀ x, fderiv ℝ u x (a x) = f x) ∧ ∀ y, u (φ 0 y) = g y

/-- Differential of F(x,z,p) with components F_x = A, F_z = B and F_p = C. -/
def Components (L : (V n × ℝ × D n) →L[ℝ] ℝ) (A : D n) (B : ℝ) (C : V n) : Prop :=
  ∀ v w q, L (v,w,q) = A v + B*w + q C

theorem main : ∀ n : ℕ,
    (∀ a v : V n, (∃ i, a i ≠ 0) → (Parallel a v ↔ ∃ c : ℝ, v = c • a)) ∧
    (∀ a v : V n, (∀ i, a i ≠ 0) →
      (Parallel a v ↔ ∀ i j, v i / a i = v j / a j)) ∧
    (∀ (γ : ℝ → V n) (θ : ℝ → ℝ) (t c : ℝ) (a : V n), HasDerivAt γ a (θ t) →
      HasDerivAt θ c t → HasDerivAt (γ ∘ θ) (c • a) t) ∧
    (∀ (u f : V n → ℝ) (a : V n → V n) (γ : ℝ → V n) (l r : ℝ),
      (∀ t ∈ Set.uIcc l r, DifferentiableAt ℝ u (γ t)) →
      (∀ t ∈ Set.uIcc l r, HasDerivAt γ (a (γ t)) t) →
      (∀ t ∈ Set.uIcc l r, fderiv ℝ u (γ t) (a (γ t)) = f (γ t)) →
      IntervalIntegrable (fun t => f (γ t)) MeasureTheory.volume l r →
      u (γ r) = u (γ l) + ∫ t in l..r, f (γ t)) ∧
    (∀ u : ℝ → ℝ → ℝ,
      (∀ t y, HasDerivAt (fun s => u s y) 0 t) ↔ ∃ g : ℝ → ℝ, ∀ t y, u t y = g y) ∧
    (∀ y z p : ℝ, ∃! ab : ℝ × ℝ, ab.1*y + ab.2 = z ∧
      HasDerivAt (fun s => ab.1*s + ab.2) p y) ∧
    (¬ ∃ a b : ℝ, ∀ y : ℝ, y^2 = a*y + b) ∧
    (∀ (Y : Type) (a : V n → V n) (φ : ℝ → Y → V n), Family a φ →
      ∀ (f u : V n → ℝ) (g : Y → ℝ), Continuous f → Differentiable ℝ u →
      (Cauchy a φ f u g ↔ ∀ t y, u (φ t y) = g y + ∫ s in (0 : ℝ)..t, f (φ s y))) ∧
    (∀ (Y : Type) (a : V n → V n) (φ : ℝ → Y → V n), Family a φ →
      ∀ u : V n → ℝ, Differentiable ℝ u →
      ((∀ x, fderiv ℝ u x (a x) = 0) ↔ ∃ g : Y → ℝ, ∀ t y, u (φ t y) = g y)) ∧
    (∀ (m : ℕ) (a : V n → V n) (φ : ℝ → V m → V n) (label : V n → V m),
      Family a φ → Differentiable ℝ label → (∀ t y, label (φ t y) = y) →
      ∀ g : V m → ℝ, Differentiable ℝ g →
        ∃! u : V n → ℝ, Differentiable ℝ u ∧ Cauchy a φ (fun _ => 0) u g) ∧
    (∀ (u : V n → ℝ) (F : V n × ℝ → ℝ) (x : V n) (p : D n) (L : (V n × ℝ) →L[ℝ] ℝ),
      HasFDerivAt u p x → HasFDerivAt F L (x,u x) → L (0,1) ≠ 0 →
      (∀ᶠ y in 𝓝 x, F (y,u y) = 0) → ∀ a b, (L (a,b) = 0 ↔ p a = b)) ∧
    (∀ (u : V n → ℝ) (p : V n → D n) (F : V n × ℝ × D n → ℝ)
      (x : V n) (H : V n →L[ℝ] D n) (L : (V n × ℝ × D n) →L[ℝ] ℝ)
      (A : D n) (B : ℝ) (C : V n),
      HasFDerivAt u (p x) x → HasFDerivAt p H x → (∀ v w, H v w = H w v) →
      HasFDerivAt F L (x,u x,p x) → Components L A B C →
      (∀ᶠ y in 𝓝 x, F (y,u y,p y) = 0) →
      ∀ (γ : ℝ → V n) (t : ℝ), γ t = x → HasDerivAt γ C t →
        HasDerivAt (u ∘ γ) (p x C) t ∧ HasDerivAt (p ∘ γ) (-A - B • p x) t) ∧
    (∀ (P A η : ℝ → D n) (B ζ : ℝ → ℝ) (C ξ W : ℝ → V n), Continuous B →
      (∀ t, HasDerivAt P (-A t - B t • P t) t) → (∀ t, HasDerivAt ξ (W t) t) →
      (∀ t, HasDerivAt ζ (η t (C t) + P t (W t)) t) →
      (∀ t, A t (ξ t) + B t * ζ t + η t (C t) = 0) →
      ζ 0 = P 0 (ξ 0) → ∀ t, ζ t = P t (ξ t)) ∧
    (∀ (F : V n × ℝ × D n → ℝ) (X : V n → V n) (Z u : V n → ℝ) (y : V n)
      (T : V n →L[ℝ] V n) (Q p : D n), HasFDerivAt X T y → Function.Surjective T →
      HasFDerivAt Z Q y → (∀ v, Q v = p (T v)) →
      (∀ᶠ w in 𝓝 y, u (X w) = Z w) → DifferentiableAt ℝ u (X y) →
      F (X y,Z y,p) = 0 → F (X y,u (X y),fderiv ℝ u (X y)) = 0) := by
  sorry

end OMA.S_mo_122362
