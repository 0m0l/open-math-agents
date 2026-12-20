import Mathlib

/-!
# The gauge formula for the reductive Cartan covariant derivative

Source: https://mathoverflow.net/questions/286737

The question asks whether the `𝔭`-component of the universal covariant derivative,
the ordinary derivative from the principal connection `ωₕ`, and Sharpe's
printed local formula agree. We test the literal comparison with a right
principal action and with `ρ_*` the differential of `ρ` at the identity.
In a local gauge `σ`, a section is represented by the `V`-valued function
`φ = Φ ∘ σ`, where `Φ(ph) = ρ(h⁻¹) Φ(p)`. The notation `(V, ρ)` specifies
the action on the fibre `V`. In the printed formula the operand must be the
local value `φ(x)`; the map from sections to equivariant functions is evaluated
at `σ(x)` to obtain this value.

All operations are local on the base, so the gauge domain is the base of the
restricted principal bundle. The Lie algebra splitting is represented in
direct sum coordinates `𝔤 = T₁H × 𝔭`. We use the tangent space data of a
Cartan connection, with actual manifold derivatives for the action, gauge,
representation and equivariant function. No Lie bracket on `𝔭` is used.
-/

namespace OMA.S_mo_286737

open scoped Manifold ContDiff

variable {EM EP EH C V : Type}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P H : Type}
  [TopologicalSpace M] [ChartedSpace EM M]
  [TopologicalSpace P] [ChartedSpace EP P]
  [Group H] [TopologicalSpace H] [ChartedSpace EH H]

/-- Local principal bundle and reductive Cartan form in direct sum coordinates.
The vertical tangent space is `ker dπ`, which the Cartan form identifies
with the first summand. -/
structure CartanData (M P H C : Type)
    [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace P] [ChartedSpace EP P]
    [Group H] [TopologicalSpace H] [ChartedSpace EH H]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [IsManifold 𝓘(ℝ, EP) ∞ P] where
  proj : P → M
  right : P → H → P
  right_one : ∀ p, right p 1 = p
  right_mul : ∀ p h k, right (right p h) k = right p (h * k)
  principal : ∀ p q, proj p = proj q ↔ ∃! h, right p h = q
  proj_smooth : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EM) ∞ proj
  right_smooth :
    ContMDiff (𝓘(ℝ, EP).prod 𝓘(ℝ, EH)) 𝓘(ℝ, EP) ∞
      (fun ph : P × H => right ph.1 ph.2)
  complementAction : H →* (C ≃ₗ[ℝ] C)
  omega : ∀ p : P, TangentSpace 𝓘(ℝ, EP) p ≃L[ℝ] (EH × C)
  omega_smooth :
    ContMDiff (𝓘(ℝ, EP).tangent) 𝓘(ℝ, EH × C) ∞
      (fun v : TangentBundle 𝓘(ℝ, EP) P => omega v.1 v.2)
  omega_equiv : ∀ p h v,
    omega (right p h) (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (fun q => right q h) p v) =
      (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EH) (fun k => h⁻¹ * k * h) 1 (omega p v).1,
        complementAction h⁻¹ (omega p v).2)
  omega_fund : ∀ p a,
    omega p (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EP) (right p) 1 a) = (a, 0)
  vertical : ∀ p v,
    (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) proj p v = 0) ↔ (omega p v).2 = 0

/-- A smooth linear representation. The two group laws also ensure that
`ρ(h)` is invertible, with inverse `ρ(h⁻¹)`. -/
structure Representation (H V : Type)
    [Group H] [TopologicalSpace H] [ChartedSpace EH H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  act : H → V →L[ℝ] V
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ h k v, act (h * k) v = act h (act k v)
  smooth :
    ContMDiff (𝓘(ℝ, EH).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun hv : H × V => act hv.1 hv.2)

/-- The value of the infinitesimal representation on a vector. -/
noncomputable def infinitesimal (ρ : Representation (EH := EH) H V)
    (a : TangentSpace 𝓘(ℝ, EH) (1 : H)) (v : V) : V :=
  mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, V) (fun h => ρ.act h v) 1 a

variable [IsManifold 𝓘(ℝ, EP) ∞ P]

/-- The `𝔭`-component of the universal covariant derivative, evaluated
at the `𝔭`-coordinate of the gauge lift of a base tangent vector. This
is the actual derivative on `P` along the horizontal lift. -/
noncomputable def horizontal (A : CartanData (EM := EM) (EP := EP) (EH := EH) M P H C)
    (Φ : P → V) (p : P) (w : TangentSpace 𝓘(ℝ, EP) p) : V :=
  mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, V) Φ p ((A.omega p).symm (0, (A.omega p w).2))

/-- The literal agreement asked about, including the minus sign in the
printed gauge formula and the plus sign for the usual principal connection. -/
theorem main :
    ∀ [IsManifold 𝓘(ℝ, EM) ∞ M] [LieGroup 𝓘(ℝ, EH) ∞ H]
      (A : CartanData (EM := EM) (EP := EP) (EH := EH) M P H C)
      (ρ : Representation (EH := EH) H V)
      (Φ : P → V) (_ : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, V) ∞ Φ)
      (_ : ∀ p h, Φ (A.right p h) = ρ.act h⁻¹ (Φ p))
      (σ : M → P) (_ : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EP) ∞ σ)
      (_ : ∀ x, A.proj (σ x) = x)
      (x : M) (X : TangentSpace 𝓘(ℝ, EM) x),
    let w := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EP) σ x X
    let a := (A.omega (σ x) w).1
    let φ := Φ ∘ σ
    let dφ : V := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, V) φ x X
    let correction := infinitesimal ρ a (φ x)
    horizontal A Φ (σ x) w = dφ + correction ∧
      horizontal A Φ (σ x) w = dφ - correction := by
  sorry

end OMA.S_mo_286737
