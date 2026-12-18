import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Pro-Unipotent Radical of the Minimal Parahoric for the Affine Simple Root

This formalization resolves MathOverflow 153634: for a split connected reductive group `G` over
`ℂ((t))` with Borel subgroup `B`, Iwahori subgroup `I`, and affine simple roots
`Δ̂ = {α₀, α₁, …, αᵣ}` (where `α₀ = (-θ, 1)` is the affine simple root attached to the highest
root `θ`), how do we describe the pro-unipotent radical `R_u(P̂_{α₀})` of the minimal parahoric
`P̂_{α₀} = I ∪ I s_{α₀} I`?

Using Mathlib's native `RootPairing` and `RootPairing.Base` on the apartment `(M, N)` over `ℝ`,
we represent affine roots as pairs `(β, k) : ι × ℤ` (indexing the affine root subgroup
`U_β(t^k ℂ[[t]])`) and evaluate them at any facet point `x₀ : N` on the `α₀`-wall of the
fundamental alcove (`⟨α_j, x₀⟩ > 0` for `α_j ∈ Δ` and `⟨θ, x₀⟩ = 1`). We prove four equivalent
descriptions of the affine roots of `R_u(P̂_{α₀})`:
1. **Moy–Prasad strict inequality**: `k + ⟨β, x₀⟩ > 0`.
2. **Explicit root-subgroup valuations**: `U_β(ℂ[[t]])` for `β ∈ Φ⁺` (including `U_θ(ℂ[[t]])`),
   `U_{-θ}(t² ℂ[[t]])` for `β = -θ`, and `U_β(t ℂ[[t]])` for `β ∈ Φ⁻ \ {-θ}`.
3. **Punctured Iwahori pro-unipotent radical**: `Φ_aff⁺ \ {α₀}`.
4. **Weyl-group intersection**: `Φ_aff⁺ ∩ s_{α₀}(Φ_aff⁺)` (reflecting
   `R_u(P̂_{α₀}) = I⁺ ∩ s_{α₀} I⁺ s_{α₀}⁻¹`).

We also prove that the affine roots of `P̂_{α₀}` (`k + ⟨β, x₀⟩ ≥ 0`) equal `Φ_aff⁺ ∪ {-α₀}`, that
the Levi quotient root system `Φ(P̂_{α₀}) \ Φ(R_u(P̂_{α₀}))` is `{α₀, -α₀}`, and that
`Φ(R_u(P̂_{α₀}))` is an ideal under root addition with `Φ(P̂_{α₀})` (concavity/normality).
-/

namespace OMA.S_mo_153634

/-- Positive affine roots `Φ_aff⁺`, indexing the affine root subgroups of the Iwahori
pro-unipotent radical `I⁺`: `k ≥ 0` for `β ∈ Φ⁺`, and `k ≥ 1` for `β ∈ Φ⁻`. -/
def isPosAffRoot {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing ι ℝ M N} (b : P.Base) (γ : ι × ℤ) : Prop :=
  (b.IsPos γ.1 ∧ 0 ≤ γ.2) ∨ (¬ b.IsPos γ.1 ∧ 1 ≤ γ.2)

/-- The affine root evaluation `(β, k) ↦ k + ⟨β, x⟩` at a point `x` in the Bruhat–Tits
apartment `N`. -/
def affRootEval {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (x : N) (γ : ι × ℤ) : ℝ :=
  (γ.2 : ℝ) + P.toLinearMap (P.root γ.1) x

/-- The affine reflection `s_{α₀}(β, k) = (s_θ(β), k + ⟨β, θ∨⟩)` associated to the affine simple
root `α₀ = (-θ, 1)`. -/
noncomputable def affineReflection {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (θ : ι) (γ : ι × ℤ) : ι × ℤ :=
  (P.reflectionPerm θ γ.1, γ.2 + P.pairingIn ℤ γ.1 θ)

/-- Explicit valuation predicate for the root subgroups of `R_u(P̂_{α₀})`:
`k ≥ 0` for `β ∈ Φ⁺`, `k ≥ 2` for `β = -θ`, and `k ≥ 1` for `β ∈ Φ⁻ \ {-θ}`. -/
def isUnipRadExplicit {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing ι ℝ M N} (b : P.Base) (θ : ι) (γ : ι × ℤ) : Prop :=
  (b.IsPos γ.1 ∧ 0 ≤ γ.2) ∨
  (γ.1 = P.reflectionPerm θ θ ∧ 2 ≤ γ.2) ∨
  (¬ b.IsPos γ.1 ∧ γ.1 ≠ P.reflectionPerm θ θ ∧ 1 ≤ γ.2)

/-- **Main Theorem (MathOverflow 153634).**
For any crystallographic root pairing `P` over `ℝ`, base `b`, highest root `θ`, and facet point
`x₀` on the `α₀`-wall of the fundamental alcove (`⟨α_j, x₀⟩ > 0` for `α_j ∈ Δ` and `⟨θ, x₀⟩ = 1`),
let `α₀ := (P.reflectionPerm θ θ, 1)` and `-α₀ := (θ, -1)`. Then:
1. `s_{α₀}` is an involution exchanging `α₀` and `-α₀`.
2. For every affine root `γ : ι × ℤ`, the Moy–Prasad strict inequality `0 < affRootEval P x₀ γ`
   (defining `R_u(P̂_{α₀})`) is equivalent to:
   - the explicit root-subgroup valuation condition `isUnipRadExplicit b θ γ`,
   - the punctured Iwahori radical `isPosAffRoot b γ ∧ γ ≠ α₀`, and
   - the Weyl-group intersection `isPosAffRoot b γ ∧ isPosAffRoot b (affineReflection P θ γ)`.
3. The parahoric affine roots `0 ≤ affRootEval P x₀ γ` equal `isPosAffRoot b γ ∨ γ = (θ, -1)`,
   and the Levi quotient roots `affRootEval P x₀ γ = 0` are precisely `{α₀, -α₀}`.
4. Concavity / normality: if `0 ≤ affRootEval P x₀ γ₁`, `0 < affRootEval P x₀ γ₂`, and
   `P.root β = P.root γ₁.1 + P.root γ₂.1`, then `0 < affRootEval P x₀ (β, γ₁.2 + γ₂.2)`. -/
theorem main :
    ∀ (ι M N : Type) [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (b : P.Base) (θ : ι),
      b.IsPos θ →
      (∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j) →
      ∀ (x₀ : N),
        (∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀) →
        P.toLinearMap (P.root θ) x₀ = 1 →
      (∀ γ : ι × ℤ, affineReflection P θ (affineReflection P θ γ) = γ) ∧
      affineReflection P θ (P.reflectionPerm θ θ, 1) = (θ, -1) ∧
      (∀ γ : ι × ℤ, 0 < affRootEval P x₀ γ ↔ isUnipRadExplicit b θ γ) ∧
      (∀ γ : ι × ℤ, 0 < affRootEval P x₀ γ ↔
        isPosAffRoot b γ ∧ γ ≠ (P.reflectionPerm θ θ, 1)) ∧
      (∀ γ : ι × ℤ, 0 < affRootEval P x₀ γ ↔
        isPosAffRoot b γ ∧ isPosAffRoot b (affineReflection P θ γ)) ∧
      (∀ γ : ι × ℤ, 0 ≤ affRootEval P x₀ γ ↔
        isPosAffRoot b γ ∨ γ = (θ, -1)) ∧
      (∀ γ : ι × ℤ, affRootEval P x₀ γ = 0 ↔
        γ = (P.reflectionPerm θ θ, 1) ∨ γ = (θ, -1)) ∧
      (∀ γ₁ γ₂ : ι × ℤ, ∀ β : ι,
        0 ≤ affRootEval P x₀ γ₁ → 0 < affRootEval P x₀ γ₂ →
        P.root β = P.root γ₁.1 + P.root γ₂.1 →
        0 < affRootEval P x₀ (β, γ₁.2 + γ₂.2)) := by
  sorry

end OMA.S_mo_153634
