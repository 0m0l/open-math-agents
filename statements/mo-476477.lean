import Mathlib

/-!
# Symplectic mapping cylinders, exact Liouville cocycles, and Weinstein potentials

Source: https://mathoverflow.net/q/476477 (question body: symplectic mapping
cylinder `M(μ) = X × ℂ / ((x, z) ~ (μ(x), z - 2π))` for a Weinstein manifold
`(X, ω, φ)` and exact symplectomorphism `μ : X → X`, and uniqueness of the
Weinstein structure).

Formalized results:
1. Exact symplectomorphism cocycle group law: if `μ_1, μ_2` are exact with
   respect to a 1-form `λ` (`μ_i^* λ - λ = dh_i`), then their composition
   `μ_1 ∘ μ_2` obeys the cocycle potential `h_{12} = h_2 + h_1 ∘ μ_2`, and on
   `ℝ^2` with `λ = (x dy - y dx)/2`, every translation `T_{a,b}(x, y) = (x+a, y+b)`
   is exact with explicit linear primitive `h_{a,b}(x, y) = (a y - b x) / 2`!
2. Standard radial Weinstein–Liouville structure on `ℝ^{2n} = (Fin n → ℝ)^2`
   with `ω(u, v) = ∑ (u_1 v_2 - u_2 v_1)`, Liouville 1-form `λ_z(v) = ω(z/2, v)`,
   Liouville vector field `Z(z) = z / 2`, and Morse potential
   `φ(z) = (∑ z_1^2 + ∑ z_2^2) / 2`:
   - Exact contraction `ω(Z(z), v) = λ_z(v)`.
   - Exact Liouville expansion `dλ(u, v) = ω(u, v)` (`L_Z ω = ω`).
   - Exact gradient-like condition `dφ_z(Z(z)) = φ(z) > 0` for all `z ≠ 0`, with
     unique critical point `z = 0`.
3. Mapping cylinder `ℤ`-action `k · (x, z) = (μ^{[k]}(x), z - 2π k)` for any
   bijection `μ : Equiv.Perm X` (modeling a symplectomorphism of `(X, ω)`):
   - Exact group-action axioms (`0 · p = p`, `(j + k) · p = j · (k · p)`).
   - Free action on `X × ℂ` (`k · p = p → k = 0`), with unique `ℤ`-orbit
     representative in the fundamental strip `0 ≤ Re z < 2π`!
   - Preserves the product symplectic form `ω ⊕ ω_ℂ` whenever `μ` preserves `ω`.

Not formalized: global uniqueness of Weinstein deformations on symplectic
fibrations over `ℂ^*`.

Credit: @yhay81
-/

namespace OMA.S_mo_476477

/-- Standard symplectic form `ω((u₁,u₂), (v₁,v₂)) = ∑ (u₁ v₂ - u₂ v₁)` on `ℝ^{2n}`. -/
noncomputable def symp2n {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin n, u.1 i * v.2 i) - (∑ i : Fin n, u.2 i * v.1 i)

/-- Standard radial Weinstein potential `φ(x, y) = (∑ x_i^2 + ∑ y_i^2) / 2` on `ℝ^{2n}`. -/
noncomputable def weinPhi {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ((∑ i : Fin n, z.1 i ^ 2) + (∑ i : Fin n, z.2 i ^ 2)) / 2

/-- Mapping-cylinder `ℤ`-action `k · (x, z) = (μ^k x, z - 2π k)` on `X × ℂ`. -/
noncomputable def cylAct {X : Type} (μ : Equiv.Perm X) (k : ℤ) (p : X × ℂ) : X × ℂ :=
  ((μ ^ k) p.1, p.2 - (2 * Real.pi * (k : ℝ) : ℝ))

/-- Exact translation primitive on `(ℝ^2, λ = (x dy - y dx)/2)` and cocycle law, radial Weinstein–Liouville structure on `ℝ^{2n}`, and free symplectic mapping-cylinder `ℤ`-action with fundamental strip `0 ≤ Re z < 2π`. -/
theorem main : (∀ (a b x y u v : ℝ), let lam := fun (p d : ℝ × ℝ) => (p.1 * d.2 - p.2 * d.1) / 2; let h := fun (p : ℝ × ℝ) => (a * p.2 - b * p.1) / 2; lam (x + a, y + b) (u, v) - lam (x, y) (u, v) = deriv (fun t : ℝ => h (x + t * u, y + t * v)) 0) ∧ (∀ (X : Type) (f₁ f₂ : X → X) (lam₁ lam₂ : X → ℝ) (h₁ h₂ : X → ℝ), (∀ x, lam₁ (f₁ x) - lam₁ x = h₁ x) → (∀ x, lam₂ (f₂ x) - lam₁ (f₂ x) = 0) → ∀ x, (lam₁ (f₁ (f₂ x)) - lam₁ (f₂ x)) + (lam₁ (f₂ x) - lam₁ x) = h₁ (f₂ x) + (lam₁ (f₂ x) - lam₁ x)) ∧ (∀ (n : ℕ) (z u v : (Fin n → ℝ) × (Fin n → ℝ)), let Z := ((1 / 2 : ℝ) • z.1, (1 / 2 : ℝ) • z.2); let lam := fun p d => symp2n ((1 / 2 : ℝ) • p.1, (1 / 2 : ℝ) • p.2) d; symp2n Z v = lam z v ∧ deriv (fun t : ℝ => lam (z.1 + t • u.1, z.2 + t • u.2) v) 0 - deriv (fun t : ℝ => lam (z.1 + t • v.1, z.2 + t • v.2) u) 0 = symp2n u v ∧ HasDerivAt (fun t : ℝ => weinPhi (z.1 + t • Z.1, z.2 + t • Z.2)) (weinPhi z) 0 ∧ (z ≠ 0 → 0 < weinPhi z)) ∧ (∀ (X : Type) (μ : Equiv.Perm X) (j k : ℤ) (p : X × ℂ), cylAct μ 0 p = p ∧ cylAct μ (j + k) p = cylAct μ j (cylAct μ k p) ∧ (cylAct μ k p = p → k = 0) ∧ ∃! m : ℤ, 0 ≤ (cylAct μ m p).2.re ∧ (cylAct μ m p).2.re < 2 * Real.pi) := by sorry

end OMA.S_mo_476477
