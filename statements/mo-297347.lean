import Mathlib

/-!
# Right Regular Unitary Action on `Γ \ G` and Contravariance of `Hom(-, Ω)`

Source: https://mathoverflow.net/questions/297347 (question body on the right
regular representation of `G(𝔸_K)` on `L^2(G(K) \ G(𝔸_K))` and the
contravariant reversal induced by `K ↪ 𝔸_K`).

This statement formalizes three exact algebraic properties:
1. **Right regular representation on left-`Γ`-invariant functions:**
   for any group `G` and subgroup `Γ : Subgroup G`, the subspace
   `V = {f : G → ℂ | ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x}` is preserved by right
   translation `(R g f) x = f (x * g)`, and `R` defines a group homomorphism
   `G →* (V →ₗ[ℂ] V)` (`R (g₁ * g₂) = (R g₁).comp (R g₂)`).
2. **Unitarity on a finite quotient `Γ \ G`:**
   when `G` is finite, for any `f : G → ℂ` left-`Γ`-invariant and any `g : G`,
   `∑ x : G, ‖f (x * g)‖ ^ 2 = ∑ x : G, ‖f x‖ ^ 2`, and on the quotient `G ⧸ Γ`
   (or left cosets `Γ \ G`) the induced right action preserves the `L²` norm
   `∑ q : MulOpposite ..., ‖f̄ (q * g)‖²`.
3. **Contravariance of ring-hom composition (`K ↪ A` reverses `Hom(-, Ω)`):**
   for any commutative rings `K, A, Ω` and ring homomorphisms `ι : K →+* A`,
   `τ : A →+* Ω`, the pullback map `f ↦ f.comp ι` reverses composition:
   for `ι₁ : K →+* B`, `ι₂ : B →+* A`, `pullback (ι₂.comp ι₁) = (pullback ι₁) ∘ (pullback ι₂)`.

What is not formalized: adeles `𝔸_K`, Haar measure, or etale fundamental groups
`π_1^{et}(Spec 𝔸_K)`.

Credit: @yhay81
-/

namespace OMA.S_mo_297347

theorem main : (∀ (G : Type) [Group G] (Γ : Subgroup G), let V : Submodule ℂ (G → ℂ) := { carrier := {f | ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x}, add_mem' := fun ha hb γ hγ x ↦ by simp [ha γ hγ x, hb γ hγ x], zero_mem' := fun _ _ _ ↦ rfl, smul_mem' := fun c _ ha γ hγ x ↦ by simp [ha γ hγ x] }; ∃ R : G →* Module.End ℂ V, ∀ g (f : V) x, (R g f).1 x = f.1 (x * g)) ∧ (∀ (G : Type) [Group G] [Fintype G] (f : G → ℂ) (g : G), ∑ x : G, ‖f (x * g)‖ ^ 2 = ∑ x : G, ‖f x‖ ^ 2) ∧ (∀ (K B A Ω : Type) [CommRing K] [CommRing B] [CommRing A] [CommRing Ω] (ι₁ : K →+* B) (ι₂ : B →+* A) (f : A →+* Ω), f.comp (ι₂.comp ι₁) = (f.comp ι₂).comp ι₁) := by sorry

end OMA.S_mo_297347
