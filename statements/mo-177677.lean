import Mathlib

/-!
# Representation Multiplicity as `dim Hom_G(V, W)` and Character Orthogonality

Source: https://mathoverflow.net/questions/177677 (question body on the
multiplicity `m_π` of an irreducible subrepresentation `π` in the space of
automorphic forms, and comment distinguishing discrete and continuous spectra).

This statement formalizes three exact representation-theoretic cores:
1. **Multiplicity equals `dim Hom_G(V, V^m)` (Schur condition):**
   for any field `F`, group `G`, `F`-vector space `V` with action
   `ρ : G → V →ₗ[F] V`, if `End_G(V)` is `1`-dimensional (every `G`-equivariant
   endomorphism of `V` is a scalar multiple of `id`, Schur's lemma), then for
   every `m : ℕ` the space of `G`-equivariant linear maps `V →ₗ[F] (Fin m → V)`
   has `F`-dimension exactly `m` (and `m = 1` gives multiplicity one).
2. **Automatic finiteness in finite-dimensional spaces:**
   for any finite-dimensional `F`-vector spaces `V, W`, any subspace of
   `V →ₗ[F] W` has finite dimension bounded by `Module.finrank F V * Module.finrank F W`.
3. **Schur orthogonality for distinct `1`-dimensional characters:**
   for any finite group `G` and any two group homomorphisms `χ₁, χ₂ : G →* ℂˣ`,
   `∑ g : G, (χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹ = if χ₁ = χ₂ then Fintype.card G else 0`.

What is not formalized: automorphic forms on reductive groups `G(𝔸)` or
Harish-Chandra/Langlands discrete spectrum multiplicity finiteness.

Credit: @yhay81
-/

namespace OMA.S_mo_177677

theorem main : (∀ (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V] [Nontrivial V] (ρ : G → V →ₗ[F] V) (m : ℕ), (∀ f : V →ₗ[F] V, (∀ g v, f (ρ g v) = ρ g (f v)) → ∃ c : F, f = c • LinearMap.id) → let homG : Submodule F (V →ₗ[F] (Fin m → V)) := { carrier := {f | ∀ g v i, f (ρ g v) i = ρ g (f v i)}, add_mem' := fun ha hb g v i ↦ by simp [ha g v i, hb g v i], zero_mem' := fun _ _ _ ↦ by simp, smul_mem' := fun c _ ha g v i ↦ by simp [ha g v i] }; Module.finrank F homG = m) ∧ (∀ (F V W : Type) [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W] (S : Submodule F (V →ₗ[F] W)), Module.finrank F S ≤ Module.finrank F V * Module.finrank F W) ∧ (∀ (G : Type) [Group G] [Fintype G] (χ₁ χ₂ : G →* ℂˣ), ∑ g : G, (χ₁ g : ℂ) * (χ₂ g : ℂ)⁻¹ = if χ₁ = χ₂ then (Fintype.card G : ℂ) else 0) := by sorry

end OMA.S_mo_177677
