import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Hochschild-Serre spectral sequence 5-term exact sequence: kernel, cokernel, and isomorphism criterion
Source: https://mathoverflow.net/questions/334686
Credit: @yhay81

The question asks why the edge map `E₂^{1,0} = H¹(G_K, H⁰(X̄)) → H¹(X)` from
the Hochschild-Serre spectral sequence is not an isomorphism in general, what
its kernel and cokernel are, and under what exact hypothesis it is an
isomorphism.
For any 5-term exact sequence `0 → E₁₀ -f-> H¹ -g-> E₀₁ -d₂-> E₂₀` of abelian
groups (`f` injective, `range f = ker g`, `range g = ker d₂`):
1. The kernel of `f` is trivial (`LinearMap.ker f = ⊥`).
2. The cokernel `H¹ ⧸ LinearMap.range f` is canonically isomorphic to
   `LinearMap.ker d₂`.
3. `f` is an isomorphism (`Function.Bijective f`) if and only if
   `LinearMap.ker d₂ = ⊥` (in particular whenever `E₀₁ = 0`).
4. In general `f` fails to be an isomorphism (there exist exact sequences
   `0 → E₁₀ → H¹ → E₀₁ → E₂₀` where `f` is not surjective).
-/
namespace OMA.S_mo_334686

theorem main :
    (∀ (E₁₀ H₁ E₀₁ E₂₀ : Type)
      [AddCommGroup E₁₀] [AddCommGroup H₁] [AddCommGroup E₀₁] [AddCommGroup E₂₀]
      (f : E₁₀ →ₗ[ℤ] H₁) (g : H₁ →ₗ[ℤ] E₀₁) (d₂ : E₀₁ →ₗ[ℤ] E₂₀),
      Function.Injective f →
      LinearMap.range f = LinearMap.ker g →
      LinearMap.range g = LinearMap.ker d₂ →
      LinearMap.ker f = ⊥ ∧
      Nonempty ((H₁ ⧸ LinearMap.range f) ≃ₗ[ℤ] LinearMap.ker d₂) ∧
      (Function.Bijective f ↔ LinearMap.ker d₂ = ⊥)) ∧
    (∃ (E₁₀ H₁ E₀₁ E₂₀ : Type)
      (_ : AddCommGroup E₁₀) (_ : AddCommGroup H₁) (_ : AddCommGroup E₀₁) (_ : AddCommGroup E₂₀)
      (f : E₁₀ →ₗ[ℤ] H₁) (g : H₁ →ₗ[ℤ] E₀₁) (d₂ : E₀₁ →ₗ[ℤ] E₂₀),
      Function.Injective f ∧
      LinearMap.range f = LinearMap.ker g ∧
      LinearMap.range g = LinearMap.ker d₂ ∧
      ¬ Function.Bijective f) := by
  sorry

end OMA.S_mo_334686
