import Mathlib
/-! # Weights of the cotangent bundle of an Hermitian symmetric variety
https://mathoverflow.net/questions/487238

Root-space coordinates at the base point: `b` consists of Cartan basis vectors
(weight zero) and root vectors, `a` gives their simple-root coordinates, and
`D` is the infinitesimal Cartan action (`H` in simple-root evaluation coordinates).
Use the opposite standard parabolic, containing the negative Borel: its Lie
algebra is spanned by the vectors with kth coefficient nonpositive.
The cotangent fibre is the dual of the quotient by this subspace.
-/
namespace OMA.S_mo_487238

def evalRoot {n : ℕ} (a : Fin n → ℤ) (H : Fin n → ℂ) : ℂ := ∑ j, (a j : ℂ) * H j

theorem main : ∀ {n : ℕ} (k : Fin n) {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (a : I → Fin n → ℤ)
    (D : (Fin n → ℂ) → V →ₗ[ℂ] V),
    (∀ H i, D H (b i) = evalRoot (a i) H • b i) →
    ∀ (p : Submodule ℂ V), p = Submodule.span ℂ (b '' {i | a i k ≤ 0}) →
    ∀ (μ : (Fin n → ℂ) → ℂ),
    (∃ f : (V ⧸ p) →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ H x,
      -f (p.mkQ (D H x)) = μ H * f (p.mkQ x)) ↔
    ∃ i, 0 < a i k ∧ ∀ H, μ H = -evalRoot (a i) H := by sorry
end OMA.S_mo_487238
