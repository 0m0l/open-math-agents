import Mathlib

/-!
# Vorticity form of Euler equation: What about harmonic part?
Source: https://mathoverflow.net/questions/236984

An abstract Hodge-theoretic formulation: closed one-forms split into exact and
harmonic parts, and the harmonic component of the Lie derivative is determined
by the coexact component. The vorticity equation alone leaves a harmonic
constant of integration; the exact-form equation recovers it via projection.
-/
namespace OMA.S_mo_236984

theorem main : ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (E C H : Submodule ℝ V) (d : V →ₗ[ℝ] W) (P L : V →ₗ[ℝ] V) (L₂ : W →ₗ[ℝ] W)
    (closed : d.ker = E ⊔ H) (pe : ∀ x ∈ E, P x = 0) (pc : ∀ x ∈ C, P x = 0)
    (ph : ∀ x ∈ H, P x = x) (comm : ∀ x, d (L x) = L₂ (d x))
    (cartan : ∀ x ∈ H, L x ∈ E) (ψ h s : V) (_hψ : ψ ∈ C) (hh : h ∈ H) (hs : s ∈ C),
    (∀ k ∈ H, d (s + k + L (ψ + h)) = d s + L₂ (d ψ)) ∧
    (∀ k ∈ H, s + k + L (ψ + h) ∈ E ↔
      d s + L₂ (d ψ) = 0 ∧ k = -P (L ψ)) := by
  sorry

end OMA.S_mo_236984
