import Mathlib

/-!
# No Hodge decomposition for compactly supported forms on ℝⁿ
Source: https://mathoverflow.net/questions/443176

The asker recalls the Hodge decomposition Ω^k = H^k ⊕ ran(d) ⊕ ran(δ) on closed manifolds and
Kodaira's L² version on complete manifolds (with closures of the ranges), and asks what holds
for compactly supported forms Ω^k_c on a non-compact manifold, i.e. whether
Ω^k_c = H^k ⊕ d(Ω^{k-1}_c) ⊕ δ(Ω^{k+1}_c), and whether completeness can be relaxed.

Answer: the compactly supported analogue fails already on the complete flat manifold ℝⁿ, in
every dimension n ≥ 1, in top degree k = n.  Writing n = m + 1, the claim below exhibits a
smooth compactly supported n-form ω on ℝⁿ which is NOT of the form h + dη with h a harmonic
n-form (not even required to have compact support) and η a compactly supported C¹ (n-1)-form.
The coexact summand δ(Ω^{n+1}_c) is zero on ℝⁿ because every (n+1)-form on an
n-dimensional space vanishes, so this refutes the proposed decomposition of Ω^n_c.

Conventions: forms are Mathlib differential forms E → E [⋀^Fin k]→L[ℝ] ℝ on
E = EuclideanSpace ℝ (Fin n), d is Mathlib's extDeriv, and an n-form h is harmonic when it is
annihilated by the Hodge Laplacian; on Euclidean space the Hodge Laplacian acts on each
component x ↦ h x v (v a fixed tuple of vectors) as the ordinary Laplacian, so h is harmonic
exactly when all these component functions are harmonic, which is what is required below.

The obstruction is the compactly supported cohomology H^n_c(ℝⁿ) ≅ ℝ (integration): exact
compactly supported forms integrate to zero, and a compactly supported harmonic function on
ℝⁿ vanishes, while a bump form has nonzero integral.  So for compactly supported forms one
cannot avoid taking closures (as in Kodaira's theorem), completeness notwithstanding.
-/

open scoped ContDiff

namespace OMA.S_mo_443176

theorem main :
    ∀ m : ℕ, ∃ w : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1))) [⋀^Fin (m + 1)]→L[ℝ] ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ¬ ∃ (h : EuclideanSpace ℝ (Fin (m + 1)) →
              (EuclideanSpace ℝ (Fin (m + 1))) [⋀^Fin (m + 1)]→L[ℝ] ℝ)
          (η : EuclideanSpace ℝ (Fin (m + 1)) →
              (EuclideanSpace ℝ (Fin (m + 1))) [⋀^Fin m]→L[ℝ] ℝ),
          (∀ v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)),
            InnerProductSpace.HarmonicOnNhd (fun x => h x v) Set.univ) ∧
          ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
          w = h + extDeriv η := by
  sorry

end OMA.S_mo_443176
