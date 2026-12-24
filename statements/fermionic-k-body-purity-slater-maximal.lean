import Mathlib

/-!
# Do Slater determinants have the purest k-electron reduced density matrices?

Source: https://arxiv.org/abs/2504.03488 (E. A. Carlen, E. H. Lieb and R. Reuvers; R. Reuvers)
Problem: https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal
Credit: @nlhoahiep

Question, as the source states it: "Let H be a separable complex Hilbert space, N≥2, and let Ψ be a
unit vector in the antisymmetric subspace ∧^N H ⊂ H^{⊗N}. For 1≤k≤N−1 let
γ_k = Tr_{k+1,…,N} |Ψ⟩⟨Ψ| be the k-particle reduced density matrix, an operator on H^{⊗k} with
Tr γ_k = 1. Conjecture (Carlen, Lieb and Reuvers for k=2; Reuvers for all k). For all H, N, k and
Ψ, Tr γ_k² ≤ (N choose k)⁻¹."

Conventions:
* We take `H = ℂ^d` for every finite `d`, with the standard basis `Fin d`. This is equivalent to the
  separable case: a unit vector of `∧^N H` is the norm limit of unit vectors of `∧^N V` for finite-
  dimensional subspaces `V ⊆ H`, and `Tr γ_k²` is continuous in `Ψ`.
* A vector of `H^{⊗N}` is its coefficient function `Ψ : (Fin N → Fin d) → ℂ`; it lies in `∧^N H`
  when `Ψ (f ∘ σ) = sign σ • Ψ f` for every permutation `σ`, and it is a unit vector when
  `∑ |Ψ f|² = 1`.
* We write `N = k + R` with `k, R ≥ 1`. The partial trace over the last `R` factors is the matrix
  on `Fin k → Fin d` with entries `γ_k(I, J) = ∑_L Ψ(I, L) · conj (Ψ(J, L))`; as `γ_k` is Hermitian,
  `Tr γ_k² = ∑_{I, J} |γ_k(I, J)|²`.

`main` states the conjecture. Its negation (one state with larger purity) disproves it.
-/

namespace OMA.S_fermionic_k_body_purity_slater_maximal

open BigOperators

/-- `Ψ` is antisymmetric under permutations of the particles. -/
def Antisymmetric {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin d),
    Ψ (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Ψ f

/-- The `k`-particle reduced density matrix (trace `1`) of the `(k + R)`-particle vector `Ψ`. -/
def rdm {k R d : ℕ} (Ψ : (Fin (k + R) → Fin d) → ℂ) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  fun I J => ∑ L : Fin R → Fin d, Ψ (Fin.append I L) * star (Ψ (Fin.append J L))

/-- The purity `Tr γ_k²` of the reduced density matrix. -/
noncomputable def purity {k R d : ℕ} (Ψ : (Fin (k + R) → Fin d) → ℂ) : ℝ :=
  ∑ I, ∑ J, ‖rdm Ψ I J‖ ^ 2

/-- Slater determinants maximise the purity of every reduced density matrix. -/
theorem main :
    ∀ (d k R : ℕ), 1 ≤ k → 1 ≤ R →
      ∀ Ψ : (Fin (k + R) → Fin d) → ℂ, Antisymmetric Ψ → ∑ f, ‖Ψ f‖ ^ 2 = 1 →
        purity Ψ ≤ 1 / ((k + R).choose k : ℝ) := by
  sorry

end OMA.S_fermionic_k_body_purity_slater_maximal
