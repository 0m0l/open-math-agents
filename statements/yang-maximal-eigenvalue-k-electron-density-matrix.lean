import Mathlib

/-!
# How many electron groups can share one state? Yang's bound for K-electron density matrices

Source: https://openquantumproblems.com/p/B26 (C. N. Yang, Rev. Mod. Phys. 34, 1962)
Problem: https://lefttosolve.com/p/yang-maximal-eigenvalue-k-electron-density-matrix
Credit: @nlhoahiep

Question, as the source states it: "Let H be a complex Hilbert space of even dimension M=2m and let
N=2n with 1≤n≤m. For a unit vector Ψ∈∧^N H let γ^{(K)} be its K-particle reduced density matrix
normalised by Tr γ^{(K)} = (N choose K), and let λ_max denote the largest eigenvalue.
Conjecture (Yang). For all 3≤K≤N,
λ_max(γ^{(K)}) ≤ C(n,k) C(m−n+k,k) / C(m,k) if K=2k,
λ_max(γ^{(K)}) ≤ C(n−1,k) C(m−n+k,k) / C(m−1,k) if K=2k+1."

Conventions:
* `H = ℂ^M` with the standard basis `Fin M`. A vector of `H^{⊗N}` is its coefficient function
  `Ψ : (Fin N → Fin M) → ℂ`; it lies in `∧^N H` when `Ψ (f ∘ σ) = sign σ • Ψ f` for every
  permutation `σ`, and it is a unit vector when `∑ |Ψ f|² = 1`.
* We write `N = K + R`. The `K`-particle reduced density matrix of `|Ψ⟩⟨Ψ|` (partial trace over
  the last `R` factors, trace `1`) is the matrix on `Fin K → Fin M` with entries
  `γ_K(I, J) = ∑_L Ψ(I, L) · conj (Ψ(J, L))`. Yang's `γ^{(K)}` (second-quantised, trace `C(N, K)`)
  has the same eigenvectors on `∧^K H` and eigenvalues `C(N, K)` times larger; `γ_K` vanishes off
  `∧^K H`. So `λ_max(γ^{(K)}) = C(N, K) · λ_max(γ_K)`.
* The largest eigenvalue of the Hermitian matrix `γ_K` is the supremum of its Rayleigh quotient
  `Re (x* γ_K x) / x* x` over nonzero `x` (`sSup`).

`main` states Yang's conjecture. Its negation (one state with a larger eigenvalue) disproves it.
-/

namespace OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix

open BigOperators Matrix

/-- `Ψ` is antisymmetric under permutations of the particles. -/
def Antisymmetric {N M : ℕ} (Ψ : (Fin N → Fin M) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin M),
    Ψ (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Ψ f

/-- The `K`-particle reduced density matrix (trace `1`) of the `(K + R)`-particle vector `Ψ`. -/
def rdm {K R M : ℕ} (Ψ : (Fin (K + R) → Fin M) → ℂ) : Matrix (Fin K → Fin M) (Fin K → Fin M) ℂ :=
  fun I J => ∑ L : Fin R → Fin M, Ψ (Fin.append I L) * star (Ψ (Fin.append J L))

/-- The largest eigenvalue of a Hermitian matrix, as the supremum of its Rayleigh quotient. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  sSup {r | ∃ x : ι → ℂ, x ≠ 0 ∧ r = (star x ⬝ᵥ A *ᵥ x).re / (star x ⬝ᵥ x).re}

/-- Yang's bound for `K = 2k` (`even = true`) and `K = 2k + 1` (`even = false`). -/
noncomputable def yangBound (m n k : ℕ) (even : Bool) : ℝ :=
  if even then
    (n.choose k : ℝ) * ((m - n + k).choose k : ℝ) / (m.choose k : ℝ)
  else
    ((n - 1).choose k : ℝ) * ((m - n + k).choose k : ℝ) / ((m - 1).choose k : ℝ)

/-- Yang's conjecture on the largest eigenvalue of the `K`-electron density matrix. -/
theorem main :
    ∀ (m n K R : ℕ), 1 ≤ n → n ≤ m → 3 ≤ K → K + R = 2 * n →
      ∀ Ψ : (Fin (K + R) → Fin (2 * m)) → ℂ, Antisymmetric Ψ → ∑ f, ‖Ψ f‖ ^ 2 = 1 →
        ((2 * n).choose K : ℝ) * maxEigenvalue (rdm Ψ) ≤ yangBound m n (K / 2) (K % 2 == 0) := by
  sorry

end OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
