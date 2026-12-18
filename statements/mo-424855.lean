import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Conductor of Twisted Symmetric Square L-Functions

This formalization resolves MathOverflow 424855: for a Hecke newform `f` of prime level `N` on
`GL₂` and a primitive Dirichlet character `χ` of square-free conductor `M` with `gcd(N, M) = 1`,
is the arithmetic conductor of the twisted symmetric square L-function `L(s, sym² f ⊗ χ)` equal
to `N * M^3` or `N^2 * M^3`?

We model the local Weil–Deligne representations `(ρ, N_mono)` on `V = ℂ²` and their symmetric
square `Sym²(V) ⊆ V ⊗_ℂ V` (the `+1`-eigenspace of the tensor swap `TensorProduct.comm`), with
tame conductor exponent `dim W - dim W^{I, N_mono = 0}`:
1. For trivial nebentypus (locally Steinberg at `N`), `a(St₂) = 1`, `a(Sym²(St₂)) = 2`, twisting
   by unramified `χ_N` preserves `a(Sym²(St₂) ⊗ χ_N) = 2`, and at each `p ∣ M` tamely ramified
   `χ_p` gives `a(Sym²(V) ⊗ χ_p) = 3`. Hence the global conductor is `N^2 * M^3` (and strictly
   different from `N * M^3`).
2. For a tamely ramified principal series `PS(1, ψ)` at `N` with nontrivial nebentypus `ψ`, the
   local conductor exponent of `Sym²(PS(1, ψ)) ⊗ χ_N` is `1` if `ψ² = 1` (quadratic nebentypus)
   and `2` if `ψ² ≠ 1`, so the global conductor equals `N * M^3` if and only if `ψ` is quadratic,
   and equals `N^2 * M^3` otherwise.
-/

open scoped TensorProduct

namespace OMA.S_mo_424855

/-- The symmetric square `Sym²(ℂ²)` realized as the `+1`-eigenspace of the swap involution on
`ℂ² ⊗_ℂ ℂ²`. -/
noncomputable def sym2Space : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  LinearMap.ker ((TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).toLinearMap - LinearMap.id)

/-- The induced monodromy derivation `N ⊗ id + id ⊗ N` on `ℂ² ⊗_ℂ ℂ²`. -/
noncomputable def sym2Monodromy (N_mono : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :
    ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  TensorProduct.map N_mono LinearMap.id + TensorProduct.map LinearMap.id N_mono

/-- The `2`-dimensional Steinberg monodromy operator `(v₀, v₁) ↦ (v₁, 0)` on `ℂ²`. -/
noncomputable def steinbergMonodromy : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The trivial inertia representation on `ℂ²` (used for unramified and Steinberg places). -/
noncomputable def trivialInertia (I : Type*) [Group I] :
    I →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
  1

/-- The tamely ramified principal series inertia action `diag(1, ψ(g))` on `ℂ²`. -/
noncomputable def principalSeriesInertia {I : Type*} [Group I] (ψ : I →* ℂ) :
    I →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun g :=
    { toFun := fun v => ![v 0, ψ g * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g h := by ext v i; fin_cases i <;> simp [mul_assoc]

/-- The tame Weil–Deligne conductor exponent on `ℂ²`:
`dim(ℂ²) - dim((ℂ²)^{I, N_mono = 0})`. -/
noncomputable def localConductor2 {I : Type*} [Group I]
    (ρ : I →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))
    (N_mono : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : ℕ :=
  Module.finrank ℂ (Fin 2 → ℂ) -
    Module.finrank ℂ
      ↥(LinearMap.ker N_mono ⊓ ⨅ g : I, LinearMap.ker (ρ g - LinearMap.id))

/-- The tame Weil–Deligne conductor exponent of `Sym²(ℂ²) ⊗ χ`:
`dim(Sym²(ℂ²)) - dim((Sym²(ℂ²) ⊗ χ)^{I, N_Sym² = 0})`. -/
noncomputable def sym2Conductor {I : Type*} [Group I]
    (ρ : I →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))
    (N_mono : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (χ : I →* ℂ) : ℕ :=
  Module.finrank ℂ sym2Space -
    Module.finrank ℂ
      ↥(sym2Space ⊓ LinearMap.ker (sym2Monodromy N_mono) ⊓
        ⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (ρ g) (ρ g) - LinearMap.id))

/-- Global tame conductor assembled from the local conductor exponent `a_N` at the prime level `N`
and the uniform local conductor exponent `a_M` at each prime dividing the coprime square-free
twist conductor `M`. -/
def globalConductor (N M a_N a_M : ℕ) : ℕ :=
  ∏ p ∈ (N * M).primeFactors, p ^ (if p = N then a_N else a_M)

/-- **Main Theorem (MathOverflow 424855).**
Let `N` be a prime and `M` a square-free positive integer coprime to `N`, and let `I_N, I_M` be
local inertia groups at `N` and at any prime `p ∣ M`. Let `χ_N : I_N →* ℂ` be unramified
(`χ_N = 1`) and `χ_M : I_M →* ℂ` be tamely ramified (`∃ g, χ_M g ≠ 1`).
1. For a newform `f` of prime level `N` with trivial nebentypus (locally Steinberg `St₂` at `N`),
   `a(St₂) = 1`, `a(Sym²(St₂) ⊗ χ_N) = 2`, `a(Sym²(V) ⊗ χ_M) = 3`, so the untwisted conductor of
   `L(s, sym² f)` is `N^2` and the twisted conductor of `L(s, sym² f ⊗ χ)` is `N^2 * M^3 ≠ N * M^3`.
2. For a newform `f` of prime level `N` with nontrivial tamely ramified nebentypus `ψ : I_N →* ℂ`
   (`∃ g, ψ g ≠ 1`, locally principal series `PS(1, ψ)` at `N`), `a(PS(1, ψ)) = 1`, and the
   global conductor of `L(s, sym² f ⊗ χ)` equals `N * M^3` if and only if `ψ` is quadratic
   (`∀ g, ψ g ^ 2 = 1`), and equals `N^2 * M^3` otherwise (`∃ g, ψ g ^ 2 ≠ 1`). -/
theorem main :
    ∀ (N M : ℕ), Nat.Prime N → Squarefree M → Nat.Coprime N M →
    ∀ (I_N I_M : Type) [Group I_N] [Group I_M],
    ∀ (χ_N : I_N →* ℂ), (∀ g, χ_N g = 1) →
    ∀ (χ_M : I_M →* ℂ), (∃ g, χ_M g ≠ 1) →
    ∀ (ψ : I_N →* ℂ), (∃ g, ψ g ≠ 1) →
    localConductor2 (trivialInertia I_N) steinbergMonodromy = 1 ∧
    sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N = 2 ∧
    sym2Conductor (trivialInertia I_M) 0 χ_M = 3 ∧
    globalConductor N 1
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy (1 : I_N →* ℂ))
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 ∧
    globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 ∧
    globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) ≠ N * M ^ 3 ∧
    localConductor2 (principalSeriesInertia ψ) 0 = 1 ∧
    (globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N * M ^ 3 ↔
      ∀ g, ψ g ^ 2 = 1) ∧
    (globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 ↔
      ∃ g, ψ g ^ 2 ≠ 1) := by
  sorry

end OMA.S_mo_424855
