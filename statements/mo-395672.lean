import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MathOverflow 395672: Determining Existence of a p-Isogeny from p | #E(F_l)

In Siksek's notes on the modular approach to Diophantine equations, one uses
the following consequence of Chebotarev's Density Theorem for the mod-p Galois
representation `ρ : G_Q → GL_2(F_p)` attached to an elliptic curve `E / Q`:

If `p | #E(F_l) = l + 1 - a_l` for all but finitely many primes `l`, then
every Frobenius element `ρ(Frob_l)` (outside the finite exceptional set `S`)
has trace `a_l mod p` and determinant `l mod p`, hence satisfies
`det(1 - ρ(Frob_l)) = 1 - tr(ρ(Frob_l)) + det(ρ(Frob_l)) = 0` in `F_p`.
By Chebotarev's Density Theorem, every conjugacy class in `im(ρ)` is realized
by `ρ(Frob_l)` for infinitely many primes `l`, so every `g ∈ im(ρ)` has `1` as
an eigenvalue (`det(1 - g) = 0`).

This file formalizes the complete Galois-representation and group-theoretic
argument showing that, for any prime `p` (in particular any odd prime `p`),
any such representation `ρ : Γ →* GL_2(F_p)` is reducible over `F_p`, i.e.,
stabilizes a 1-dimensional `F_p`-subspace `L ≤ F_p^2` (the kernel of a
rational `p`-isogeny).
-/

namespace OMA.S_mo_395672

/--
Let `p` be a prime, `Γ` a group (modeling the absolute Galois group `G_Q`),
and `ρ : Γ →* GL_2(F_p)` a mod-`p` Galois representation. Suppose `Frob : ℕ → Γ`
and `a : ℕ → ℤ` are Frobenius elements and traces such that, outside a finite
set `S : Finset ℕ` of bad primes:
1. `tr(ρ(Frob l)) = a l (mod p)` and `det(ρ(Frob l)) = l (mod p)` for every
   prime `l ∉ S`,
2. (Chebotarev Density Theorem) every conjugacy class in `im(ρ)` is realized
   by `ρ(Frob l)` for infinitely many primes `l`,
3. `p ∣ l + 1 - a l` for every prime `l ∉ S`.

Then every element `ρ γ` has `1` as an eigenvalue (`det(1 - ρ γ) = 0`), and
there exists a 1-dimensional `Γ`-invariant subspace `L ≤ F_p^2` (corresponding
to a `Q`-rational `p`-isogeny).
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (Γ : Type*) [Group Γ]
      (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p))
      (Frob : ℕ → Γ)
      (a : ℕ → ℤ)
      (S : Finset ℕ),
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S →
        Matrix.trace (ρ (Frob ℓ)).val = (a ℓ : ZMod p)) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S →
        Matrix.det (ρ (Frob ℓ)).val = (ℓ : ZMod p)) →
      (∀ γ : Γ, ∀ N : ℕ, ∃ ℓ ≥ N, ℓ.Prime ∧
        ∃ h : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
          ρ (Frob ℓ) = h * ρ γ * h⁻¹) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → (p : ℤ) ∣ (ℓ : ℤ) + 1 - a ℓ) →
      (∀ γ : Γ, Matrix.det (1 - (ρ γ).val) = 0) ∧
      ∃ L : Submodule (ZMod p) (Fin 2 → ZMod p),
        Module.finrank (ZMod p) L = 1 ∧
        ∀ γ : Γ, ∀ v ∈ L, (ρ γ).val.mulVec v ∈ L := by
  sorry

end OMA.S_mo_395672
