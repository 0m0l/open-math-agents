import Mathlib

/-!
# Finding a cyclic cubic extension of a field

Source: https://mathoverflow.net/questions/298362/finding-a-cyclic-cubic-extension-of-a-field
Credit: @agi2029

Let K be a field and E/K a Galois extension of degree 6 with Gal(E/K) isomorphic to S_3.
Pick two distinct transpositions s_1, s_2 in Gal(E/K) (so sigma = s_1 * s_2 has order 3).
Let x in E be a nonzero element such that s_1(x) = s_2(x) = x^(-1), and assume there does
not exist y in E with y * sigma(y) * sigma^2(y) = x.
Claim: there exists a degree 3 field extension L of E that is Galois over K with
Gal(L/K) isomorphic to (Z/3Z) x S_3 (compatible with restriction to E) and an element
y in L such that y * sigma_L(y) * sigma_L^2(y) = x, where sigma_L is the lift of
sigma = s_1 * s_2 along the splitting Gal(E/K) -> Gal(L/K).

Conventions:
- The Galois group Gal(E/K) is `E ≃ₐ[K] E`, identified with `Equiv.Perm (Fin 3)` via `e`.
- Two distinct transpositions in `S_3` are characterized as distinct elements `s₁, s₂` of
  order 2 (`s₁ ≠ 1`, `s₁ * s₁ = 1`, `s₂ ≠ 1`, `s₂ * s₂ = 1`, `s₁ ≠ s₂`).
- The multiplicative cyclic group Z/3Z is represented by `Multiplicative (ZMod 3)`, so the
  target Galois group is `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`.
- The witness extension `L`, its instances, the compatible Galois isomorphism `galIso`, and
  the norm preimage `y : L` under the splitting lift `galIso.symm (1, e (s₁ * s₂))` are
  packaged in `SplitCubicGaloisExt`.
-/

namespace OMA.S_mo_298362

/-- Witness package for a degree-3 field extension `L` of `E`, Galois over `K` with Galois
group `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)` compatible with restriction to `E`, in
which `x` becomes a norm under the lifted 3-cycle `s₁ * s₂`. -/
structure SplitCubicGaloisExt (K E : Type) [Field K] [Field E] [Algebra K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s₁ s₂ : E ≃ₐ[K] E) (x : E) : Type 1 where
  L : Type
  [instField : Field L]
  [instAlgK : Algebra K L]
  [instAlgE : Algebra E L]
  [instTower : IsScalarTower K E L]
  [instFinDimE : FiniteDimensional E L]
  isGalois : IsGalois K L
  finrank_eq : Module.finrank E L = 3
  galIso : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)
  galIso_restrict : ∀ (τ : L ≃ₐ[K] L) (z : E),
    τ (algebraMap E L z) = algebraMap E L ((e.symm (galIso τ).2) z)
  y : L
  norm_eq :
    let σL : L ≃ₐ[K] L := galIso.symm ((1 : Multiplicative (ZMod 3)), e (s₁ * s₂))
    y * σL y * σL (σL y) = algebraMap E L x

/-- Every `S_3`-Galois norm obstruction `x` with `s₁ x = s₂ x = x⁻¹` is split by a
`Z/3Z × S_3`-Galois degree-3 extension `L` of `E`. -/
theorem main :
    ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
      (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s₁ s₂ : E ≃ₐ[K] E) (x : E),
      s₁ ≠ 1 → s₁ * s₁ = 1 → s₂ ≠ 1 → s₂ * s₂ = 1 → s₁ ≠ s₂ →
      x ≠ 0 → s₁ x = x⁻¹ → s₂ x = x⁻¹ →
      (¬ ∃ y : E, y * (s₁ * s₂) y * (s₁ * s₂) ((s₁ * s₂) y) = x) →
      Nonempty (SplitCubicGaloisExt K E e s₁ s₂ x) := by
  sorry

end OMA.S_mo_298362
