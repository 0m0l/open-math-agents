import Mathlib

/-!
# Infinitesimal Deformations of `A_g^n`: Rank of `Sym^2` and `Ext^1(Ω_V, O_V)` vs `H^1(T_V(log D))`

Source: https://mathoverflow.net/questions/231201 (question body on the
infinitesimal deformation space `Ext^1(Ω_{X/ℂ}, O_X)` of the Siegel moduli
space `X = A_g^n`; comment `[3]` identifying `T_X ≅ Sym^2` of the relative
tangent bundle; comment `[1]` contrasting `Ext^1(Ω_V, O_V) = 0` against
`H^1(V̄, T_{V̄}(log D)) ≠ 0` for an affine curve `V = V̄ \ D` with `g > 1`, `deg D = 1`).

This statement formalizes four exact algebraic pillars directly from the
question and comments `[3]` and `[1]`:

1. **Rank equality `rk(Sym^2(K^g)) = dim(A_g) = g(g + 1) / 2` (comment `[3]`):**
   the subspace `{M : Matrix (Fin g) (Fin g) K | M.IsSymm}` has exact
   `K`-dimension `g * (g + 1) / 2` (matching `dim A_1 = 1`, `dim A_2 = 3`,
   `dim A_3 = 6`, `dim A_4 = 10`!), and strictly less than `g^2` for all `g ≥ 2`.
2. **Exact Riemann-Roch dimension comparison for comment `[1]`:**
   for a smooth projective curve `V̄` of genus `g ≥ 2` and effective divisor `D`
   of degree `d ≥ 1`:
   - `deg(T_{V̄}) = 2 - 2g < 0`, so `h^0(T_{V̄}) = 0` and `h^1(T_{V̄}) = 3g - 3` (by RR: `χ(T) = (2 - 2g) + 1 - g = 3 - 3g`);
   - `deg(T_{V̄}(-D)) = 2 - 2g - d < 0`, so `h^0(T_{V̄}(-D)) = 0` and
     `h^1(T_{V̄}(-D)) = 3g - 3 + d > 0` (at `d = 1`: `h^1(T_{V̄}(-D)) = 3g - 2 ≥ 4 > 0`!),
   contrasting with `Ext^1(Ω_V, O_V) = 0` for the smooth affine curve `V = V̄ \ D`!
3. **Affine smoothness vanishing (`Ext^1(Ω_V, O_V) = 0`):**
   for any projective `R`-module `P` (modeling the locally free sheaf `Ω_{V/k}`
   on a smooth affine variety `V = Spec R`), every short exact sequence
   `0 → N → E →^π P → 0` of `R`-modules **splits** (`∃ s : P →ₗ[R] E, π ∘ₗ s = id`)!
4. **Siegel dimension identity:** `2 * (g * (g + 1) / 2) = g * (g + 1)` and
   `g * (g + 1) / 2 = g + g * (g - 1) / 2` for all `g ≥ 1`.

What is not formalized: cotangent complex / `Ext^1_{O_X}(Ω_X, O_X)` of
non-affine schemes or the exact computation of `dim Ext^1(Ω_{A_g^n}, O_{A_g^n})`.

Credit: @yhay81
-/

namespace OMA.S_mo_231201

theorem main :
    (∀ (K : Type) [Field K] (g : ℕ),
      let S : Submodule K (Matrix (Fin g) (Fin g) K) :=
        { carrier := {M | M.IsSymm}
          add_mem' := fun {A B} hA hB ↦ hA.add hB
          zero_mem' := Matrix.isSymm_zero
          smul_mem' := fun c {A} hA ↦ hA.smul c }
      Module.finrank K S = g * (g + 1) / 2) ∧
    (∀ g d : ℕ, 2 ≤ g → 1 ≤ d →
      let χT : ℤ := (2 - 2 * (g : ℤ)) + (1 - (g : ℤ))
      let χTlog : ℤ := (2 - 2 * (g : ℤ) - (d : ℤ)) + (1 - (g : ℤ))
      χT = -(3 * (g : ℤ) - 3) ∧
      χTlog = -(3 * (g : ℤ) - 3 + (d : ℤ)) ∧
      -χTlog = -χT + (d : ℤ) ∧
      0 < -χTlog) ∧
    (∀ (R P E : Type) [CommRing R] [AddCommGroup P] [Module R P] [Module.Projective R P]
        [AddCommGroup E] [Module R E] (π : E →ₗ[R] P),
      Function.Surjective π → ∃ s : P →ₗ[R] E, π.comp s = LinearMap.id) ∧
    (∀ g : ℕ, 1 ≤ g →
      2 * (g * (g + 1) / 2) = g * (g + 1) ∧
      g * (g + 1) / 2 = g + g * (g - 1) / 2) := by
  sorry

end OMA.S_mo_231201
