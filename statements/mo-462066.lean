import Mathlib

/-!
# Complex conjugation of complex lattices via det = -1 matrices in GL₂(ℤ)

Source: https://mathoverflow.net/questions/462066 (comments on the question, score 0).

Formalizes the concrete lattice/upper-half-plane remark from the comments discussing complex
conjugation on complex tori and Shimura curves:
1. For any `τ : UpperHalfPlane`, letting `L(τ) = Submodule.span ℤ {1, (τ : ℂ)} ⊂ ℂ`,
   the complex conjugate lattice `star '' L(τ)` equals `L(-star τ)`, where `-star τ` again lies
   in `UpperHalfPlane`.
2. More generally, for any `ε = ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℤ` with
   `ε.det = -1` and any `τ : UpperHalfPlane`:
   - `c * star (τ : ℂ) + d ≠ 0`,
   - `τ' := (a * star (τ : ℂ) + b) / (c * star (τ : ℂ) + d)` lies in `UpperHalfPlane`
     (with `τ'.im = τ.im / ‖c * star τ + d‖² > 0`), and
   - scaling the conjugate lattice `star '' L(τ)` by the nonzero scalar `(c * star τ + d)⁻¹`
     gives precisely `L(τ')` (i.e. `star '' L(τ)` is homothetic to `L(τ')`).
3. Taking `ε = ![![-1, 0], ![0, 1]]` recovers `τ' = -star τ` from (1).

Notes on conventions:
- `UpperHalfPlane` is Mathlib's `ℍ = {z : ℂ | 0 < z.im}`, and complex conjugation is `star`.
- Homothety of lattices is stated directly as equality of `ℤ`-submodules of `ℂ` after
  multiplication by a nonzero complex scalar.
- This formalizes the concrete lattice-conjugation remarks in the comments on `mo-462066`; it
  does not formalize canonical `ℝ`-models of Shimura curves or rank-4 quaternionic lattices.

Credit: @yhay81
-/

namespace OMA.S_mo_462066

open Complex

theorem main :
    (∀ τ : UpperHalfPlane,
      0 < (-(star (τ : ℂ))).im ∧
      star '' (Submodule.span ℤ ({(1 : ℂ), (τ : ℂ)} : Set ℂ) : Set ℂ) =
        (Submodule.span ℤ ({(1 : ℂ), -(star (τ : ℂ))} : Set ℂ) : Set ℂ)) ∧
    (∀ (ε : Matrix (Fin 2) (Fin 2) ℤ), ε.det = -1 →
      ∀ τ : UpperHalfPlane,
        let a : ℂ := ε 0 0
        let b : ℂ := ε 0 1
        let c : ℂ := ε 1 0
        let d : ℂ := ε 1 1
        let denom : ℂ := c * star (τ : ℂ) + d
        let τ' : ℂ := (a * star (τ : ℂ) + b) / denom
        denom ≠ 0 ∧
        0 < τ'.im ∧
        τ'.im = (τ : ℂ).im / Complex.normSq denom ∧
        (fun z : ℂ => denom⁻¹ * star z) ''
            (Submodule.span ℤ ({(1 : ℂ), (τ : ℂ)} : Set ℂ) : Set ℂ) =
          (Submodule.span ℤ ({(1 : ℂ), τ'} : Set ℂ) : Set ℂ)) ∧
    (∀ ε : Matrix (Fin 2) (Fin 2) ℤ,
      ε = Matrix.of (fun i j : Fin 2 => if i = j then (if i = 0 then (-1 : ℤ) else 1) else 0) →
      ε.det = -1 ∧
      ∀ τ : UpperHalfPlane,
        (((ε 0 0 : ℂ) * star (τ : ℂ) + (ε 0 1 : ℂ)) /
          ((ε 1 0 : ℂ) * star (τ : ℂ) + (ε 1 1 : ℂ))) = -(star (τ : ℂ))) := by
  sorry

end OMA.S_mo_462066
