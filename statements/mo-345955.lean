import Mathlib

/-!
# Projective Representation Induced by an Invariant Irreducible Complex Representation

Source: https://mathoverflow.net/q/345955 (question body)
Credit: @yhay81

The question considers a group `H` (`MCG(g,1)`) acting on a group `G` (`π_1(Σ_g, x)`)
by automorphisms `α : H →* MulAut G`, and an irreducible complex representation
`ρ : G →* GL_n(ℂ)` whose isomorphism class is fixed by `H` (for every `τ ∈ H`, there
exists `φ_ρ(τ) ∈ GL_n(ℂ)` conjugating `ρ ∘ α(τ)` to `ρ`). It states that, because
`ρ` is irreducible, `φ_ρ(τ)` is well-defined up to scaling, yielding a natural
projective representation `φ_ρ : H → PGL_n(ℂ)`.

Conventions in Mathlib:
- `GLn n := Matrix.GeneralLinearGroup (Fin n) ℂ`.
- `PGLn n := GLn n ⧸ Subgroup.center (GLn n)` (over `ℂ`, the center consists of
  nonzero scalar matrices `c • 1`).
- `IsIrreducible ρ` states `0 < n` and that `Fin n → ℂ` has no proper nonzero
  `G`-invariant `ℂ`-subspace under `fun g w => (ρ g).1.mulVec w`.
- The intertwining condition is written `ρ (α τ x) * g = g * ρ x` for all `x : G`
  (equivalently `g⁻¹ * ρ (α τ x) * g = ρ x`), matching the group homomorphism
  convention `α (τ₁ * τ₂) = α τ₁ ∘ α τ₂`.
- We prove existence and uniqueness of the group homomorphism `φ : H →* PGLn n`
  such that for every `τ : H` and every representative `g : GLn n` of `φ τ`,
  `ρ (α τ x) * g = g * ρ x` for all `x : G`.

We do not formalize `MCG(g,1)`, `π_1(Σ_g, x)`, local systems on `𝓜_{g,1}`,
or whether these local systems are motivic.
-/

universe u

namespace OMA.S_mo_345955

/-- General linear group `GL_n(ℂ)`. -/
abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

/-- Projective general linear group `PGL_n(ℂ) = GL_n(ℂ) / Z(GL_n(ℂ))`. -/
abbrev PGLn (n : ℕ) := GLn n ⧸ Subgroup.center (GLn n)

/-- Irreducibility of a complex matrix representation `ρ : G →* GL_n(ℂ)`. -/
def IsIrreducible {G : Type u} [Group G] {n : ℕ} (ρ : G →* GLn n) : Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ g : G, ∀ w ∈ W, (ρ g).1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    ∀ {G H : Type u} [Group G] [Group H] (α : H →* MulAut G)
      {n : ℕ} (ρ : G →* GLn n),
      IsIrreducible ρ →
      (∀ τ : H, ∃ g : GLn n, ∀ x : G, ρ (α τ x) * g = g * ρ x) →
      ∃! φ : H →* PGLn n,
        ∀ τ : H, ∀ g : GLn n,
          QuotientGroup.mk g = φ τ → ∀ x : G, ρ (α τ x) * g = g * ρ x := by
  sorry

end OMA.S_mo_345955
