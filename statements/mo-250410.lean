import Mathlib

/-!
# Largest possible dimension-vector of a indecomposable module over a representation-finite algebra

Source: https://mathoverflow.net/questions/250410
Credit: @SirMacke

Question (MathOverflow 250410): let `A` be a representation-finite quiver algebra, `M` an
indecomposable `A`-module, `s = dim A` and `e_i` the canonical primitive idempotents. Let
`T := max_i dim(M e_i) / s`. "Can `T` be larger than `2` (probably not, maybe even 1 is close to
the maximum)?"

Formalization notes:
* `main` states the alternative the asker expects: `T ≤ 2`, i.e. `dim(e M) ≤ 2 * dim A` for every
  primitive idempotent `e`. The open-ended part ("what is the largest possible value of `T`") is
  not formalized; no `answer(...)` is used.
* Quiver algebra: a quiver algebra `KQ/I` (finite quiver, admissible ideal `I`) is the same, up to
  isomorphism, as a finite-dimensional `K`-algebra that is basic and split, i.e. every simple
  module is one-dimensional over `K` (Gabriel's theorem; e.g. Assem-Simson-Skowronski, Ch. II).
  This is the hypothesis `hsplit`.
* Canonical primitive idempotents: for such an algebra every primitive idempotent `e` satisfies
  `A e ≅ A e_i` for some vertex `i`, so `dim(e M) = dim Hom_A(A e, M) = dim(e_i M)`; the maximum
  over all primitive idempotents is the maximum over the vertices.
* Sides: the source writes right modules (`M e_i`). We use left modules (`e • M`); replacing `A` by
  its opposite algebra (also a representation-finite quiver algebra, of the same dimension)
  turns one version into the other.
* Modules are finitely generated (equivalently finite-dimensional over `K`), the standard meaning
  of "module" in this setting. Representation-finite: finitely many isomorphism classes of
  finitely generated indecomposable modules.
-/

namespace OMA.S_mo_250410

/-- `M` is indecomposable: nonzero, and not a direct sum of two nonzero submodules. -/
def IsIndecomposable (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- `A` is representation-finite: finitely many isomorphism classes of finitely generated
indecomposable `A`-modules. -/
def IsRepFinite (A : Type) [Ring A] : Prop :=
  ∃ S : Set (ModuleCat.{0} A), S.Finite ∧
    ∀ M : ModuleCat.{0} A, Module.Finite A M → IsIndecomposable A M →
      ∃ N ∈ S, Nonempty (M ≅ N)

/-- `e` is a primitive idempotent: a nonzero idempotent that is not the sum of two nonzero
orthogonal idempotents. -/
def IsPrimitiveIdempotent {A : Type} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : A, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 →
      e = f + g → f = 0 ∨ g = 0

/-- Left multiplication by `e : A` on `M`, as a `K`-linear map; its range is `e M`. -/
def leftMul (K : Type) {A M : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module A M] [Module K M] [IsScalarTower K A M] (e : A) : M →ₗ[K] M where
  toFun m := e • m
  map_add' := smul_add e
  map_smul' c m := smul_comm e c m

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
      (∀ (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S],
          IsSimpleModule A S → Module.finrank K S = 1) →
      IsRepFinite A →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
        Module.Finite A M → IsIndecomposable A M →
        ∀ e : A, IsPrimitiveIdempotent e →
          Module.finrank K (LinearMap.range (leftMul K (M := M) e)) ≤ 2 * Module.finrank K A := by
  sorry

end OMA.S_mo_250410
