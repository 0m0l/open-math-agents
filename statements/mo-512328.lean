import Mathlib

/-!
# Equivalence of (AR) and (AR*) for Almost Split Sequences

Formalization of MathOverflow 512328 (Erdmann, *Blocks of Tame Representation Type
and Related Algebras*, I.7.3):

Let `k` be an algebraically closed field and `A` be a module-finite associative
`k`-algebra. Given a non-split short exact sequence of finitely generated right
`A`-modules `0 → X → Y → Z → 0` with `X` and `Z` indecomposable, the left almost
split lifting property `(AR)` is equivalent to the right almost split lifting
property `(AR*)`.
-/

namespace OMA.S_mo_512328

/-- A right `A`-module `M` is indecomposable if it is nontrivial and admits no
nontrivial internal direct sum decomposition into `Aᵐᵒᵖ`-submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule Aᵐᵒᵖ M, P ⊔ Q = ⊤ → Disjoint P Q → P = ⊥ ∨ Q = ⊥

/-- Exactness of `0 → X →[f] Y →[g] Z → 0`. -/
def IsShortExact {A : Type} [Ring A] {X Y Z : Type}
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    (f : X →ₗ[Aᵐᵒᵖ] Y) (g : Y →ₗ[Aᵐᵒᵖ] Z) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g

/-- `h : M →ₗ[Aᵐᵒᵖ] N` is a split monomorphism if it admits a left inverse. -/
def IsSplitMono {A : Type} [Ring A] {M N : Type}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (h : M →ₗ[Aᵐᵒᵖ] N) : Prop :=
  ∃ r : N →ₗ[Aᵐᵒᵖ] M, r.comp h = LinearMap.id

/-- `k : M →ₗ[Aᵐᵒᵖ] N` is a split epimorphism if it admits a right inverse. -/
def IsSplitEpi {A : Type} [Ring A] {M N : Type}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (k : M →ₗ[Aᵐᵒᵖ] N) : Prop :=
  ∃ s : N →ₗ[Aᵐᵒᵖ] M, k.comp s = LinearMap.id

/-- Property `(AR)`: every non-split-monomorphism `h : X → X'` into a finitely
generated right `A`-module factors through `f : X → Y`. -/
def HasAR {A : Type} [Ring A] {X Y : Type}
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    (f : X →ₗ[Aᵐᵒᵖ] Y) : Prop :=
  ∀ (X' : Type) [AddCommGroup X'] [Module Aᵐᵒᵖ X'] [Module.Finite Aᵐᵒᵖ X']
    (h : X →ₗ[Aᵐᵒᵖ] X'), ¬ IsSplitMono h → ∃ h' : Y →ₗ[Aᵐᵒᵖ] X', h'.comp f = h

/-- Property `(AR*)`: every non-split-epimorphism `k : Z' → Z` from a finitely
generated right `A`-module lifts through `g : Y → Z`. -/
def HasARStar {A : Type} [Ring A] {Y Z : Type}
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    (g : Y →ₗ[Aᵐᵒᵖ] Z) : Prop :=
  ∀ (Z' : Type) [AddCommGroup Z'] [Module Aᵐᵒᵖ Z'] [Module.Finite Aᵐᵒᵖ Z']
    (k : Z' →ₗ[Aᵐᵒᵖ] Z), ¬ IsSplitEpi k → ∃ k' : Z' →ₗ[Aᵐᵒᵖ] Y, g.comp k' = k

/-- For a non-split short exact sequence `0 → X →[f] Y →[g] Z → 0` of finitely
generated right `A`-modules with `X` and `Z` indecomposable over a module-finite
`k`-algebra `A`, `(AR)` is equivalent to `(AR*)`. -/
theorem main :
    ∀ (k A : Type) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A] [Module.Finite k A]
      (X Y Z : Type)
      [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
      [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module.Finite Aᵐᵒᵖ Y]
      [AddCommGroup Z] [Module Aᵐᵒᵖ Z] [Module.Finite Aᵐᵒᵖ Z]
      (f : X →ₗ[Aᵐᵒᵖ] Y) (g : Y →ₗ[Aᵐᵒᵖ] Z),
      IsShortExact f g →
      ¬ IsSplitEpi g →
      IsIndecomposable A X →
      IsIndecomposable A Z →
      (HasAR f ↔ HasARStar g) := by
  sorry

end OMA.S_mo_512328
