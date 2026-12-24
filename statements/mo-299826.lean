import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ENat.Lattice

/-!
# Super global dimension

Source: https://mathoverflow.net/questions/299826

For a ring `R` of finite global dimension, the big super global dimension is defined as
`Sgl(R) := sup { pd(X) + id(X) | X in Mod-R indecomposable }`, where `pd(X)` and `id(X)` denote
the projective and injective dimensions of a right `R`-module `X`. Defining the flat super
global dimension analogously with `pd(X)` replaced by the flat dimension `fd(X)`, this asks
whether the flat super global dimension coincides with the super global dimension for every
ring of finite global dimension.
-/

namespace OMA.S_mo_299826

/-- Flatness of a left `S`-module `M` (for `S = Rᵐᵒᵖ`, a right `R`-module) via the equational
criterion for flatness. -/
def IsFlatModule (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] : Prop :=
  ∀ (n : ℕ) (r : Fin n → S) (x : Fin n → M),
    (∑ i, r i • x i) = 0 →
      ∃ (m : ℕ) (a : Fin n → Fin m → S) (y : Fin m → M),
        (∀ i, x i = ∑ j, a i j • y j) ∧ ∀ j, (∑ i, r i * a i j) = 0

/-- A pair of `S`-linear maps `0 → A → B → C → 0` is short exact. -/
def IsShortExact (S : Type) [Ring S]
    {A B C : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    (f : A →ₗ[S] B) (g : B →ₗ[S] C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g

/-- An `S`-module `M` has projective dimension at most `n`. -/
def HasProjDimLE (S : Type) [Ring S] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module S M], Prop
  | 0, M, _, _ => Module.Projective S M
  | n + 1, M, _, _ =>
    ∃ (K P : Type) (_ : AddCommGroup K) (_ : Module S K)
      (_ : AddCommGroup P) (_ : Module S P)
      (f : K →ₗ[S] P) (g : P →ₗ[S] M),
      IsShortExact S f g ∧ Module.Projective S P ∧ HasProjDimLE S n K

/-- An `S`-module `M` has flat dimension at most `n`. -/
def HasFlatDimLE (S : Type) [Ring S] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module S M], Prop
  | 0, M, _, _ => IsFlatModule S M
  | n + 1, M, _, _ =>
    ∃ (K F : Type) (_ : AddCommGroup K) (_ : Module S K)
      (_ : AddCommGroup F) (_ : Module S F)
      (f : K →ₗ[S] F) (g : F →ₗ[S] M),
      IsShortExact S f g ∧ IsFlatModule S F ∧ HasFlatDimLE S n K

/-- An `S`-module `M` has injective dimension at most `n`. -/
def HasInjDimLE (S : Type) [Ring S] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module S M], Prop
  | 0, M, _, _ => Module.Injective S M
  | n + 1, M, _, _ =>
    ∃ (E C : Type) (_ : AddCommGroup E) (_ : Module S E)
      (_ : AddCommGroup C) (_ : Module S C)
      (f : M →ₗ[S] E) (g : E →ₗ[S] C),
      IsShortExact S f g ∧ Module.Injective S E ∧ HasInjDimLE S n C

/-- The projective dimension of an `S`-module `M` in `ℕ∞`. -/
noncomputable def projDim (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { n : ℕ | HasProjDimLE S n M })

/-- The flat dimension of an `S`-module `M` in `ℕ∞`. -/
noncomputable def flatDim (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { n : ℕ | HasFlatDimLE S n M })

/-- The injective dimension of an `S`-module `M` in `ℕ∞`. -/
noncomputable def injDim (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { n : ℕ | HasInjDimLE S n M })

/-- An `S`-module `M` is indecomposable if it is nonzero and has no nontrivial direct-sum
decomposition. -/
def IsIndecomposable (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule S M, IsCompl U V → U = ⊥ ∨ V = ⊥

/-- Finite left global dimension of a ring `S` (and for `S = Rᵐᵒᵖ`, finite right global
dimension of `R`). -/
def HasFiniteGlobalDim (S : Type) [Ring S] : Prop :=
  ∃ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module S M], HasProjDimLE S n M

/-- The big super global dimension `Sgl(R)` over indecomposable right `R`-modules. -/
noncomputable def bigSuperGlobalDim (R : Type) [Ring R] : ℕ∞ :=
  sSup { d : ℕ∞ | ∃ (X : Type) (_ : AddCommGroup X) (_ : Module Rᵐᵒᵖ X),
    IsIndecomposable Rᵐᵒᵖ X ∧ d = projDim Rᵐᵒᵖ X + injDim Rᵐᵒᵖ X }

/-- The big flat super global dimension of `R` over indecomposable right `R`-modules. -/
noncomputable def bigFlatSuperGlobalDim (R : Type) [Ring R] : ℕ∞ :=
  sSup { d : ℕ∞ | ∃ (X : Type) (_ : AddCommGroup X) (_ : Module Rᵐᵒᵖ X),
    IsIndecomposable Rᵐᵒᵖ X ∧ d = flatDim Rᵐᵒᵖ X + injDim Rᵐᵒᵖ X }

theorem main :
    ∀ (R : Type) [Ring R],
      HasFiniteGlobalDim R →
      HasFiniteGlobalDim Rᵐᵒᵖ →
        bigFlatSuperGlobalDim R = bigSuperGlobalDim R := by
  sorry

end OMA.S_mo_299826
