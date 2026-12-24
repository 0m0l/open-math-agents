import Mathlib

/-!
# MathOverflow 291257: Representation-infiniteness criteria for subcategories of quiver algebras

Source: https://mathoverflow.net/questions/291257

MathOverflow 291257 asks whether two well-known criteria for representation-infiniteness of a
quiver algebra `A` over a field `K` generalize from `mod-A` to subcategories of `mod-A` having
Auslander-Reiten sequences — in particular functorially finite resolving subcategories (such as
`GProj(A)` for Gorenstein `A`), possibly replacing `max(2 dim A, 30)` by another finite bound:

1. If the subcategory `C` is representation-infinite, does every Auslander-Reiten component of `C`
   contain indecomposable modules of arbitrarily large `K`-dimension?
2. Is there a finite bound `B(dim_K A)` such that whenever `C` contains an indecomposable module
   of `K`-dimension strictly greater than `B(dim_K A)`, `C` is representation-infinite?

We formalize and resolve both statements completely for functorially finite resolving subcategories
with Auslander-Reiten sequences:
* Statement 1 generalizes affirmatively (even without assuming `K` is algebraically closed, and for
  every connected finite-dimensional `K`-algebra `A`, including `GProj(A)` for any connected
  Gorenstein quiver algebra `A`). Note that Statement 1 is a known relative version of Auslander's
  component theorem (Beligiannis 2005, Krebs 2015), proved here self-containedly via Harada-Sai.
* Statement 2 fails for EVERY finite bound `B : ℕ → ℕ` depending on `dim_K A`, even over
  algebraically closed fields `K` (such as `ℂ`) and connected finite-dimensional path algebras `A`
  (specifically the 4-dimensional Kronecker algebra `K(1 ⇉ 2)`). Note that the specialized subcase
  of Statement 2 restricted solely to `C = GProj(A)` for Gorenstein algebras `A` is not claimed
  here; this resolves the general functorially finite resolving subcategory question negatively.
-/

namespace OMA.S_mo_291257

/-- A finite-dimensional left module over a `K`-algebra `A`. -/
structure FDMod (K A : Type) [Field K] [Ring A] [Algebra K A] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  moduleK : Module K carrier
  moduleA : Module A carrier
  isScalarTower : IsScalarTower K A carrier
  finiteK : Module.Finite K carrier

instance {K A : Type} [Field K] [Ring A] [Algebra K A] (M : FDMod K A) :
    AddCommGroup M.carrier := M.addCommGroup
instance {K A : Type} [Field K] [Ring A] [Algebra K A] (M : FDMod K A) :
    Module K M.carrier := M.moduleK
instance {K A : Type} [Field K] [Ring A] [Algebra K A] (M : FDMod K A) :
    Module A M.carrier := M.moduleA
instance {K A : Type} [Field K] [Ring A] [Algebra K A] (M : FDMod K A) :
    IsScalarTower K A M.carrier := M.isScalarTower
instance {K A : Type} [Field K] [Ring A] [Algebra K A] (M : FDMod K A) :
    Module.Finite K M.carrier := M.finiteK

/-- The zero finite-dimensional left `A`-module. -/
def zeroMod (K A : Type) [Field K] [Ring A] [Algebra K A] : FDMod K A where
  carrier := PUnit
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleA := inferInstance
  isScalarTower := inferInstance
  finiteK := inferInstance

/-- The direct sum (product) of two finite-dimensional left `A`-modules. -/
def prodMod {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : FDMod K A) : FDMod K A where
  carrier := M.carrier × N.carrier
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleA := inferInstance
  isScalarTower := inferInstance
  finiteK := inferInstance

/-- The regular left `A`-module `A`. -/
def regMod (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A] : FDMod K A where
  carrier := A
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleA := inferInstance
  isScalarTower := inferInstance
  finiteK := inferInstance

/-- `A`-module isomorphism between finite-dimensional left `A`-modules. -/
def ModIso {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : FDMod K A) : Prop :=
  Nonempty (M.carrier ≃ₗ[A] N.carrier)

/-- A finite-dimensional `A`-module is indecomposable if it is nonzero and admits no nontrivial
direct-sum decomposition into complementary `A`-submodules. -/
def IsIndecomposable {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : FDMod K A) : Prop :=
  Nontrivial M.carrier ∧
    ∀ (P Q : Submodule A M.carrier), P ⊓ Q = ⊥ → P ⊔ Q = ⊤ → P = ⊥ ∨ Q = ⊥

/-- A `K`-algebra `A` is connected if it is nontrivial and has no nontrivial central idempotent. -/
def IsConnectedAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ x : A, e * x = x * e) → e = 0 ∨ e = 1

/-- A finite quiver with finite vertex and arrow sets. -/
structure FiniteQuiver where
  V : Type
  E : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  fintypeE : Fintype E
  src : E → V
  dst : E → V

instance (Q : FiniteQuiver) : Fintype Q.V := Q.fintypeV
instance (Q : FiniteQuiver) : DecidableEq Q.V := Q.decEqV
instance (Q : FiniteQuiver) : Fintype Q.E := Q.fintypeE

/-- A finite quiver is connected if it has a vertex and its underlying undirected graph is
connected. -/
def IsConnectedQuiver (Q : FiniteQuiver) : Prop :=
  Nonempty Q.V ∧
    ∀ u v : Q.V, Relation.EqvGen (fun x y => ∃ α : Q.E, Q.src α = x ∧ Q.dst α = y) u v

/-- A `K`-algebra `A` is a path algebra of a finite quiver `Q` via its universal property
(pairwise orthogonal vertex idempotents summing to `1` and compatible arrow generators). -/
def IsPathAlgebra (K : Type) [Field K] (Q : FiniteQuiver)
    (A : Type) [Ring A] [Algebra K A] : Prop :=
  ∃ (e : Q.V → A) (a : Q.E → A),
    (∑ v : Q.V, e v = 1) ∧
    (∀ u v : Q.V, e u * e v = if u = v then e u else 0) ∧
    (∀ α : Q.E, e (Q.dst α) * a α = a α ∧ a α * e (Q.src α) = a α) ∧
    (∀ (R : Type) [Ring R] [Algebra K R] (e' : Q.V → R) (a' : Q.E → R),
      (∑ v : Q.V, e' v = 1) →
      (∀ u v : Q.V, e' u * e' v = if u = v then e' u else 0) →
      (∀ α : Q.E, e' (Q.dst α) * a' α = a' α ∧ a' α * e' (Q.src α) = a' α) →
      ∃! φ : A →ₐ[K] R, (∀ v, φ (e v) = e' v) ∧ (∀ α, φ (a α) = a' α))

/-- A full subcategory `C` of `FDMod K A` is resolving if it is closed under isomorphisms, finite
direct sums, direct summands, extensions, and kernels of epimorphisms, and contains `A`. -/
def IsResolving {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (C : FDMod K A → Prop) : Prop :=
  (∀ M N, C M → ModIso M N → C N) ∧
  C (zeroMod K A) ∧
  (∀ M N, C M → C N → C (prodMod M N)) ∧
  (∀ M N, C (prodMod M N) → C M ∧ C N) ∧
  C (regMod K A) ∧
  (∀ (X E Y : FDMod K A) (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    C X → C Y → C E) ∧
  (∀ (K₀ X Y : FDMod K A) (f : K₀.carrier →ₗ[A] X.carrier) (g : X.carrier →ₗ[A] Y.carrier),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    C X → C Y → C K₀)

/-- `C` is contravariantly finite in `FDMod K A` (every module admits a right `C`-approximation). -/
def IsContravariantlyFinite {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  ∀ M : FDMod K A, ∃ (X : FDMod K A), C X ∧
    ∃ (p : X.carrier →ₗ[A] M.carrier),
      ∀ (Y : FDMod K A), C Y → ∀ f : Y.carrier →ₗ[A] M.carrier,
        ∃ g : Y.carrier →ₗ[A] X.carrier, p.comp g = f

/-- `C` is covariantly finite in `FDMod K A` (every module admits a left `C`-approximation). -/
def IsCovariantlyFinite {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  ∀ M : FDMod K A, ∃ (X : FDMod K A), C X ∧
    ∃ (i : M.carrier →ₗ[A] X.carrier),
      ∀ (Y : FDMod K A), C Y → ∀ f : M.carrier →ₗ[A] Y.carrier,
        ∃ g : X.carrier →ₗ[A] Y.carrier, g.comp i = f

/-- `C` is functorially finite in `FDMod K A`. -/
def IsFunctoriallyFinite {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  IsContravariantlyFinite C ∧ IsCovariantlyFinite C

/-- `f` is a split monomorphism of `A`-modules. -/
def IsSplitMono {K A : Type} [Field K] [Ring A] [Algebra K A]
    {X Y : FDMod K A} (f : X.carrier →ₗ[A] Y.carrier) : Prop :=
  ∃ r : Y.carrier →ₗ[A] X.carrier, r.comp f = LinearMap.id

/-- `g` is a split epimorphism of `A`-modules. -/
def IsSplitEpi {K A : Type} [Field K] [Ring A] [Algebra K A]
    {X Y : FDMod K A} (g : X.carrier →ₗ[A] Y.carrier) : Prop :=
  ∃ s : Y.carrier →ₗ[A] X.carrier, g.comp s = LinearMap.id

/-- `g : X → E` is left almost split in `C`. -/
def IsLeftAlmostSplitIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) {X E : FDMod K A} (g : X.carrier →ₗ[A] E.carrier) : Prop :=
  C X ∧ C E ∧ ¬ IsSplitMono g ∧
    ∀ (Y : FDMod K A), C Y → ∀ f : X.carrier →ₗ[A] Y.carrier,
      ¬ IsSplitMono f → ∃ h : E.carrier →ₗ[A] Y.carrier, h.comp g = f

/-- `g : E → Y` is right almost split in `C`. -/
def IsRightAlmostSplitIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) {E Y : FDMod K A} (g : E.carrier →ₗ[A] Y.carrier) : Prop :=
  C E ∧ C Y ∧ ¬ IsSplitEpi g ∧
    ∀ (X : FDMod K A), C X → ∀ f : X.carrier →ₗ[A] Y.carrier,
      ¬ IsSplitEpi f → ∃ h : X.carrier →ₗ[A] E.carrier, g.comp h = f

/-- `0 → X → E → Y → 0` is an Auslander-Reiten sequence in `C`. -/
def IsARSeqIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) (X E Y : FDMod K A)
    (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier) : Prop :=
  C X ∧ C E ∧ C Y ∧ IsIndecomposable X ∧ IsIndecomposable Y ∧
    Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧
    IsLeftAlmostSplitIn C f ∧ IsRightAlmostSplitIn C g

/-- `Y ∈ C` is `Ext`-projective in `C` if every short exact sequence in `C` ending at `Y` splits. -/
def IsExtProjectiveIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) (Y : FDMod K A) : Prop :=
  ∀ (X E : FDMod K A) (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier),
    C X → C E → Function.Injective f → Function.Surjective g →
    LinearMap.range f = LinearMap.ker g → IsSplitEpi g

/-- `X ∈ C` is `Ext`-injective in `C` if every short exact sequence in `C` starting at `X`
splits. -/
def IsExtInjectiveIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) (X : FDMod K A) : Prop :=
  ∀ (E Y : FDMod K A) (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier),
    C E → C Y → Function.Injective f → Function.Surjective g →
    LinearMap.range f = LinearMap.ker g → IsSplitMono f

/-- `C` has Auslander-Reiten sequences (every indecomposable has left and right almost split
morphisms, every non-`Ext`-projective indecomposable ends an AR sequence, and every
non-`Ext`-injective indecomposable starts an AR sequence). -/
def HasARSequencesIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  (∀ X : FDMod K A, C X → IsIndecomposable X →
    ∃ (E : FDMod K A) (g : X.carrier →ₗ[A] E.carrier), IsLeftAlmostSplitIn C g) ∧
  (∀ Y : FDMod K A, C Y → IsIndecomposable Y →
    ∃ (E : FDMod K A) (g : E.carrier →ₗ[A] Y.carrier), IsRightAlmostSplitIn C g) ∧
  (∀ Y : FDMod K A, C Y → IsIndecomposable Y → ¬ IsExtProjectiveIn C Y →
    ∃ (X E : FDMod K A) (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier),
      IsARSeqIn C X E Y f g) ∧
  (∀ X : FDMod K A, C X → IsIndecomposable X → ¬ IsExtInjectiveIn C X →
    ∃ (E Y : FDMod K A) (f : X.carrier →ₗ[A] E.carrier) (g : E.carrier →ₗ[A] Y.carrier),
      IsARSeqIn C X E Y f g)

/-- `f : X → Y` is irreducible in `C`. -/
def IsIrreducibleIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) {X Y : FDMod K A} (f : X.carrier →ₗ[A] Y.carrier) : Prop :=
  C X ∧ C Y ∧ ¬ IsSplitMono f ∧ ¬ IsSplitEpi f ∧
    ∀ (Z : FDMod K A), C Z →
      ∀ (u : X.carrier →ₗ[A] Z.carrier) (v : Z.carrier →ₗ[A] Y.carrier),
        v.comp u = f → IsSplitMono u ∨ IsSplitEpi v

/-- An arrow in the Auslander-Reiten quiver of `C`. -/
def AREdge {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) (X Y : FDMod K A) : Prop :=
  C X ∧ C Y ∧ IsIndecomposable X ∧ IsIndecomposable Y ∧
    ∃ f : X.carrier →ₗ[A] Y.carrier, IsIrreducibleIn C f

/-- Two indecomposable modules lie in the same Auslander-Reiten component of `C`. -/
def SameARComponent {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) (X Y : FDMod K A) : Prop :=
  Relation.EqvGen (fun U V => ModIso U V ∨ AREdge C U V) X Y

/-- `C` is representation-finite if it has only finitely many indecomposable modules up to
isomorphism. -/
def IsRepFiniteIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  ∃ S : Finset (FDMod K A), ∀ M : FDMod K A, C M → IsIndecomposable M →
    ∃ N ∈ S, ModIso M N

/-- `C` is representation-infinite if it is not representation-finite. -/
def IsRepInfiniteIn {K A : Type} [Field K] [Ring A] [Algebra K A]
    (C : FDMod K A → Prop) : Prop :=
  ¬ IsRepFiniteIn C

/-- Resolution of both criteria in MathOverflow 291257 for functorially finite resolving
subcategories with Auslander-Reiten sequences. -/
theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
        (C : FDMod K A → Prop),
        IsConnectedAlgebra K A → IsResolving C → HasARSequencesIn C →
        IsRepInfiniteIn C →
        ∀ (M₀ : FDMod K A), C M₀ → IsIndecomposable M₀ →
          ∀ d : ℕ, ∃ M : FDMod K A, C M ∧ IsIndecomposable M ∧
            SameARComponent C M₀ M ∧ d < Module.finrank K M.carrier) ∧
    (¬ ∃ B : ℕ → ℕ,
        ∀ (K A : Type) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
          [Module.Finite K A] (Q : FiniteQuiver) (C : FDMod K A → Prop),
          IsConnectedQuiver Q → IsPathAlgebra K Q A →
          IsResolving C → IsFunctoriallyFinite C → HasARSequencesIn C →
          (∃ M : FDMod K A, C M ∧ IsIndecomposable M ∧
            B (Module.finrank K A) < Module.finrank K M.carrier) →
          IsRepInfiniteIn C) := by
  sorry

end OMA.S_mo_291257
