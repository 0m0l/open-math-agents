import Mathlib

/-!
# Predecessors and successors of regular silting objects for wild hereditary algebras

Let `Λ` be a connected finite-dimensional wild hereditary algebra over a field `k`, and let
`D^b(Λ)` be the bounded derived category of finitely generated left `Λ`-modules. A basic silting
object `T` in `D^b(Λ)` is called *regular* if every indecomposable direct summand of `T` is
isomorphic to a shift of an indecomposable regular `Λ`-module (i.e., an indecomposable module that
is neither preprojective nor preinjective).

Question: In the silting quiver of `D^b(Λ)`, can a shift `Λ[m]` of `Λ` occur as a predecessor of a
regular silting object `T`, or as a successor of a regular silting object `T`?

We formalize the affirmative answer to both questions simultaneously (even over an algebraically
closed field `k`): there exists a connected finite-dimensional wild hereditary algebra `Λ` over an
algebraically closed field `k` whose bounded derived category `D^b(Λ)` contains both a regular
silting object having a shift `Λ[m]` as a predecessor and a regular silting object having a shift
`Λ[m]` as a successor in the silting quiver.

*Reference:* [MathOverflow 278657](https://mathoverflow.net/questions/278657)
-/

namespace OMA.S_mo_278657

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- A ring `Λ` is (left) hereditary if every submodule of a projective left `Λ`-module is
projective. -/
def IsHereditaryRing (Λ : Type) [Ring Λ] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module Λ P],
    Module.Projective Λ P → ∀ (N : Submodule Λ P), Module.Projective Λ N

/-- A ring `Λ` is connected (two-sidedly indecomposable) if it is nontrivial and has no central
idempotents other than `0` and `1`. -/
def IsConnectedRing (Λ : Type) [Ring Λ] : Prop :=
  Nontrivial Λ ∧ ∀ e : Λ, e * e = e → (∀ a : Λ, e * a = a * e) → e = 0 ∨ e = 1

/-- An object `X` of a preadditive category with zero object and binary biproducts is
indecomposable if it is nonzero and admits no decomposition `X ≅ A ⊞ B` with both `A` and `B`
nonzero. -/
def IsIndecomposableObj {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (A B : C), Nonempty (X ≅ A ⊞ B) → IsZero A ∨ IsZero B

/-- Given a `k`-algebra homomorphism `ρ : Λ →ₐ[k] Matrix (Fin n) (Fin n) k⟨x, y⟩` (corresponding to
a `Λ`-`k⟨x, y⟩`-bimodule `B` free of finite rank `n` as a right `k⟨x, y⟩`-module), a finitely
generated left `Λ`-module `M` realizes the tensor product `B ⊗_{k⟨x, y⟩} V` for a left
`k⟨x, y⟩`-module `V` if `M` is `k`-linearly isomorphic to `Fin n → V` intertwining the induced left
`Λ`-action `(a • v)_i = ∑_j ρ(a)_{i,j} • v_j`. -/
def IsWildTensorModule (k : Type) [Field k] {Λ : Type} [Ring Λ] [Algebra k Λ]
    {n : ℕ} (ρ : Λ →ₐ[k] Matrix (Fin n) (Fin n) (FreeAlgebra k (Fin 2)))
    (V : Type) [AddCommGroup V] [Module k V] [Module (FreeAlgebra k (Fin 2)) V]
    [IsScalarTower k (FreeAlgebra k (Fin 2)) V] (M : FGModuleCat.{0} Λ) : Prop :=
  ∃ e : (Fin n → V) →+ M.obj,
    Function.Bijective e ∧
      (∀ (c : k) (v : Fin n → V), e (c • v) = algebraMap k Λ c • e v) ∧
      (∀ (a : Λ) (v : Fin n → V), e (fun i => ∑ j, (ρ a i j) • v j) = a • e v)

/-- A finite-dimensional `k`-algebra `Λ` is wild (of wild representation type) if there exists a
`Λ`-`k⟨x, y⟩`-bimodule `B`, free of finite rank as a right `k⟨x, y⟩`-module, such that the functor
`B ⊗_{k⟨x, y⟩} - : mod k⟨x, y⟩ → mod Λ` preserves indecomposability and reflects isomorphism
classes. -/
def IsWildAlgebra (k Λ : Type) [Field k] [Ring Λ] [Algebra k Λ] [IsNoetherianRing Λ] : Prop :=
  ∃ (n : ℕ) (ρ : Λ →ₐ[k] Matrix (Fin n) (Fin n) (FreeAlgebra k (Fin 2))),
    (∀ (V : Type) [AddCommGroup V] [Module k V] [Module (FreeAlgebra k (Fin 2)) V]
      [IsScalarTower k (FreeAlgebra k (Fin 2)) V],
      FiniteDimensional k V → ∃ M : FGModuleCat.{0} Λ, IsWildTensorModule k ρ V M) ∧
    (∀ (V : Type) [AddCommGroup V] [Module k V] [Module (FreeAlgebra k (Fin 2)) V]
      [IsScalarTower k (FreeAlgebra k (Fin 2)) V] (M : FGModuleCat.{0} Λ),
      FiniteDimensional k V → IsWildTensorModule k ρ V M →
      IsIndecomposableObj (ModuleCat.of (FreeAlgebra k (Fin 2)) V) →
      IsIndecomposableObj M) ∧
    (∀ (V : Type) [AddCommGroup V] [Module k V] [Module (FreeAlgebra k (Fin 2)) V]
      [IsScalarTower k (FreeAlgebra k (Fin 2)) V]
      (W : Type) [AddCommGroup W] [Module k W] [Module (FreeAlgebra k (Fin 2)) W]
      [IsScalarTower k (FreeAlgebra k (Fin 2)) W] (M N : FGModuleCat.{0} Λ),
      FiniteDimensional k V → FiniteDimensional k W →
      IsWildTensorModule k ρ V M → IsWildTensorModule k ρ W N →
      Nonempty (M ≅ N) → Nonempty (V ≃ₗ[FreeAlgebra k (Fin 2)] W))

/-- A connected finite-dimensional wild hereditary algebra over a field `k`. -/
def IsWildHereditaryAlgebra (k Λ : Type) [Field k] [Ring Λ] [Algebra k Λ]
    [IsNoetherianRing Λ] : Prop :=
  FiniteDimensional k Λ ∧ IsConnectedRing Λ ∧ IsHereditaryRing Λ ∧ IsWildAlgebra k Λ

/-- A short complex `0 → L → E → M → 0` in `mod Λ` is an almost split (Auslander–Reiten) sequence
if it is short exact, non-split, `L → E` is left almost split, and `E → M` is right almost split. -/
def IsAlmostSplitSequence {Λ : Type} [Ring Λ] [IsNoetherianRing Λ]
    (S : ShortComplex (FGModuleCat.{0} Λ)) : Prop :=
  S.ShortExact ∧ ¬ IsSplitEpi S.g ∧
    (∀ (U : FGModuleCat.{0} Λ) (u : S.X₁ ⟶ U), ¬ IsSplitMono u → ∃ u' : S.X₂ ⟶ U, S.f ≫ u' = u) ∧
    (∀ (V : FGModuleCat.{0} Λ) (v : V ⟶ S.X₃), ¬ IsSplitEpi v → ∃ v' : V ⟶ S.X₂, v' ≫ S.g = v)

/-- Indecomposable preprojective modules `τ⁻ⁿ P` (`n ≥ 0`, `P` indecomposable projective) in
`mod Λ`. -/
inductive IsPreprojective {Λ : Type} [Ring Λ] [IsNoetherianRing Λ] : FGModuleCat.{0} Λ → Prop
  | proj (P : FGModuleCat.{0} Λ) : IsIndecomposableObj P → Projective P → IsPreprojective P
  | step (S : ShortComplex (FGModuleCat.{0} Λ)) :
      IsAlmostSplitSequence S → IsPreprojective S.X₁ → IsIndecomposableObj S.X₃ →
      IsPreprojective S.X₃

/-- Indecomposable preinjective modules `τⁿ I` (`n ≥ 0`, `I` indecomposable injective) in
`mod Λ`. -/
inductive IsPreinjective {Λ : Type} [Ring Λ] [IsNoetherianRing Λ] : FGModuleCat.{0} Λ → Prop
  | inj (I : FGModuleCat.{0} Λ) : IsIndecomposableObj I → Injective I → IsPreinjective I
  | step (S : ShortComplex (FGModuleCat.{0} Λ)) :
      IsAlmostSplitSequence S → IsPreinjective S.X₃ → IsIndecomposableObj S.X₁ →
      IsPreinjective S.X₁

/-- An indecomposable module in `mod Λ` is regular if it is neither preprojective nor
preinjective. -/
def IsIndecomposableRegular {Λ : Type} [Ring Λ] [IsNoetherianRing Λ]
    (M : FGModuleCat.{0} Λ) : Prop :=
  IsIndecomposableObj M ∧ ¬ IsPreprojective M ∧ ¬ IsPreinjective M

/-- Embedding of a finitely generated `Λ`-module `M` in degree `0` of the bounded derived category
`D^b(Λ) = DerivedCategory.Bounded (FGModuleCat.{0} Λ)`. -/
noncomputable def moduleToBounded {Λ : Type} [Ring Λ] [IsNoetherianRing Λ]
    [HasDerivedCategory (FGModuleCat.{0} Λ)] (M : FGModuleCat.{0} Λ) :
    DerivedCategory.Bounded (FGModuleCat.{0} Λ) :=
  ⟨(DerivedCategory.singleFunctor (FGModuleCat.{0} Λ) 0).obj M,
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

/-- The regular left module `Λ` viewed as an object in degree `0` of `D^b(Λ)`. -/
noncomputable def regBoundedObj (Λ : Type) [Ring Λ] [IsNoetherianRing Λ]
    [HasDerivedCategory (FGModuleCat.{0} Λ)] :
    DerivedCategory.Bounded (FGModuleCat.{0} Λ) :=
  moduleToBounded (FGModuleCat.of Λ Λ)

/-- The thick triangulated subcategory `thick(T)` generated by `T`: the smallest full subcategory
containing `T` and closed under zero objects, isomorphisms, shifts, cones of distinguished
triangles, and direct summands. -/
inductive InThickClosure {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (T : C) : C → Prop
  | self : InThickClosure T T
  | zero {X : C} : IsZero X → InThickClosure T X
  | of_iso {X Y : C} : InThickClosure T X → (X ≅ Y) → InThickClosure T Y
  | shift {X : C} : InThickClosure T X → (n : ℤ) → InThickClosure T (X⟦n⟧)
  | cone {TR : Triangle C} :
      TR ∈ distTriang C → InThickClosure T TR.obj₁ → InThickClosure T TR.obj₂ →
      InThickClosure T TR.obj₃
  | summand {X Y : C} : InThickClosure T (X ⊞ Y) → InThickClosure T X

/-- An object `T` is basic (multiplicity-free) if it decomposes as a finite biproduct of pairwise
non-isomorphic indecomposable objects. -/
def IsBasicObj {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] (T : C) : Prop :=
  ∃ (r : ℕ) (X : Fin r → C),
    (∀ i, IsIndecomposableObj (X i)) ∧
    (∀ i j, Nonempty (X i ≅ X j) → i = j) ∧
    Nonempty (T ≅ ⨁ X)

/-- An object `T` of a triangulated category `C` is a basic silting object if `T` is basic,
`Hom_C(T, T⟦n⟧) = 0` for all `n > 0`, and `thick(T) = C`. -/
def IsBasicSilting {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : C) : Prop :=
  IsBasicObj T ∧
    (∀ (n : ℤ), 0 < n → ∀ (f : T ⟶ T⟦n⟧), f = 0) ∧
    (∀ X : C, InThickClosure T X)

/-- A basic silting object `T` of `D^b(Λ)` is a regular silting object if every indecomposable
direct summand of `T` is isomorphic to a shift `M⟦n⟧` of an indecomposable regular `Λ`-module `M`.
-/
def IsRegularSilting {Λ : Type} [Ring Λ] [IsNoetherianRing Λ]
    [HasDerivedCategory (FGModuleCat.{0} Λ)]
    (T : DerivedCategory.Bounded (FGModuleCat.{0} Λ)) : Prop :=
  IsBasicSilting T ∧
    ∀ (S R : DerivedCategory.Bounded (FGModuleCat.{0} Λ)),
      Nonempty (T ≅ S ⊞ R) → IsIndecomposableObj S →
      ∃ (M : FGModuleCat.{0} Λ) (n : ℤ),
        IsIndecomposableRegular M ∧ Nonempty (S ≅ (moduleToBounded M)⟦n⟧)

/-- The additive closure `add(M)`: direct summands of finite biproducts of copies of `M`. -/
def InAdd {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] (M E : C) : Prop :=
  ∃ (r : ℕ) (R : C), Nonempty ((⨁ fun _ : Fin r => M) ≅ E ⊞ R)

/-- A morphism `f : X ⟶ E` is a minimal left `add(M)`-approximation of `X` if `E ∈ add(M)`, every
morphism `X ⟶ E'` with `E' ∈ add(M)` factors through `f`, and every endomorphism `φ : E ⟶ E` with
`f ≫ φ = f` is an isomorphism. -/
def IsMinimalLeftAddApprox {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] (M : C) {X E : C} (f : X ⟶ E) : Prop :=
  InAdd M E ∧
    (∀ (E' : C), InAdd M E' → ∀ (u : X ⟶ E'), ∃ v : E ⟶ E', f ≫ v = u) ∧
    (∀ (φ : E ⟶ E), f ≫ φ = f → IsIso φ)

/-- An arrow `U → V` in the silting quiver of a triangulated category `C`: `U` and `V` are basic
silting objects and `V` is an irreducible left silting mutation of `U` given by replacing an
indecomposable direct summand `X` of `U ≅ X ⊞ M` (with `X ∉ add(M)`) by the cone `Y` of a minimal
left `add(M)`-approximation `f : X ⟶ E` in a distinguished triangle `X ⟶ E ⟶ Y ⟶ X⟦1⟧`. -/
def SiltingQuiverArrow {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (U V : C) : Prop :=
  IsBasicSilting U ∧ IsBasicSilting V ∧
    ∃ (X M E Y : C) (f : X ⟶ E) (g : E ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
      IsIndecomposableObj X ∧ ¬ InAdd M X ∧
      Nonempty (U ≅ X ⊞ M) ∧
      IsMinimalLeftAddApprox M f ∧
      Triangle.mk f g h ∈ distTriang C ∧
      Nonempty (V ≅ Y ⊞ M)

/-- `S` is a predecessor of `T` in the silting quiver of `C` if there is a directed path from `S`
to `T` of length at least `1`. -/
def IsSiltingPredecessor {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (S T : C) : Prop :=
  Relation.TransGen SiltingQuiverArrow S T

/-- `S` is a successor of `T` in the silting quiver of `C` if there is a directed path from `T` to
`S` of length at least `1`. -/
def IsSiltingSuccessor {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (S T : C) : Prop :=
  Relation.TransGen SiltingQuiverArrow T S

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k)
      (Λ : Type) (_ : Ring Λ) (_ : Algebra k Λ) (_ : IsNoetherianRing Λ)
      (_ : HasDerivedCategory.{1} (FGModuleCat.{0} Λ)),
      IsWildHereditaryAlgebra k Λ ∧
      (∃ (T : DerivedCategory.Bounded (FGModuleCat.{0} Λ)) (m : ℤ),
        IsRegularSilting T ∧ IsSiltingPredecessor ((regBoundedObj Λ)⟦m⟧) T) ∧
      (∃ (T : DerivedCategory.Bounded (FGModuleCat.{0} Λ)) (m : ℤ),
        IsRegularSilting T ∧ IsSiltingSuccessor ((regBoundedObj Λ)⟦m⟧) T) := by
  sorry

end OMA.S_mo_278657
