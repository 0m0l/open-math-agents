import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Monoidal compatibility of derived equivalences from noncommutative dg-algebra zig-zags

Source: https://mathoverflow.net/questions/87800

Let `R` and `S` be graded-commutative differential graded algebras over a field `k`, and suppose
they are linked by a zig-zag of dg-algebra quasi-isomorphisms `R ← X → S` whose middle dg-algebra
`X` is not assumed graded-commutative. This zig-zag still induces an equivalence
`F = (- ⊗^L_X S) ∘ Res_f : D(R) ⥤ D(S)` between the derived categories of right dg-modules. The
question asks whether this equivalence is compatible with the derived tensor product monoidal
structures on `D(R)` and `D(S)`.

Conventions:
* Differential graded `k`-algebras and right dg-modules are cohomologically `ℤ`-graded (`deg d = 1`)
  with the Koszul sign rule `(-1)^p` (`Int.negOnePow`). Graded commutativity of `A` requires
  `a * b = (-1)^(p * q) • (b * a)` for `a ∈ A^p`, `b ∈ A^q`, together with `a * a = 0` for
  odd-degree homogeneous `a`.
* For a dg-algebra `A`, `DerivedCat A` is the categorical localization of the category `DGModCat A`
  of right dg-`A`-modules at the class `quasiIso A` of quasi-isomorphisms (`CategoryTheory`
  localization).
* Extension of scalars `P ⊗_X S` along `g : X → S` and the tensor product `M ⊗_R N` over a
  graded-commutative dg-algebra `R` (using the Koszul left action `r · n = (-1)^(p * q) (n · r)`)
  are specified up to unique dg-module isomorphism by their universal properties for balanced
  `k`-bilinear maps.
* Derived functors are evaluated on K-projective (homotopically projective) right dg-modules in the
  sense of Spaltenstein and Keller: for K-projective `M, N` over `R`, `M ⊗_R N` represents
  `M ⊗^L_R N`; for K-projective resolutions `PM → Res_f M`, `PN → Res_f N`, and
  `PMN → Res_f (M ⊗_R N)` over `X`, `FM = PM ⊗_X S` and `FN = PN ⊗_X S` are K-projective over `S`
  representing `F(M)` and `F(N)`, `FMN = PMN ⊗_X S` represents `F(M ⊗^L_R N)`, and `FM ⊗_S FN`
  represents `F(M) ⊗^L_S F(N)`.
* `main` states that `F` preserves derived tensor products (yielding an isomorphism
  `F(M ⊗^L_R N) ≅ F(M) ⊗^L_S F(N)` in `D(S)` for every such zig-zag and pair `M, N`).
-/

namespace OMA.S_mo_87800

/-- A cohomologically `ℤ`-graded associative unital differential graded algebra over `k`. -/
structure DGAlgebra (k : Type*) [CommRing k] where
  carrier : Type
  [instRing : Ring carrier]
  [instAlgebra : Algebra k carrier]
  part : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal part
  one_mem : (1 : carrier) ∈ part 0
  mul_mem : ∀ {p q : ℤ} {a b : carrier}, a ∈ part p → b ∈ part q → a * b ∈ part (p + q)
  diff : carrier →ₗ[k] carrier
  diff_mem : ∀ {n : ℤ} {a : carrier}, a ∈ part n → diff a ∈ part (n + 1)
  diff_diff : ∀ a : carrier, diff (diff a) = 0
  leibniz : ∀ {p : ℤ} {a : carrier}, a ∈ part p → ∀ b : carrier,
    diff (a * b) = diff a * b + p.negOnePow • (a * diff b)

instance instRingDGAlgebra {k : Type*} [CommRing k] (A : DGAlgebra k) : Ring A.carrier :=
  A.instRing

instance instAlgebraDGAlgebra {k : Type*} [CommRing k] (A : DGAlgebra k) : Algebra k A.carrier :=
  A.instAlgebra

/-- Strict graded commutativity of a differential graded `k`-algebra. -/
def DGAlgebra.IsGradedCommutative {k : Type*} [CommRing k] (A : DGAlgebra k) : Prop :=
  (∀ {p q : ℤ} {a b : A.carrier}, a ∈ A.part p → b ∈ A.part q →
    a * b = (p * q).negOnePow • (b * a)) ∧
  (∀ {p : ℤ} {a : A.carrier}, Odd p → a ∈ A.part p → a * a = 0)

/-- A degree-`0` morphism of differential graded `k`-algebras. -/
structure DGAlgHom {k : Type*} [CommRing k] (A B : DGAlgebra k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_mem : ∀ {n : ℤ} {a : A.carrier}, a ∈ A.part n → toAlgHom a ∈ B.part n
  map_diff : ∀ a : A.carrier, toAlgHom (A.diff a) = B.diff (toAlgHom a)

/-- A morphism of dg-`k`-algebras is a quasi-isomorphism when it induces an isomorphism on
cohomology `H^n(A) → H^n(B)` in every degree `n : ℤ`. -/
def DGAlgHom.IsQuasiIso {k : Type*} [CommRing k] {A B : DGAlgebra k} (f : DGAlgHom A B) : Prop :=
  (∀ (n : ℤ) (b : B.carrier), b ∈ B.part n → B.diff b = 0 →
    ∃ a : A.carrier, a ∈ A.part n ∧ A.diff a = 0 ∧
      ∃ c : B.carrier, c ∈ B.part (n - 1) ∧ f.toAlgHom a - b = B.diff c) ∧
  (∀ (n : ℤ) (a : A.carrier), a ∈ A.part n → A.diff a = 0 →
    (∃ c : B.carrier, c ∈ B.part (n - 1) ∧ f.toAlgHom a = B.diff c) →
    ∃ a' : A.carrier, a' ∈ A.part (n - 1) ∧ a = A.diff a')

/-- A cohomologically `ℤ`-graded right differential graded module over a dg-`k`-algebra `A`. -/
structure DGModule {k : Type*} [CommRing k] (A : DGAlgebra k) where
  carrier : Type
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module k carrier]
  smulRight : carrier →ₗ[k] A.carrier →ₗ[k] carrier
  smulRight_one : ∀ m : carrier, smulRight m 1 = m
  smulRight_mul : ∀ (m : carrier) (a b : A.carrier),
    smulRight (smulRight m a) b = smulRight m (a * b)
  part : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal part
  smulRight_mem : ∀ {p q : ℤ} {m : carrier} {a : A.carrier},
    m ∈ part p → a ∈ A.part q → smulRight m a ∈ part (p + q)
  diff : carrier →ₗ[k] carrier
  diff_mem : ∀ {n : ℤ} {m : carrier}, m ∈ part n → diff m ∈ part (n + 1)
  diff_diff : ∀ m : carrier, diff (diff m) = 0
  leibniz : ∀ {p : ℤ} {m : carrier}, m ∈ part p → ∀ a : A.carrier,
    diff (smulRight m a) = smulRight (diff m) a + p.negOnePow • smulRight m (A.diff a)

instance instAddCommGroupDGModule {k : Type*} [CommRing k] {A : DGAlgebra k} (M : DGModule A) :
    AddCommGroup M.carrier :=
  M.instAddCommGroup

instance instModuleDGModule {k : Type*} [CommRing k] {A : DGAlgebra k} (M : DGModule A) :
    Module k M.carrier :=
  M.instModule

/-- A degree-`0` morphism of right dg-`A`-modules. -/
structure DGModHom {k : Type*} [CommRing k] {A : DGAlgebra k} (M N : DGModule A) where
  toLinearMap : M.carrier →ₗ[k] N.carrier
  map_smulRight : ∀ (m : M.carrier) (a : A.carrier),
    toLinearMap (M.smulRight m a) = N.smulRight (toLinearMap m) a
  map_mem : ∀ {n : ℤ} {m : M.carrier}, m ∈ M.part n → toLinearMap m ∈ N.part n
  map_diff : ∀ m : M.carrier, toLinearMap (M.diff m) = N.diff (toLinearMap m)

instance instCategoryDGModule {k : Type*} [CommRing k] (A : DGAlgebra k) :
    CategoryTheory.Category (DGModule A) where
  Hom M N := DGModHom M N
  id _ :=
    { toLinearMap := LinearMap.id
      map_smulRight := fun _ _ => rfl
      map_mem := fun hm => hm
      map_diff := fun _ => rfl }
  comp φ ψ :=
    { toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
      map_smulRight := fun m a =>
        (congr_arg ψ.toLinearMap (φ.map_smulRight m a)).trans (ψ.map_smulRight _ a)
      map_mem := fun hm => ψ.map_mem (φ.map_mem hm)
      map_diff := fun m => (congr_arg ψ.toLinearMap (φ.map_diff m)).trans (ψ.map_diff _) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A morphism of right dg-`A`-modules is a quasi-isomorphism when it induces an isomorphism on
cohomology `H^n(M) → H^n(N)` in every degree `n : ℤ`. -/
def DGModHom.IsQuasiIso {k : Type*} [CommRing k] {A : DGAlgebra k} {M N : DGModule A}
    (φ : DGModHom M N) : Prop :=
  (∀ (n : ℤ) (y : N.carrier), y ∈ N.part n → N.diff y = 0 →
    ∃ x : M.carrier, x ∈ M.part n ∧ M.diff x = 0 ∧
      ∃ z : N.carrier, z ∈ N.part (n - 1) ∧ φ.toLinearMap x - y = N.diff z) ∧
  (∀ (n : ℤ) (x : M.carrier), x ∈ M.part n → M.diff x = 0 →
    (∃ z : N.carrier, z ∈ N.part (n - 1) ∧ φ.toLinearMap x = N.diff z) →
    ∃ x' : M.carrier, x' ∈ M.part (n - 1) ∧ x = M.diff x')

/-- The morphism property of quasi-isomorphisms in `DGModule A`, whose categorical localization is
the derived category `D(A)`. -/
def quasiIso {k : Type*} [CommRing k] (A : DGAlgebra k) :
    CategoryTheory.MorphismProperty (DGModule A) :=
  fun _ _ φ => φ.IsQuasiIso

/-- Two right dg-`A`-modules are isomorphic in the derived category `D(A)` when their images under
the localization functor `DGModule A ⥤ (quasiIso A).Localization` are isomorphic. -/
def DerivedIso {k : Type*} [CommRing k] {A : DGAlgebra k} (M N : DGModule A) : Prop :=
  Nonempty ((quasiIso A).Q.obj M ≅ (quasiIso A).Q.obj N)

/-- A right dg-`A`-module is acyclic when its cohomology vanishes in every degree `n : ℤ`. -/
def IsAcyclic {k : Type*} [CommRing k] {A : DGAlgebra k} (E : DGModule A) : Prop :=
  ∀ (n : ℤ) (e : E.carrier), e ∈ E.part n → E.diff e = 0 →
    ∃ e' : E.carrier, e' ∈ E.part (n - 1) ∧ e = E.diff e'

/-- A morphism `φ : M → N` of right dg-`A`-modules is null-homotopic when `φ = d_N ∘ h + h ∘ d_M`
for a degree-`(-1)` right `A`-linear map `h : M → N`. -/
def IsNullHomotopic {k : Type*} [CommRing k] {A : DGAlgebra k} {M N : DGModule A}
    (φ : DGModHom M N) : Prop :=
  ∃ h : M.carrier →ₗ[k] N.carrier,
    (∀ {n : ℤ} {m : M.carrier}, m ∈ M.part n → h m ∈ N.part (n - 1)) ∧
    (∀ (m : M.carrier) (a : A.carrier), h (M.smulRight m a) = N.smulRight (h m) a) ∧
    (∀ m : M.carrier, φ.toLinearMap m = N.diff (h m) + h (M.diff m))

/-- A right dg-`A`-module `P` is K-projective (homotopically projective) when every morphism from
`P` into an acyclic right dg-`A`-module is null-homotopic. -/
def IsKProjective {k : Type*} [CommRing k] {A : DGAlgebra k} (P : DGModule A) : Prop :=
  ∀ (E : DGModule A), IsAcyclic E → ∀ φ : DGModHom P E, IsNullHomotopic φ

/-- Restriction of scalars of a right dg-`B`-module along a dg-algebra morphism `f : A → B`. -/
def restrictScalars {k : Type*} [CommRing k] {A B : DGAlgebra k}
    (f : DGAlgHom A B) (M : DGModule B) : DGModule A where
  carrier := M.carrier
  instAddCommGroup := M.instAddCommGroup
  instModule := M.instModule
  smulRight := (M.smulRight.flip.comp f.toAlgHom.toLinearMap).flip
  smulRight_one m := (congr_arg (M.smulRight m) f.toAlgHom.map_one).trans (M.smulRight_one m)
  smulRight_mul m a b :=
    (M.smulRight_mul m (f.toAlgHom a) (f.toAlgHom b)).trans
      (congr_arg (M.smulRight m) (f.toAlgHom.map_mul a b).symm)
  part := M.part
  isInternal := M.isInternal
  smulRight_mem hm ha := M.smulRight_mem hm (f.map_mem ha)
  diff := M.diff
  diff_mem := M.diff_mem
  diff_diff := M.diff_diff
  leibniz hm a :=
    (M.leibniz hm (f.toAlgHom a)).trans
      (congr_arg (M.smulRight (M.diff _) (f.toAlgHom a) + ·)
        (congr_arg (_ • ·) (congr_arg (M.smulRight _) (f.map_diff a).symm)))

/-- `(Q, ι)` exhibits the extension of scalars `P ⊗_X S` of a right dg-`X`-module `P` along
`g : X → S`, characterized by its universal property for `X`-balanced `k`-bilinear maps. -/
def IsExtensionOfScalars {k : Type*} [CommRing k] {X S : DGAlgebra k}
    (g : DGAlgHom X S) (P : DGModule X) (Q : DGModule S)
    (ι : P.carrier →ₗ[k] S.carrier →ₗ[k] Q.carrier) : Prop :=
  (∀ (p : P.carrier) (x : X.carrier) (s : S.carrier),
    ι (P.smulRight p x) s = ι p (g.toAlgHom x * s)) ∧
  (∀ (p : P.carrier) (s s' : S.carrier), Q.smulRight (ι p s) s' = ι p (s * s')) ∧
  (∀ {i j : ℤ} {p : P.carrier} {s : S.carrier},
    p ∈ P.part i → s ∈ S.part j → ι p s ∈ Q.part (i + j)) ∧
  (∀ {i : ℤ} {p : P.carrier}, p ∈ P.part i → ∀ s : S.carrier,
    Q.diff (ι p s) = ι (P.diff p) s + i.negOnePow • ι p (S.diff s)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module k V] (β : P.carrier →ₗ[k] S.carrier →ₗ[k] V),
    (∀ (p : P.carrier) (x : X.carrier) (s : S.carrier),
      β (P.smulRight p x) s = β p (g.toAlgHom x * s)) →
    ∃! ψ : Q.carrier →ₗ[k] V, ∀ (p : P.carrier) (s : S.carrier), ψ (ι p s) = β p s)

/-- `(T, ι)` exhibits the tensor product `M ⊗_R N` of right dg-modules over a graded-commutative
dg-`k`-algebra `R` (with Koszul left action `r · n = (-1)^(p * q) • (n · r)`), characterized by its
universal property for graded `R`-balanced `k`-bilinear maps. -/
def IsTensorDGMod {k : Type*} [CommRing k] {R : DGAlgebra k}
    (M N T : DGModule R) (ι : M.carrier →ₗ[k] N.carrier →ₗ[k] T.carrier) : Prop :=
  (∀ {p q : ℤ} (m : M.carrier) {r : R.carrier} {n : N.carrier},
    r ∈ R.part p → n ∈ N.part q →
    ι (M.smulRight m r) n = (p * q).negOnePow • ι m (N.smulRight n r)) ∧
  (∀ (m : M.carrier) (n : N.carrier) (r : R.carrier),
    T.smulRight (ι m n) r = ι m (N.smulRight n r)) ∧
  (∀ {i j : ℤ} {m : M.carrier} {n : N.carrier},
    m ∈ M.part i → n ∈ N.part j → ι m n ∈ T.part (i + j)) ∧
  (∀ {i : ℤ} {m : M.carrier}, m ∈ M.part i → ∀ n : N.carrier,
    T.diff (ι m n) = ι (M.diff m) n + i.negOnePow • ι m (N.diff n)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module k V] (β : M.carrier →ₗ[k] N.carrier →ₗ[k] V),
    (∀ {p q : ℤ} (m : M.carrier) {r : R.carrier} {n : N.carrier},
      r ∈ R.part p → n ∈ N.part q →
      β (M.smulRight m r) n = (p * q).negOnePow • β m (N.smulRight n r)) →
    ∃! ψ : T.carrier →ₗ[k] V, ∀ (m : M.carrier) (n : N.carrier), ψ (ι m n) = β m n)

/-- Affirmative statement of MathOverflow 87800: for any zig-zag of dg-algebra quasi-isomorphisms
`R ← X → S` over a field `k` with `R` and `S` graded-commutative (and `X` not assumed commutative),
the induced derived equivalence `F = (- ⊗^L_X S) ∘ Res_f : D(R) ⥤ D(S)` is compatible with the
monoidal derived tensor product, yielding `F(M ⊗^L_R N) ≅ F(M) ⊗^L_S F(N)` in `D(S)`. -/
theorem main :
    ∀ (k : Type) [Field k] (R S X : DGAlgebra k) (f : DGAlgHom X R) (g : DGAlgHom X S),
      R.IsGradedCommutative → S.IsGradedCommutative → f.IsQuasiIso → g.IsQuasiIso →
      ∀ (M N MN : DGModule R) (ιR : M.carrier →ₗ[k] N.carrier →ₗ[k] MN.carrier)
        (PM PN PMN : DGModule X)
        (qM : DGModHom PM (restrictScalars f M))
        (qN : DGModHom PN (restrictScalars f N))
        (qMN : DGModHom PMN (restrictScalars f MN))
        (FM FN FMN T : DGModule S)
        (ιM : PM.carrier →ₗ[k] S.carrier →ₗ[k] FM.carrier)
        (ιN : PN.carrier →ₗ[k] S.carrier →ₗ[k] FN.carrier)
        (ιMN : PMN.carrier →ₗ[k] S.carrier →ₗ[k] FMN.carrier)
        (ιS : FM.carrier →ₗ[k] FN.carrier →ₗ[k] T.carrier),
        IsKProjective M → IsKProjective N → IsTensorDGMod M N MN ιR →
        IsKProjective PM → IsKProjective PN → IsKProjective PMN →
        qM.IsQuasiIso → qN.IsQuasiIso → qMN.IsQuasiIso →
        IsExtensionOfScalars g PM FM ιM →
        IsExtensionOfScalars g PN FN ιN →
        IsExtensionOfScalars g PMN FMN ιMN →
        IsTensorDGMod FM FN T ιS →
        DerivedIso FMN T := by
  sorry

end OMA.S_mo_87800
