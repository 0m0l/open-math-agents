import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.Sheaves.Abelian

/-!
# Cohomology of the sheaf of horizontal sections of an algebraic connection

Source: https://mathoverflow.net/questions/417299

Let `π : X ⟶ S` be a flat morphism between Noetherian, integral schemes of characteristic zero,
let `ℰ` be a finite locally free `𝒪_X`-module on `X`, and let `∇ : ℰ → Ω¹_{X/S} ⊗_{𝒪_X} ℰ` be
an `𝒪_S`-linear algebraic connection. Denote by `ℰ^∇ = ker ∇` the Zariski sheaf of horizontal
sections (`∇`-constants) of `ℰ`. The question asks whether the first Zariski sheaf cohomology
group `H¹(X, ℰ^∇)` is trivial.

Conventions:
* Characteristic zero is expressed by `IsCharZeroScheme X` (every nonzero natural number is
  invertible in `Γ(X, ⊤)`, equivalently `X` is a `ℚ`-scheme, so every stalk has characteristic
  zero).
* A finite locally free `𝒪_X`-module is an `ℰ : X.Modules` admitting locally free generating data
  with finite index sets.
* Since `(Ω¹_{X/S} ⊗_{𝒪_X} ℰ)(U) ≅ Ω¹_{𝒪_X(U)/𝒪_S(V)} ⊗_{𝒪_X(U)} ℰ(U)` canonically for every
  affine open `U ⊆ X` mapping into an affine open `V ⊆ S`, and such affine opens form a basis of
  `X`, an algebraic `𝒪_S`-linear connection `∇` on `ℰ` relative to `π` is represented by a
  restriction-compatible family of additive maps `ℰ(U) →+ Ω¹_{𝒪_X(U)/𝒪_S(V)} ⊗_{𝒪_X(U)} ℰ(U)`
  satisfying the Leibniz rule (`𝒪_S(V)`-linearity follows from `D (π^#(a)) = 0`).
* A section `s ∈ ℰ(W)` is horizontal if its restriction to every affine open `U ≤ W` mapping into
  an affine open `V ⊆ S` lies in `ker ∇_{U, V}`. For locally free `ℰ` this subpresheaf is already
  an abelian sheaf on `X`, so `horizontalSheaf` is canonically its Zariski sheaf, and
  `CategoryTheory.Sheaf.H (horizontalSheaf D) 1` is Grothendieck's first sheaf cohomology
  `H¹(X, ℰ^∇)`.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace OMA.S_mo_417299

/-- A scheme has characteristic zero (is a `ℚ`-scheme) if every nonzero natural number is a unit
in its global sections ring. -/
def IsCharZeroScheme (X : Scheme.{0}) : Prop :=
  ∀ n : ℕ, n ≠ 0 → IsUnit (n : Γ(X, ⊤))

/-- An `𝒪_X`-module is finite locally free if it admits locally free generating data whose local
basis index types are all finite. -/
def IsFiniteLocallyFree {X : Scheme.{0}} (ℰ : X.Modules) : Prop :=
  ∃ q : SheafOfModules.LocalGeneratorsData.{0} ℰ,
    q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I

/-- Canonical `Γ(X, U)`-module structure on `ℰ.val.obj (op U)`. -/
abbrev secModule {X : Scheme.{0}} (ℰ : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (ℰ.val.obj (op U)) :=
  inferInstanceAs (Module (X.ringCatSheaf.obj.obj (op U)) (ℰ.val.obj (op U)))

/-- Canonical restriction map on `Ω¹_{𝒪_X(U)/𝒪_S(V)} ⊗_{𝒪_X(U)} ℰ(U)` for `U' ≤ U`, `V' ≤ V`. -/
noncomputable def connTargetMap {X S : Scheme.{0}} (π : X ⟶ S) (ℰ : X.Modules)
    {V V' : S.Opens} {U U' : X.Opens} (hV : V' ≤ V) (hU : U' ≤ U)
    (hUV : U ≤ π ⁻¹ᵁ V) (hUV' : U' ≤ π ⁻¹ᵁ V') :
    letI : Algebra Γ(S, V) Γ(X, U) := (π.appLE V U hUV).hom.toAlgebra
    letI : Algebra Γ(S, V') Γ(X, U') := (π.appLE V' U' hUV').hom.toAlgebra
    letI : Module Γ(X, U) (ℰ.val.obj (op U)) := secModule ℰ U
    letI : Module Γ(X, U') (ℰ.val.obj (op U')) := secModule ℰ U'
    TensorProduct Γ(X, U) (KaehlerDifferential Γ(S, V) Γ(X, U)) (ℰ.val.obj (op U)) →+
      TensorProduct Γ(X, U') (KaehlerDifferential Γ(S, V') Γ(X, U')) (ℰ.val.obj (op U')) :=
  letI : Algebra Γ(S, V) Γ(X, U) := (π.appLE V U hUV).hom.toAlgebra
  letI : Algebra Γ(S, V') Γ(X, U') := (π.appLE V' U' hUV').hom.toAlgebra
  letI : Module Γ(X, U) (ℰ.val.obj (op U)) := secModule ℰ U
  letI : Module Γ(X, U') (ℰ.val.obj (op U')) := secModule ℰ U'
  letI : Algebra Γ(S, V) Γ(S, V') := (S.presheaf.map (homOfLE hV).op).hom.toAlgebra
  letI : Algebra Γ(X, U) Γ(X, U') := (X.presheaf.map (homOfLE hU).op).hom.toAlgebra
  letI : Algebra Γ(S, V) Γ(X, U') :=
    ((π.appLE V' U' hUV').hom.comp (S.presheaf.map (homOfLE hV).op).hom).toAlgebra
  letI : IsScalarTower Γ(S, V) Γ(S, V') Γ(X, U') := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower Γ(S, V) Γ(X, U) Γ(X, U') :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          ((π.appLE_map hUV (homOfLE hU).op).trans (π.map_appLE hUV' (homOfLE hV).op).symm))
        a).symm
  let dMap := KaehlerDifferential.map Γ(S, V) Γ(S, V') Γ(X, U) Γ(X, U')
  let eMap : ℰ.val.obj (op U) →+ ℰ.val.obj (op U') :=
    (ℰ.val.map (homOfLE hU).op).hom.toAddMonoidHom
  TensorProduct.liftAddHom
    { toFun := fun ω =>
        { toFun := fun m => TensorProduct.tmul Γ(X, U') (dMap ω) (eMap m)
          map_zero' := (congrArg (TensorProduct.tmul Γ(X, U') (dMap ω)) eMap.map_zero).trans
            (TensorProduct.tmul_zero (ℰ.val.obj (op U')) (dMap ω))
          map_add' := fun m₁ m₂ =>
            (congrArg (TensorProduct.tmul Γ(X, U') (dMap ω)) (eMap.map_add m₁ m₂)).trans
              (TensorProduct.tmul_add (dMap ω) (eMap m₁) (eMap m₂)) }
      map_zero' := AddMonoidHom.ext fun m =>
        (congrArg (fun z => TensorProduct.tmul Γ(X, U') z (eMap m)) (map_zero dMap)).trans
          (TensorProduct.zero_tmul (KaehlerDifferential Γ(S, V') Γ(X, U')) (eMap m))
      map_add' := fun ω₁ ω₂ => AddMonoidHom.ext fun m =>
        (congrArg (fun z => TensorProduct.tmul Γ(X, U') z (eMap m)) (map_add dMap ω₁ ω₂)).trans
          (TensorProduct.add_tmul (dMap ω₁) (dMap ω₂) (eMap m)) }
    fun r ω m =>
      (congrArg (fun z => TensorProduct.tmul Γ(X, U') z (eMap m)) (dMap.map_smul r ω)).trans
        ((TensorProduct.smul_tmul (algebraMap Γ(X, U) Γ(X, U') r) (dMap ω) (eMap m)).trans
          (congrArg (TensorProduct.tmul Γ(X, U') (dMap ω))
            (PresheafOfModules.map_smul ℰ.val (homOfLE hU).op r m).symm))

/-- An `𝒪_S`-linear algebraic connection `∇ : ℰ → Ω¹_{X/S} ⊗_{𝒪_X} ℰ` on an `𝒪_X`-module `ℰ`
relative to `π : X ⟶ S`. -/
structure AlgebraicConnection {X S : Scheme.{0}} (π : X ⟶ S) (ℰ : X.Modules) where
  conn : ∀ (V : S.Opens) (U : X.Opens), IsAffineOpen V → IsAffineOpen U →
    ∀ (hUV : U ≤ π ⁻¹ᵁ V),
      letI : Algebra Γ(S, V) Γ(X, U) := (π.appLE V U hUV).hom.toAlgebra
      letI : Module Γ(X, U) (ℰ.val.obj (op U)) := secModule ℰ U
      ℰ.val.obj (op U) →+
        TensorProduct Γ(X, U) (KaehlerDifferential Γ(S, V) Γ(X, U)) (ℰ.val.obj (op U))
  leibniz : ∀ (V : S.Opens) (U : X.Opens) (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ π ⁻¹ᵁ V) (b : Γ(X, U)) (m : ℰ.val.obj (op U)),
    letI : Algebra Γ(S, V) Γ(X, U) := (π.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(X, U) (ℰ.val.obj (op U)) := secModule ℰ U
    conn V U hV hU hUV (b • m) =
      TensorProduct.tmul Γ(X, U) (KaehlerDifferential.D Γ(S, V) Γ(X, U) b) m +
        b • conn V U hV hU hUV m
  map_conn : ∀ {V V' : S.Opens} {U U' : X.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hVV : V' ≤ V) (hUU : U' ≤ U)
    (hUV : U ≤ π ⁻¹ᵁ V) (hUV' : U' ≤ π ⁻¹ᵁ V') (m : ℰ.val.obj (op U)),
    connTargetMap π ℰ hVV hUU hUV hUV' (conn V U hV hU hUV m) =
      conn V' U' hV' hU' hUV' (ℰ.val.map (homOfLE hUU).op m)

/-- Horizontal sections (`∇`-constants) of `ℰ` over a Zariski open `W ⊆ X`. -/
def horizontalSubgroup {X S : Scheme.{0}} {π : X ⟶ S} {ℰ : X.Modules}
    (D : AlgebraicConnection π ℰ) (W : X.Opens) : AddSubgroup (ℰ.val.obj (op W)) where
  carrier := { m | ∀ (V : S.Opens) (U : X.Opens) (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ π ⁻¹ᵁ V) (hUW : U ≤ W),
    D.conn V U hV hU hUV (ℰ.val.map (homOfLE hUW).op m) = 0 }
  zero_mem' := fun V U hV hU hUV hUW =>
    (congrArg (D.conn V U hV hU hUV) (map_zero (ℰ.val.map (homOfLE hUW).op).hom)).trans
      (map_zero (D.conn V U hV hU hUV))
  add_mem' := fun {m₁ m₂} h₁ h₂ V U hV hU hUV hUW =>
    (congrArg (D.conn V U hV hU hUV) (map_add (ℰ.val.map (homOfLE hUW).op).hom m₁ m₂)).trans
      ((map_add (D.conn V U hV hU hUV) _ _).trans
        ((congrArg₂ (· + ·) (h₁ V U hV hU hUV hUW) (h₂ V U hV hU hUV hUW)).trans (add_zero 0)))
  neg_mem' := fun {m} hm V U hV hU hUV hUW =>
    (congrArg (D.conn V U hV hU hUV) (map_neg (ℰ.val.map (homOfLE hUW).op).hom m)).trans
      ((map_neg (D.conn V U hV hU hUV) _).trans
        ((congrArg Neg.neg (hm V U hV hU hUV hUW)).trans neg_zero))

/-- Presheaf of horizontal sections `ℰ^∇ = ker ∇` on the Zariski site of `X`. -/
noncomputable def horizontalPresheaf {X S : Scheme.{0}} {π : X ⟶ S} {ℰ : X.Modules}
    (D : AlgebraicConnection π ℰ) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj W := AddCommGrpCat.of (horizontalSubgroup D W.unop)
  map {W₁ _} f := AddCommGrpCat.ofHom
    { toFun := fun m =>
        ⟨ℰ.val.map f m.1, fun V U hV hU hUV hUW =>
          have hm : ∀ (V : S.Opens) (U : X.Opens) (hV : IsAffineOpen V) (hU : IsAffineOpen U)
              (hUV : U ≤ π ⁻¹ᵁ V) (hUW : U ≤ W₁.unop),
              D.conn V U hV hU hUV (ℰ.val.map (homOfLE hUW).op m.1) = 0 := m.2
          (congrArg (D.conn V U hV hU hUV)
            (PresheafOfModules.map_comp_apply ℰ.val f (homOfLE hUW).op m.1).symm).trans
            (hm V U hV hU hUV (hUW.trans (leOfHom f.unop)))⟩
      map_zero' := Subtype.ext (map_zero (ℰ.val.map f).hom)
      map_add' := fun a b => Subtype.ext (map_add (ℰ.val.map f).hom a.1 b.1) }
  map_id W := AddCommGrpCat.ext fun m =>
    Subtype.ext (congrArg (fun h => h.hom m.1) (ℰ.val.map_id W))
  map_comp f g := AddCommGrpCat.ext fun m =>
    Subtype.ext (PresheafOfModules.map_comp_apply ℰ.val f g m.1)

/-- Zariski abelian sheaf `ℰ^∇ = ker ∇` of horizontal sections of `∇` on `X`. -/
noncomputable def horizontalSheaf {X S : Scheme.{0}} {π : X ⟶ S} {ℰ : X.Modules}
    (D : AlgebraicConnection π ℰ) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (horizontalPresheaf D)

/-- For every flat morphism `π : X ⟶ S` between Noetherian, integral schemes of characteristic zero,
every finite locally free `𝒪_X`-module `ℰ`, and every `𝒪_S`-linear algebraic connection `∇` on `ℰ`,
the first Zariski sheaf cohomology group `H¹(X, ℰ^∇)` is trivial. -/
theorem main :
    ∀ (X S : Scheme.{0}) [IsNoetherian X] [IsNoetherian S]
      [IsIntegral X] [IsIntegral S],
      IsCharZeroScheme X → IsCharZeroScheme S →
      ∀ (π : X ⟶ S) [Flat π] (ℰ : X.Modules),
        IsFiniteLocallyFree ℰ →
        ∀ (D : AlgebraicConnection π ℰ),
          Subsingleton (CategoryTheory.Sheaf.H (horizontalSheaf D) 1) := by
  sorry

end OMA.S_mo_417299
