import Mathlib

/-!
# Pullback in crystalline cohomology

Source: https://mathoverflow.net/questions/383738

Let `f : X ⟶ Y` be a morphism of schemes over a perfect field `k` of characteristic `p > 0`.
This file formalizes the small crystalline site `Cris(X/k)` via its dense affine subsite of
affine divided-power thickenings `(U, A, I, δ, q)` (Stacks Project Tag 07HL / 07IF), sheaves of
`O_{X/k}`-modules with respect to Zariski basic open covers, quasi-coherent crystals, the
crystalline pushforward `f_*`, and its left adjoint pullback
`f^* : E ↦ f⁻¹ E ⊗_{f⁻¹ O_{Y/k}} O_{X/k}`.

`main` states the complete resolution of both parts of MO 383738:
1. For every morphism `f : X ⟶ Y` of `k`-schemes (in particular, every flat or smooth morphism),
   pullback `f^*` sends every `Mod(O_{Y/k})`-short exact sequence of quasi-coherent crystals on
   `Y/k` to a `Mod(O_{X/k})`-short exact sequence of quasi-coherent crystals on `X/k` (and the
   pullbacks exist as quasi-coherent crystals).
2. In contrast, the two questions in MO 383738 are not equivalent: for every perfect field `k`
   of characteristic `p > 0`, there exists a smooth (hence flat) morphism `f : X ⟶ Y` of
   `k`-schemes and a monomorphism `ι : E₁ ↪ E₂` of sheaves of `O_{Y/k}`-modules whose pullback
   `f^* ι : f^* E₁ ⟶ f^* E₂` exists and fails to be a monomorphism (so `f⁻¹ O_{Y/k} → O_{X/k}`
   is not flat, even when `f` is smooth).
-/

namespace OMA.S_mo_383738

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

/-- An object of the affine crystalline site `CrisAff(X/k)`: an affine open `U` of `X` together
with a `k`-algebra `A`, a divided-power ideal `(I, dp)`, and a surjective `k`-algebra map
`q : A →+* Γ(X, U)` with kernel `I`. -/
structure CrisObj (k : Type) [CommRing k] (X : Scheme.{0}) (sX : X ⟶ Spec (.of k)) : Type 1 where
  U : X.Opens
  hU : IsAffineOpen U
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra k A]
  I : Ideal A
  dp : DividedPowers I
  q : A →+* Γ(X, U)
  q_surj : Function.Surjective q
  q_ker : RingHom.ker q = I
  q_comm : ∀ c : k,
    q (algebraMap k A c) = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U le_top).hom c

instance CrisObj.instCommRing {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) : CommRing T.A := T.commRing

instance CrisObj.instAlgebra {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (T : CrisObj k X sX) : Algebra k T.A := T.algebra

/-- A morphism `(U, A, I, dp) → (V, B, J, dp')` of affine divided-power thickenings compatible
with a morphism `f : X ⟶ Y` of `k`-schemes. -/
structure CrisHomOver {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (T : CrisObj k X sX) (T' : CrisObj k Y sY) : Type where
  hU : T.U ≤ f ⁻¹ᵁ T'.U
  ringHom : T'.A →+* T.A
  ringHom_k : ∀ c : k, ringHom (algebraMap k T'.A c) = algebraMap k T.A c
  isDP : T'.dp.IsDPMorphism T.dp ringHom
  comm : ∀ a : T'.A, T.q (ringHom a) = (f.appLE T'.U T.U hU).hom (T'.q a)

/-- A morphism in the affine crystalline site `CrisAff(X/k)`. -/
abbrev CrisHom {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T₁ T₂ : CrisObj k X sX) : Type :=
  CrisHomOver (𝟙 X) T₁ T₂

/-- Identity morphism in `CrisAff(X/k)`. -/
def CrisHom.id {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) : CrisHom T T where
  hU := le_rfl
  ringHom := RingHom.id T.A
  ringHom_k := fun _ => rfl
  isDP := ⟨le_of_eq (Ideal.map_id T.I), fun _ _ => rfl⟩
  comm := fun a =>
    Eq.symm (congrArg (fun g => g.hom (T.q a))
      (Eq.trans (Scheme.Hom.appLE_eq_app (𝟙 X) (U := T.U)) (Scheme.Hom.id_app T.U)))

/-- Composition of morphisms in `CrisAff(X/k)` with a morphism over `f : X ⟶ Y`. -/
def CrisHomOver.compLeft {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T₁ T₂ : CrisObj k X sX} {T' : CrisObj k Y sY}
    (ψ : CrisHom T₁ T₂) (φ : CrisHomOver f T₂ T') : CrisHomOver f T₁ T' where
  hU := fun _ hx => φ.hU (ψ.hU hx)
  ringHom := ψ.ringHom.comp φ.ringHom
  ringHom_k := fun c => Eq.trans (congrArg ψ.ringHom (φ.ringHom_k c)) (ψ.ringHom_k c)
  isDP := DividedPowers.IsDPMorphism.comp T₁.dp ψ.isDP φ.isDP
  comm := fun a =>
    Eq.trans (ψ.comm (φ.ringHom a))
      (Eq.trans (congrArg (Scheme.Hom.appLE (𝟙 X) T₂.U T₁.U ψ.hU).hom (φ.comm a))
        (congrArg (fun g => g.hom (T'.q a))
          (Eq.trans (Scheme.Hom.appLE_comp_appLE (𝟙 X) f T'.U T₂.U T₁.U φ.hU ψ.hU)
            (@Eq.rec _ (𝟙 X ≫ f)
              (fun h _ => ∀ e₁ e₂, (𝟙 X ≫ f).appLE T'.U T₁.U e₁ = h.appLE T'.U T₁.U e₂)
              (fun _ _ => rfl) f (Category.id_comp f) _ _))))

/-- Composition of a morphism over `f : X ⟶ Y` with a morphism in `CrisAff(Y/k)`. -/
def CrisHomOver.compRight {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    {T : CrisObj k X sX} {T'₁ T'₂ : CrisObj k Y sY}
    (φ : CrisHomOver f T T'₁) (θ : CrisHom T'₁ T'₂) : CrisHomOver f T T'₂ where
  hU := fun _ hx => θ.hU (φ.hU hx)
  ringHom := φ.ringHom.comp θ.ringHom
  ringHom_k := fun c => Eq.trans (congrArg φ.ringHom (θ.ringHom_k c)) (φ.ringHom_k c)
  isDP := DividedPowers.IsDPMorphism.comp T.dp φ.isDP θ.isDP
  comm := fun a =>
    Eq.trans (φ.comm (θ.ringHom a))
      (Eq.trans (congrArg (f.appLE T'₁.U T.U φ.hU).hom (θ.comm a))
        (congrArg (fun g => g.hom (T'₂.q a))
          (Eq.trans (Scheme.Hom.appLE_comp_appLE f (𝟙 Y) T'₂.U T'₁.U T.U θ.hU φ.hU)
            (@Eq.rec _ (f ≫ 𝟙 Y)
              (fun h _ => ∀ e₁ e₂, (f ≫ 𝟙 Y).appLE T'₂.U T.U e₁ = h.appLE T'₂.U T.U e₂)
              (fun _ _ => rfl) f (Category.comp_id f) _ _))))

/-- Composition of morphisms in `CrisAff(X/k)`. -/
def CrisHom.comp {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T₁ T₂ T₃ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) (φ : CrisHom T₂ T₃) : CrisHom T₁ T₃ :=
  CrisHomOver.compLeft ψ φ

/-- `φ : A →+* B` exhibits `B` as the localization of `A` away from `g`. -/
def IsAwayMap {A B : Type} [CommRing A] [CommRing B] (g : A) (φ : A →+* B) : Prop :=
  IsUnit (φ g) ∧
    (∀ b : B, ∃ (a : A) (n : ℕ), b * φ (g ^ n) = φ a) ∧
    (∀ a : A, φ a = 0 → ∃ n : ℕ, a * g ^ n = 0)

/-- A finite Zariski basic open cover of an affine PD-thickening `T`. -/
structure BasicCover {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (T : CrisObj k X sX) : Type 1 where
  m : ℕ
  g : Fin m → T.A
  span_top : ∃ c : Fin m → T.A, ∑ i, c i * g i = 1
  obj : Fin m → CrisObj k X sX
  mor : ∀ i, CrisHom (obj i) T
  isAway : ∀ i, IsAwayMap (g i) (mor i).ringHom

/-- An overlap thickening `D(g i * g j)` for a pair of pieces in a `BasicCover`. -/
structure BasicOverlap {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {T : CrisObj k X sX} (C : BasicCover T) (i j : Fin C.m) : Type 1 where
  obj : CrisObj k X sX
  p₁ : CrisHom obj (C.obj i)
  p₂ : CrisHom obj (C.obj j)
  comm : (p₁.comp (C.mor i)).ringHom = (p₂.comp (C.mor j)).ringHom
  isAway : IsAwayMap (C.g i * C.g j) (p₁.comp (C.mor i)).ringHom

/-- A presheaf of `O_{X/k}`-modules on `CrisAff(X/k)`. -/
structure CrisPMod (k : Type) [CommRing k] (X : Scheme.{0}) (sX : X ⟶ Spec (.of k)) : Type 2 where
  val : CrisObj k X sX → Type 1
  [addCommGroup : ∀ T, AddCommGroup (val T)]
  [module : ∀ T, Module T.A (val T)]
  map : ∀ {T₁ T₂}, CrisHom T₁ T₂ → val T₂ →+ val T₁
  map_smul : ∀ {T₁ T₂} (φ : CrisHom T₁ T₂) (a : T₂.A) (x : val T₂),
    map φ (a • x) = φ.ringHom a • map φ x
  map_id : ∀ T (x : val T), map (CrisHom.id T) x = x
  map_comp : ∀ {T₁ T₂ T₃} (ψ : CrisHom T₁ T₂) (φ : CrisHom T₂ T₃) (x : val T₃),
    map (ψ.comp φ) x = map ψ (map φ x)

instance CrisPMod.instAddCommGroup {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (E : CrisPMod k X sX) (T : CrisObj k X sX) :
    AddCommGroup (E.val T) := E.addCommGroup T

instance CrisPMod.instModule {k : Type} [CommRing k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (E : CrisPMod k X sX) (T : CrisObj k X sX) :
    Module T.A (E.val T) := E.module T

/-- The Zariski sheaf condition on `CrisAff(X/k)` with respect to basic open covers. -/
def IsZariskiSheaf {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (E : CrisPMod k X sX) : Prop :=
  ∀ (T : CrisObj k X sX) (C : BasicCover T),
    (∀ x : E.val T, (∀ i, E.map (C.mor i) x = 0) → x = 0) ∧
    (∀ s : ∀ i, E.val (C.obj i),
      (∀ (i j : Fin C.m) (O : BasicOverlap C i j), E.map O.p₁ (s i) = E.map O.p₂ (s j)) →
      ∃ x : E.val T, ∀ i, E.map (C.mor i) x = s i)

/-- A morphism of presheaves of `O_{X/k}`-modules. -/
structure CrisPModHom {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (E F : CrisPMod k X sX) : Type 1 where
  app : ∀ T, E.val T →ₗ[T.A] F.val T
  naturality : ∀ {T₁ T₂} (φ : CrisHom T₁ T₂) (x : E.val T₂),
    app T₁ (E.map φ x) = F.map φ (app T₂ x)

/-- Composition of morphisms of presheaves of `O_{X/k}`-modules (diagrammatic order). -/
def CrisPModHom.comp {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {E F G : CrisPMod k X sX} (α : CrisPModHom E F) (β : CrisPModHom F G) :
    CrisPModHom E G where
  app := fun T => (β.app T).comp (α.app T)
  naturality := fun φ x => Eq.trans (congrArg (β.app _) (α.naturality φ x)) (β.naturality φ _)

/-- The canonical base-change map `T₁.A ⊗[T₂.A] E(T₂) →ₗ[T₁.A] E(T₁)` for a morphism
`φ : T₁ → T₂`. -/
def crystalTransition {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (E : CrisPMod k X sX) {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂) :
    let _ : Algebra T₂.A T₁.A := φ.ringHom.toAlgebra
    T₁.A ⊗[T₂.A] E.val T₂ →ₗ[T₁.A] E.val T₁ :=
  let _ : Algebra T₂.A T₁.A := φ.ringHom.toAlgebra
  let _ : Module T₂.A (E.val T₁) := Module.compHom (E.val T₁) φ.ringHom
  let _ : IsScalarTower T₂.A T₁.A (E.val T₁) :=
    ⟨fun r a x => mul_smul (φ.ringHom r) a x⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun x => a • E.map φ x
          map_add' := fun x y =>
            Eq.trans (congrArg (a • ·) (map_add (E.map φ) x y)) (smul_add a _ _)
          map_smul' := fun r x =>
            Eq.trans (congrArg (a • ·) (E.map_smul φ r x))
              (Eq.trans (smul_comm a (φ.ringHom r) (E.map φ x)) rfl) }
      map_add' := fun a b => LinearMap.ext fun x => add_smul a b (E.map φ x)
      map_smul' := fun a b => LinearMap.ext fun x => mul_smul a b (E.map φ x) }

/-- A quasi-coherent crystal on `Cris(X/k)`: every transition map
`T₁.A ⊗[T₂.A] E(T₂) → E(T₁)` is bijective. -/
def IsQuasiCoherentCrystal {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (E : CrisPMod k X sX) : Prop :=
  ∀ {T₁ T₂ : CrisObj k X sX} (φ : CrisHom T₁ T₂), Function.Bijective (crystalTransition E φ)

/-- Monomorphism in `Mod(O_{X/k})`: injective on every affine PD-thickening. -/
def IsMono {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {E₁ E₂ : CrisPMod k X sX} (α : CrisPModHom E₁ E₂) : Prop :=
  ∀ T, Function.Injective (α.app T)

/-- Short exactness of `0 → E₁ → E₂ → E₃ → 0` in the category `Mod(O_{X/k})` of sheaves of
`O_{X/k}`-modules on `Cris(X/k)`. -/
def IsShortExact {k : Type} [CommRing k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {E₁ E₂ E₃ : CrisPMod k X sX} (α : CrisPModHom E₁ E₂) (β : CrisPModHom E₂ E₃) : Prop :=
  IsMono α ∧
  (∀ T (x : E₁.val T), β.app T (α.app T x) = 0) ∧
  (∀ T (y : E₂.val T), β.app T y = 0 →
    ∃ C : BasicCover T, ∀ i, ∃ x : E₁.val (C.obj i), α.app (C.obj i) x = E₂.map (C.mor i) y) ∧
  (∀ T (z : E₃.val T),
    ∃ C : BasicCover T, ∀ i, ∃ y : E₂.val (C.obj i), β.app (C.obj i) y = E₃.map (C.mor i) z)

/-- Ambient `T'.A`-module of raw families of sections over `f : X ⟶ Y` at `T'`. -/
def RawFamily {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (G : CrisPMod k X sX) (T' : CrisObj k Y sY) : Type 1 :=
  ∀ (T : CrisObj k X sX), CrisHomOver f T T' → G.val T

instance rawFamilyAddCommGroup {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (G : CrisPMod k X sX) (T' : CrisObj k Y sY) :
    AddCommGroup (RawFamily f G T') :=
  Pi.addCommGroup

instance rawFamilyModule {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (G : CrisPMod k X sX) (T' : CrisObj k Y sY) :
    Module T'.A (RawFamily f G T') where
  smul b s T φ := φ.ringHom b • s T φ
  one_smul s := funext fun T => funext fun φ =>
    Eq.trans (congrArg (· • s T φ) (map_one φ.ringHom)) (one_smul T.A (s T φ))
  mul_smul a b s := funext fun T => funext fun φ =>
    Eq.trans (congrArg (· • s T φ) (map_mul φ.ringHom a b))
      (mul_smul (φ.ringHom a) (φ.ringHom b) (s T φ))
  smul_zero a := funext fun _ => funext fun φ => smul_zero (φ.ringHom a)
  smul_add a s t := funext fun T => funext fun φ => smul_add (φ.ringHom a) (s T φ) (t T φ)
  add_smul a b s := funext fun T => funext fun φ =>
    Eq.trans (congrArg (· • s T φ) (map_add φ.ringHom a b))
      (add_smul (φ.ringHom a) (φ.ringHom b) (s T φ))
  zero_smul s := funext fun T => funext fun φ =>
    Eq.trans (congrArg (· • s T φ) (map_zero φ.ringHom)) (zero_smul T.A (s T φ))

/-- Submodule of compatible families of sections over `f : X ⟶ Y` at `T'`. -/
def pushforwardSubmodule {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (G : CrisPMod k X sX) (T' : CrisObj k Y sY) :
    Submodule T'.A (RawFamily f G T') where
  carrier := {s | ∀ {T₁ T₂ : CrisObj k X sX} (ψ : CrisHom T₁ T₂) (φ : CrisHomOver f T₂ T'),
    G.map ψ (s T₂ φ) = s T₁ (ψ.compLeft φ)}
  add_mem' := fun {_ _} hs ht {_ _} ψ φ =>
    Eq.trans (map_add (G.map ψ) _ _) (congrArg₂ (· + ·) (hs ψ φ) (ht ψ φ))
  zero_mem' := fun {_ _} ψ _ => map_zero (G.map ψ)
  smul_mem' := fun b _ hs {_ _} ψ φ =>
    Eq.trans (G.map_smul ψ (φ.ringHom b) _)
      (congrArg ((ψ.compLeft φ).ringHom b • ·) (hs ψ φ))

/-- The crystalline pushforward `f_* G` on `CrisAff(Y/k)`. -/
def pushforward {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (sY : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) (G : CrisPMod k X sX) : CrisPMod k Y sY where
  val T' := ↥(pushforwardSubmodule (sY := sY) f G T')
  map := fun θ =>
    { toFun := fun s =>
        ⟨fun T φ => s.1 T (φ.compRight θ),
         fun {_ _} ψ φ => s.2 ψ (φ.compRight θ)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_smul := fun _ _ _ => rfl
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Action of `f_*` on morphisms of presheaves of `O_{X/k}`-modules. -/
def pushforwardMap {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (sY : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) {G₁ G₂ : CrisPMod k X sX} (ψ : CrisPModHom G₁ G₂) :
    CrisPModHom (pushforward sY f G₁) (pushforward sY f G₂) where
  app := fun T' =>
    ({ toFun := fun s =>
        ⟨fun T φ => ψ.app T (s.1 T φ),
         fun {_ _} χ φ =>
          Eq.trans (Eq.symm (ψ.naturality χ (s.1 _ φ))) (congrArg (ψ.app _) (s.2 χ φ))⟩
       map_add' := fun s t =>
        Subtype.ext (funext fun T => funext fun φ => map_add (ψ.app T) (s.1 T φ) (t.1 T φ))
       map_smul' := fun b s =>
        Subtype.ext (funext fun T => funext fun φ =>
          map_smul (ψ.app T) (φ.ringHom b) (s.1 T φ)) } :
      ↥(pushforwardSubmodule (sY := sY) f G₁ T') →ₗ[T'.A]
        ↥(pushforwardSubmodule (sY := sY) f G₂ T'))
  naturality := fun _ _ => rfl

/-- `F` together with the unit `η : E ⟶ f_* F` realizes the crystalline pullback
`f^* E = f⁻¹ E ⊗_{f⁻¹ O_{Y/k}} O_{X/k}` as the left adjoint of `f_*` on sheaves of modules. -/
def IsPullbackWith {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (F : CrisPMod k X sX)
    (η : CrisPModHom E (pushforward sY f F)) : Prop :=
  IsZariskiSheaf F ∧
    ∀ G : CrisPMod k X sX, IsZariskiSheaf G →
      Function.Bijective (fun ψ : CrisPModHom F G => η.comp (pushforwardMap sY f ψ))

/-- `F` is a crystalline pullback `f^* E` of `E` along `f`. -/
def IsPullback {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (E : CrisPMod k Y sY) (F : CrisPMod k X sX) : Prop :=
  ∃ η : CrisPModHom E (pushforward sY f F), IsPullbackWith f E F η

/-- `θ' : F₁ ⟶ F₂` is the unique morphism `f^* θ` induced by `θ : E₁ ⟶ E₂` under the
pullback-pushforward adjunction. -/
def InducedPullback {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) {E₁ E₂ : CrisPMod k Y sY} {F₁ F₂ : CrisPMod k X sX}
    (η₁ : CrisPModHom E₁ (pushforward sY f F₁)) (η₂ : CrisPModHom E₂ (pushforward sY f F₂))
    (θ : CrisPModHom E₁ E₂) (θ' : CrisPModHom F₁ F₂) : Prop :=
  η₁.comp (pushforwardMap sY f θ') = θ.comp η₂

/-- Complete resolution of MO 383738:
(1) Pullback `f^*` is exact on every `Mod(O_{Y/k})`-short exact sequence of quasi-coherent crystals
    (even without assuming `f` is flat).
(2) `f⁻¹ O_{Y/k} → O_{X/k}` is not flat (equivalently, `f^*` is not exact on all sheaves of
    `O_{Y/k}`-modules), even when `f` is smooth (hence flat). -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k]
        (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
        (f : X ⟶ Y), f ≫ sY = sX →
        ∀ (E₁ E₂ E₃ : CrisPMod k Y sY)
          (α : CrisPModHom E₁ E₂) (β : CrisPModHom E₂ E₃),
          IsZariskiSheaf E₁ → IsZariskiSheaf E₂ → IsZariskiSheaf E₃ →
          IsQuasiCoherentCrystal E₁ → IsQuasiCoherentCrystal E₂ → IsQuasiCoherentCrystal E₃ →
          IsShortExact α β →
          (∃ (F₁ F₂ F₃ : CrisPMod k X sX),
            IsPullback f E₁ F₁ ∧ IsPullback f E₂ F₂ ∧ IsPullback f E₃ F₃ ∧
            IsQuasiCoherentCrystal F₁ ∧ IsQuasiCoherentCrystal F₂ ∧ IsQuasiCoherentCrystal F₃) ∧
          (∀ (F₁ F₂ F₃ : CrisPMod k X sX)
            (η₁ : CrisPModHom E₁ (pushforward sY f F₁))
            (η₂ : CrisPModHom E₂ (pushforward sY f F₂))
            (η₃ : CrisPModHom E₃ (pushforward sY f F₃))
            (α' : CrisPModHom F₁ F₂) (β' : CrisPModHom F₂ F₃),
            IsPullbackWith f E₁ F₁ η₁ →
            IsPullbackWith f E₂ F₂ η₂ →
            IsPullbackWith f E₃ F₃ η₃ →
            InducedPullback f η₁ η₂ α α' →
            InducedPullback f η₂ η₃ β β' →
            IsShortExact α' β')) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k],
        ∃ (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
          (f : X ⟶ Y), f ≫ sY = sX ∧ Smooth f ∧ Flat f ∧
          ∃ (E₁ E₂ : CrisPMod k Y sY) (ι : CrisPModHom E₁ E₂),
            IsZariskiSheaf E₁ ∧ IsZariskiSheaf E₂ ∧ IsMono ι ∧
            (∃ (F₁ F₂ : CrisPMod k X sX), IsPullback f E₁ F₁ ∧ IsPullback f E₂ F₂) ∧
            ∀ (F₁ F₂ : CrisPMod k X sX)
              (η₁ : CrisPModHom E₁ (pushforward sY f F₁))
              (η₂ : CrisPModHom E₂ (pushforward sY f F₂))
              (ι' : CrisPModHom F₁ F₂),
              IsPullbackWith f E₁ F₁ η₁ →
              IsPullbackWith f E₂ F₂ η₂ →
              InducedPullback f η₁ η₂ ι ι' →
              ¬ IsMono ι') := by
  sorry

end OMA.S_mo_383738
