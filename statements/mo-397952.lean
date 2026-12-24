import Mathlib

/-!
# MathOverflow 397952: Invariance by deformation of `H¹(dlog)`

Source: https://mathoverflow.net/questions/397952

Formalizes `Pic(X) = H¹(X, 𝒪_X*)`, `H¹(X, Ω¹_{X/k})` via Čech cohomology over affine open covers
(which canonically agrees with sheaf cohomology on any separated `k`-scheme), the canonical map
`c = H¹(dlog) : Pic(X) → H¹(X, Ω¹_{X/k})`, and deformation invariance of `c(ℒ_s)` across `k`-points
`s` of a smooth curve `S` parametrizing a family `ℒ` on `X ×_k S`.
-/

namespace OMA.S_mo_397952

open AlgebraicGeometry CategoryTheory Limits

/-- Restriction ring homomorphism `Γ(X, U) →+* Γ(X, V)` for opens `V ≤ U`. -/
noncomputable def resHom (X : Scheme.{0}) {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Structure map `k →+* Γ(X, U)` on sections over `U` of a `k`-scheme `(X, fX)`. -/
noncomputable def kAlgMap {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop ≫
    X.presheaf.map (homOfLE le_top).op).hom

/-- The `k`-algebra structure on `Γ(X, U)` induced by `fX : X ⟶ Spec k`. -/
noncomputable abbrev kAlgebra {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    Algebra k Γ(X, U) :=
  RingHom.toAlgebra (kAlgMap fX U)

/-- Sections of the sheaf of Kähler differentials `Ω¹_{X/k}` over an affine open `U`. -/
abbrev OmegaSec {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Type :=
  @KaehlerDifferential k Γ(X, U) _ _ (kAlgebra fX U)

/-- Restriction map `Ω¹_{X/k}(U) →+ Ω¹_{X/k}(V)` for `V ≤ U`. -/
noncomputable def resOmega {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    OmegaSec fX U →+ OmegaSec fX V :=
  letI : Algebra k Γ(X, U) := kAlgebra fX U
  letI : Algebra k Γ(X, V) := kAlgebra fX V
  letI : Algebra Γ(X, U) Γ(X, V) := RingHom.toAlgebra (resHom X h)
  let hcomp :
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.presheaf.map (homOfLE h).op =
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
    Eq.trans (X.presheaf.map_comp (homOfLE (le_top : U ≤ ⊤)).op (homOfLE h).op).symm
      (congrArg X.presheaf.map (Subsingleton.elim _ _))
  letI : IsScalarTower k Γ(X, U) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq (fun c =>
      congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hcomp.symm))
        ((fX.appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom c)))
  letI : SMulCommClass k Γ(X, U) Γ(X, V) :=
    ⟨fun c a b =>
      Eq.trans (Algebra.smul_def c (a • b))
        (Eq.trans (congrArg (fun z => kAlgMap fX V c * z) (Algebra.smul_def a b))
          (Eq.trans (mul_left_comm _ _ _)
            (Eq.trans (congrArg (fun z => resHom X h a * z) (Algebra.smul_def c b).symm)
              (Algebra.smul_def a (c • b)).symm)))⟩
  (KaehlerDifferential.map k k Γ(X, U) Γ(X, V)).toAddMonoidHom

/-- The logarithmic derivative `dlog(u) = u⁻¹ • du ∈ Ω¹_{X/k}(U)` for `u ∈ Γ(X, U)ˣ`. -/
noncomputable def dlogSec {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (u : (Γ(X, U))ˣ) :
    OmegaSec fX U :=
  letI : Algebra k Γ(X, U) := kAlgebra fX U
  ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) • KaehlerDifferential.D k Γ(X, U) (u : Γ(X, U))

/-- An affine open cover of a scheme `X`. -/
structure AffineCover (X : Scheme.{0}) where
  I : Type
  U : I → X.Opens
  isAffine : ∀ i, IsAffineOpen (U i)
  covers : ∀ x : X, ∃ i, x ∈ U i

/-- A Čech 1-cocycle of `𝒪_X*` on an affine open cover of `X`. -/
structure CechCocycleOStar (X : Scheme.{0}) where
  cov : AffineCover X
  g : ∀ i j : cov.I, (Γ(X, cov.U i ⊓ cov.U j))ˣ
  cocycle : ∀ i j l : cov.I,
    Units.map (resHom X
      (inf_le_left : (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U i ⊓ cov.U j)).toMonoidHom
      (g i j) *
    Units.map (resHom X (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U j ⊓ cov.U l)).toMonoidHom (g j l) =
    Units.map (resHom X (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U i ⊓ cov.U l)).toMonoidHom (g i l)

/-- Equivalence of Čech 1-cocycles of `𝒪_X*` modulo common affine refinement and coboundaries. -/
def EquivOStar (X : Scheme.{0}) (c₁ c₂ : CechCocycleOStar X) : Prop :=
  ∃ (W : AffineCover X)
    (τ₁ : W.I → c₁.cov.I) (hτ₁ : ∀ a, W.U a ≤ c₁.cov.U (τ₁ a))
    (τ₂ : W.I → c₂.cov.I) (hτ₂ : ∀ a, W.U a ≤ c₂.cov.U (τ₂ a))
    (h : ∀ a : W.I, (Γ(X, W.U a))ˣ),
    ∀ a b : W.I,
      Units.map (resHom X (inf_le_inf (hτ₁ a) (hτ₁ b))).toMonoidHom (c₁.g (τ₁ a) (τ₁ b)) *
        Units.map (resHom X inf_le_right).toMonoidHom (h b) =
      Units.map (resHom X inf_le_left).toMonoidHom (h a) *
        Units.map (resHom X (inf_le_inf (hτ₂ a) (hτ₂ b))).toMonoidHom (c₂.g (τ₂ a) (τ₂ b))

/-- The Picard set `Pic(X) = Ȟ¹(X, 𝒪_X*)` of isomorphism classes of line bundles on `X`. -/
def Pic (X : Scheme.{0}) : Type 1 :=
  Quot (EquivOStar X)

/-- A Čech 1-cocycle of `Ω¹_{X/k}` on an affine open cover of `X`. -/
structure CechCocycleOmega {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) where
  cov : AffineCover X
  ω : ∀ i j : cov.I, OmegaSec fX (cov.U i ⊓ cov.U j)
  cocycle : ∀ i j l : cov.I,
    resOmega fX (inf_le_left : (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U i ⊓ cov.U j) (ω i j) +
    resOmega fX (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U j ⊓ cov.U l) (ω j l) =
    resOmega fX (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      (cov.U i ⊓ cov.U j) ⊓ cov.U l ≤ cov.U i ⊓ cov.U l) (ω i l)

/-- Equivalence of Čech 1-cocycles of `Ω¹_{X/k}` modulo affine refinement and coboundaries. -/
def EquivOmega {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (c₁ c₂ : CechCocycleOmega fX) : Prop :=
  ∃ (W : AffineCover X)
    (τ₁ : W.I → c₁.cov.I) (hτ₁ : ∀ a, W.U a ≤ c₁.cov.U (τ₁ a))
    (τ₂ : W.I → c₂.cov.I) (hτ₂ : ∀ a, W.U a ≤ c₂.cov.U (τ₂ a))
    (η : ∀ a : W.I, OmegaSec fX (W.U a)),
    ∀ a b : W.I,
      resOmega fX (inf_le_inf (hτ₁ a) (hτ₁ b)) (c₁.ω (τ₁ a) (τ₁ b)) +
        resOmega fX inf_le_right (η b) =
      resOmega fX inf_le_left (η a) +
        resOmega fX (inf_le_inf (hτ₂ a) (hτ₂ b)) (c₂.ω (τ₂ a) (τ₂ b))

/-- The first cohomology `H¹(X, Ω¹_{X/k}) = Ȟ¹(X, Ω¹_{X/k})`. -/
def H1Omega {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) : Type 1 :=
  Quot (EquivOmega fX)

/-- Applying `dlog` coordinatewise to a Čech 1-cocycle of `𝒪_X*`. -/
noncomputable def dlogCocycle {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (c : CechCocycleOStar X) :
    CechCocycleOmega fX :=
  let dlogMul (U : X.Opens) (u v : (Γ(X, U))ˣ) :
      dlogSec fX U (u * v) = dlogSec fX U u + dlogSec fX U v :=
    letI : Algebra k Γ(X, U) := kAlgebra fX U
    let D := KaehlerDifferential.D k Γ(X, U)
    Eq.trans
      (congrArg (fun z => (((u * v)⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) • z)
        (D.leibniz (u : Γ(X, U)) (v : Γ(X, U))))
      (Eq.trans (smul_add _ _ _)
        (Eq.trans
          (congrArg₂ (· + ·)
            (Eq.trans (smul_smul _ _ _)
              (congrArg (fun r => r • D (v : Γ(X, U)))
                (Eq.trans (congrArg (fun r => r * (u : Γ(X, U)))
                    (Eq.trans (congrArg Units.val (mul_inv_rev u v)) (Units.val_mul v⁻¹ u⁻¹)))
                  (Eq.trans (mul_assoc _ _ _)
                    (Eq.trans (congrArg (fun r => ((v⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) * r) u.inv_mul)
                      (mul_one _))))))
            (Eq.trans (smul_smul _ _ _)
              (congrArg (fun r => r • D (u : Γ(X, U)))
                (Eq.trans (congrArg (fun r => r * (v : Γ(X, U)))
                    (Eq.trans (congrArg Units.val (mul_inv_rev u v)) (Units.val_mul v⁻¹ u⁻¹)))
                  (Eq.trans (mul_comm _ _)
                    (Eq.trans (mul_assoc _ _ _).symm
                      (Eq.trans
                        (congrArg (fun r => r * ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U))) v.mul_inv)
                        (one_mul _))))))))
          (add_comm _ _)))
  let resDlog {U V : X.Opens} (h : V ≤ U) (u : (Γ(X, U))ˣ) :
      resOmega fX h (dlogSec fX U u) =
        dlogSec fX V (Units.map (resHom X h).toMonoidHom u) :=
    letI : Algebra k Γ(X, U) := kAlgebra fX U
    letI : Algebra k Γ(X, V) := kAlgebra fX V
    letI : Algebra Γ(X, U) Γ(X, V) := RingHom.toAlgebra (resHom X h)
    let hcomp :
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.presheaf.map (homOfLE h).op =
          X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
      Eq.trans (X.presheaf.map_comp (homOfLE (le_top : U ≤ ⊤)).op (homOfLE h).op).symm
        (congrArg X.presheaf.map (Subsingleton.elim _ _))
    letI : IsScalarTower k Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq (fun c =>
        congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hcomp.symm))
          ((fX.appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom c)))
    letI : SMulCommClass k Γ(X, U) Γ(X, V) :=
      ⟨fun c a b =>
        Eq.trans (Algebra.smul_def c (a • b))
          (Eq.trans (congrArg (fun z => kAlgMap fX V c * z) (Algebra.smul_def a b))
            (Eq.trans (mul_left_comm _ _ _)
              (Eq.trans (congrArg (fun z => resHom X h a * z) (Algebra.smul_def c b).symm)
                (Algebra.smul_def a (c • b)).symm)))⟩
    Eq.trans
      (LinearMap.map_smul (KaehlerDifferential.map k k Γ(X, U) Γ(X, V))
        ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) (KaehlerDifferential.D k Γ(X, U) (u : Γ(X, U))))
      (Eq.trans
        (algebraMap_smul Γ(X, V) ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U))
          (KaehlerDifferential.map k k Γ(X, U) Γ(X, V)
            (KaehlerDifferential.D k Γ(X, U) (u : Γ(X, U))))).symm
        (congrArg₂ (· • ·)
          (congrArg Units.val (map_inv (Units.map (resHom X h).toMonoidHom) u)).symm
          (KaehlerDifferential.map_D k k Γ(X, U) Γ(X, V) (u : Γ(X, U)))))
  { cov := c.cov
    ω := fun i j => dlogSec fX (c.cov.U i ⊓ c.cov.U j) (c.g i j)
    cocycle := fun i j l =>
      Eq.trans
        (congrArg₂ (· + ·) (resDlog _ (c.g i j)) (resDlog _ (c.g j l)))
        (Eq.trans (dlogMul _ _ _).symm
          (Eq.trans (congrArg (dlogSec fX _) (c.cocycle i j l))
            (resDlog _ (c.g i l)).symm)) }

/-- The canonical map `c = H¹(dlog) : Pic(X) → H¹(X, Ω¹_{X/k})`. -/
noncomputable def dlogH1 {k : Type} [Field k] {X : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) :
    Pic X → H1Omega fX :=
  let dlogMul (U : X.Opens) (u v : (Γ(X, U))ˣ) :
      dlogSec fX U (u * v) = dlogSec fX U u + dlogSec fX U v :=
    letI : Algebra k Γ(X, U) := kAlgebra fX U
    let D := KaehlerDifferential.D k Γ(X, U)
    Eq.trans
      (congrArg (fun z => (((u * v)⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) • z)
        (D.leibniz (u : Γ(X, U)) (v : Γ(X, U))))
      (Eq.trans (smul_add _ _ _)
        (Eq.trans
          (congrArg₂ (· + ·)
            (Eq.trans (smul_smul _ _ _)
              (congrArg (fun r => r • D (v : Γ(X, U)))
                (Eq.trans (congrArg (fun r => r * (u : Γ(X, U)))
                    (Eq.trans (congrArg Units.val (mul_inv_rev u v)) (Units.val_mul v⁻¹ u⁻¹)))
                  (Eq.trans (mul_assoc _ _ _)
                    (Eq.trans (congrArg (fun r => ((v⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) * r) u.inv_mul)
                      (mul_one _))))))
            (Eq.trans (smul_smul _ _ _)
              (congrArg (fun r => r • D (u : Γ(X, U)))
                (Eq.trans (congrArg (fun r => r * (v : Γ(X, U)))
                    (Eq.trans (congrArg Units.val (mul_inv_rev u v)) (Units.val_mul v⁻¹ u⁻¹)))
                  (Eq.trans (mul_comm _ _)
                    (Eq.trans (mul_assoc _ _ _).symm
                      (Eq.trans
                        (congrArg (fun r => r * ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U))) v.mul_inv)
                        (one_mul _))))))))
          (add_comm _ _)))
  let resDlog {U V : X.Opens} (h : V ≤ U) (u : (Γ(X, U))ˣ) :
      resOmega fX h (dlogSec fX U u) =
        dlogSec fX V (Units.map (resHom X h).toMonoidHom u) :=
    letI : Algebra k Γ(X, U) := kAlgebra fX U
    letI : Algebra k Γ(X, V) := kAlgebra fX V
    letI : Algebra Γ(X, U) Γ(X, V) := RingHom.toAlgebra (resHom X h)
    let hcomp :
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.presheaf.map (homOfLE h).op =
          X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
      Eq.trans (X.presheaf.map_comp (homOfLE (le_top : U ≤ ⊤)).op (homOfLE h).op).symm
        (congrArg X.presheaf.map (Subsingleton.elim _ _))
    letI : IsScalarTower k Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq (fun c =>
        congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hcomp.symm))
          ((fX.appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom c)))
    letI : SMulCommClass k Γ(X, U) Γ(X, V) :=
      ⟨fun c a b =>
        Eq.trans (Algebra.smul_def c (a • b))
          (Eq.trans (congrArg (fun z => kAlgMap fX V c * z) (Algebra.smul_def a b))
            (Eq.trans (mul_left_comm _ _ _)
              (Eq.trans (congrArg (fun z => resHom X h a * z) (Algebra.smul_def c b).symm)
                (Algebra.smul_def a (c • b)).symm)))⟩
    Eq.trans
      (LinearMap.map_smul (KaehlerDifferential.map k k Γ(X, U) Γ(X, V))
        ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U)) (KaehlerDifferential.D k Γ(X, U) (u : Γ(X, U))))
      (Eq.trans
        (algebraMap_smul Γ(X, V) ((u⁻¹ : (Γ(X, U))ˣ) : Γ(X, U))
          (KaehlerDifferential.map k k Γ(X, U) Γ(X, V)
            (KaehlerDifferential.D k Γ(X, U) (u : Γ(X, U))))).symm
        (congrArg₂ (· • ·)
          (congrArg Units.val (map_inv (Units.map (resHom X h).toMonoidHom) u)).symm
          (KaehlerDifferential.map_D k k Γ(X, U) Γ(X, V) (u : Γ(X, U)))))
  Quot.lift (fun c => Quot.mk _ (dlogCocycle fX c))
    (fun c₁ c₂ ⟨W, τ₁, hτ₁, τ₂, hτ₂, h, hEq⟩ =>
      Quot.sound ⟨W, τ₁, hτ₁, τ₂, hτ₂, fun a => dlogSec fX (W.U a) (h a),
        fun a b =>
          Eq.trans
            (congrArg₂ (· + ·) (resDlog _ (c₁.g (τ₁ a) (τ₁ b))) (resDlog _ (h b)))
            (Eq.trans (dlogMul _ _ _).symm
              (Eq.trans (congrArg (dlogSec fX _) (hEq a b))
                (Eq.trans (dlogMul _ _ _)
                  (congrArg₂ (· + ·) (resDlog _ (h a)).symm
                    (resDlog _ (c₂.g (τ₂ a) (τ₂ b))).symm))))⟩)

/-- The fiber inclusion `X ⟶ X ×_k S` at a `k`-point `s : Spec k ⟶ S`. -/
noncomputable def fiberIncl {k : Type} [Field k] {X S : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fS : S ⟶ Spec (CommRingCat.of k))
    (s : Spec (CommRingCat.of k) ⟶ S) (hs : s ≫ fS = 𝟙 _) :
    X ⟶ pullback fX fS :=
  pullback.lift (𝟙 X) (fX ≫ s)
    (Eq.trans (Category.id_comp fX)
      (Eq.trans (Category.comp_id fX).symm
        (Eq.trans (congrArg (fun g => fX ≫ g) hs.symm) (Category.assoc fX s fS).symm)))

/-- `fiberIncl` is an affine morphism whenever `S` is separated over `Spec k`. -/
instance isAffineHomFiberIncl {k : Type} [Field k] {X S : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fS : S ⟶ Spec (CommRingCat.of k)) [IsSeparated fS]
    (s : Spec (CommRingCat.of k) ⟶ S) (hs : s ≫ fS = 𝟙 _) :
    IsAffineHom (fiberIncl fX fS s hs) :=
  let hfst : fiberIncl fX fS s hs ≫ pullback.fst fX fS = 𝟙 X := pullback.lift_fst _ _ _
  @IsAffineHom.of_comp _ _ _ (fiberIncl fX fS s hs) (pullback.fst fX fS)
    (hfst.symm ▸ (inferInstance : IsAffineHom (𝟙 X)))
    inferInstance

/-- Pullback of an affine open cover along an affine morphism `φ : X ⟶ Y`. -/
def pullbackCover {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsAffineHom φ]
    (cov : AffineCover Y) : AffineCover X where
  I := cov.I
  U i := φ ⁻¹ᵁ cov.U i
  isAffine i := (cov.isAffine i).preimage φ
  covers x := cov.covers (φ.base x)

/-- Ring map `Γ(Y, U) →+* Γ(X, V)` induced by `φ : X ⟶ Y` and `V ≤ φ ⁻¹ᵁ U`. -/
noncomputable def appHom {X Y : Scheme.{0}} (φ : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ φ ⁻¹ᵁ U) : Γ(Y, U) →+* Γ(X, V) :=
  (φ.appLE U V h).hom

/-- Pullback of a Čech 1-cocycle of `𝒪*` along an affine morphism `φ : X ⟶ Y`. -/
noncomputable def pullbackCocycleOStar {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsAffineHom φ]
    (c : CechCocycleOStar Y) : CechCocycleOStar X where
  cov := pullbackCover φ c.cov
  g i j :=
    Units.map (appHom φ (le_of_eq φ.preimage_inf.symm)).toMonoidHom (c.g i j)
  cocycle i j l :=
    let h3 : (φ ⁻¹ᵁ c.cov.U i ⊓ φ ⁻¹ᵁ c.cov.U j) ⊓ φ ⁻¹ᵁ c.cov.U l ≤
        φ ⁻¹ᵁ ((c.cov.U i ⊓ c.cov.U j) ⊓ c.cov.U l) :=
      (inf_le_inf (le_of_eq φ.preimage_inf.symm) le_rfl).trans (le_of_eq φ.preimage_inf.symm)
    let nat {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁)
        (e₁ : V₁ ≤ φ ⁻¹ᵁ U₁) (e₂ : V₂ ≤ φ ⁻¹ᵁ U₂) (u : (Γ(Y, U₁))ˣ) :
        Units.map (resHom X hV).toMonoidHom (Units.map (appHom φ e₁).toMonoidHom u) =
          Units.map (appHom φ e₂).toMonoidHom (Units.map (resHom Y hU).toMonoidHom u) :=
      Units.ext (congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
        (Eq.trans (φ.appLE_map e₁ (homOfLE hV).op)
          (φ.map_appLE e₂ (homOfLE hU).op).symm))) u.val)
    Eq.trans
      (congrArg₂ (· * ·) (nat _ _ _ h3 (c.g i j)) (nat _ _ _ h3 (c.g j l)))
      (Eq.trans (map_mul (Units.map (appHom φ h3).toMonoidHom) _ _).symm
        (Eq.trans (congrArg (Units.map (appHom φ h3).toMonoidHom) (c.cocycle i j l))
          (nat _ _ _ h3 (c.g i l)).symm))

/-- Pullback of a line bundle class along an affine morphism `φ : X ⟶ Y`. -/
noncomputable def pullbackPic {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsAffineHom φ] :
    Pic Y → Pic X :=
  Quot.lift (fun c => Quot.mk _ (pullbackCocycleOStar φ c))
    (fun _ _ ⟨W, τ₁, hτ₁, τ₂, hτ₂, h, hEq⟩ =>
      Quot.sound ⟨pullbackCover φ W,
        τ₁, fun a _ hx => hτ₁ a hx,
        τ₂, fun a _ hx => hτ₂ a hx,
        fun a => Units.map (appHom φ le_rfl).toMonoidHom (h a),
        fun a b =>
          let hab : φ ⁻¹ᵁ W.U a ⊓ φ ⁻¹ᵁ W.U b ≤ φ ⁻¹ᵁ (W.U a ⊓ W.U b) :=
            le_of_eq φ.preimage_inf.symm
          let nat {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁)
              (e₁ : V₁ ≤ φ ⁻¹ᵁ U₁) (e₂ : V₂ ≤ φ ⁻¹ᵁ U₂) (u : (Γ(Y, U₁))ˣ) :
              Units.map (resHom X hV).toMonoidHom (Units.map (appHom φ e₁).toMonoidHom u) =
                Units.map (appHom φ e₂).toMonoidHom (Units.map (resHom Y hU).toMonoidHom u) :=
            Units.ext (congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
              (Eq.trans (φ.appLE_map e₁ (homOfLE hV).op)
                (φ.map_appLE e₂ (homOfLE hU).op).symm))) u.val)
          Eq.trans
            (congrArg₂ (· * ·) (nat _ _ _ hab _) (nat _ _ _ hab _))
            (Eq.trans (map_mul (Units.map (appHom φ hab).toMonoidHom) _ _).symm
              (Eq.trans (congrArg (Units.map (appHom φ hab).toMonoidHom) (hEq a b))
                (Eq.trans (map_mul (Units.map (appHom φ hab).toMonoidHom) _ _)
                  (congrArg₂ (· * ·) (nat _ _ _ hab _).symm (nat _ _ _ hab _).symm))))⟩)

/-- Restriction of a family `ℒ ∈ Pic(X ×_k S)` to the fiber over `s : Spec k ⟶ S`. -/
noncomputable def pullbackFiber {k : Type} [Field k] {X S : Scheme.{0}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fS : S ⟶ Spec (CommRingCat.of k)) [IsSeparated fS]
    (s : Spec (CommRingCat.of k) ⟶ S) (hs : s ≫ fS = 𝟙 _) :
    Pic (pullback fX fS) → Pic X :=
  pullbackPic (fiberIncl fX fS s hs)

/-- Deformation invariance of `c = H¹(dlog) : Pic(X) → H¹(X, Ω¹_{X/k})` for every family of line
bundles on an algebraic variety `X` parametrized by a smooth curve `S`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (X S : Scheme.{0})
      (fX : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsProper fX]
      (fS : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [IsSeparated fS]
      [SmoothOfRelativeDimension 1 fS]
      (L : Pic (pullback fX fS))
      (s₁ s₂ : Spec (CommRingCat.of k) ⟶ S)
      (hs₁ : s₁ ≫ fS = 𝟙 _) (hs₂ : s₂ ≫ fS = 𝟙 _),
      dlogH1 fX (pullbackFiber fX fS s₁ hs₁ L) =
        dlogH1 fX (pullbackFiber fX fS s₂ hs₂ L) := by
  sorry

end OMA.S_mo_397952
