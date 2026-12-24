import Mathlib

/-!
# Detecting skew-primitives in representation categories

Source: https://mathoverflow.net/questions/286695

Let `H` and `H'` be two (possibly infinite-dimensional) Hopf algebras over an algebraically closed
field `k` that are isomorphic as `k`-algebras. The question asks whether one can detect
skew-primitive elements of `H` from the monoidal structure of its representation category, or
whether two such Hopf algebras can have monoidally equivalent representation categories while their
skew-primitive elements differ.

For a `k`-bialgebra `H`, the category `BialgRep k H` of left representations of `H` over `k`
(equivalently, left `H`-modules) carries the canonical `k`-linear monoidal structure with tensor
product `M.V ⊗[k] N.V` acted on diagonally via `Coalgebra.comul`, monoidal unit `k` acted on via
`Coalgebra.counit`, and associator and unitors given by `TensorProduct.assoc`, `TensorProduct.lid`,
and `TensorProduct.rid`. An element `x ∈ H` is `(g, h)`-skew-primitive (for grouplike `g, h ∈ H`,
`IsGroupLikeElem k g` and `IsGroupLikeElem k h`) if `Δ(x) = g ⊗ x + x ⊗ h`, and is nontrivial if it
is not of the trivial form `c • (g - h)` (`c ∈ k`) present for every pair of grouplike elements.

We formalize the affirmative claim that for any two Hopf algebras `H` and `H'` over an
algebraically closed field `k` that are isomorphic as `k`-algebras and whose representation
categories are equivalent as `k`-linear monoidal categories, `H` admits a nontrivial skew-primitive
element if and only if `H'` does.
-/

namespace OMA.S_mo_286695

open CategoryTheory
open scoped TensorProduct

universe u

/-- A left representation of a `k`-bialgebra `H` on a `k`-vector space `V` (equivalently, a left
`H`-module). -/
structure BialgRep (k H : Type u) [Field k] [Ring H] [Bialgebra k H] where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  ρ : H →ₐ[k] Module.End k V

instance bialgRepAddCommGroup {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M : BialgRep k H) : AddCommGroup M.V := M.addCommGroup

instance bialgRepModule {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M : BialgRep k H) : Module k M.V := M.module

/-- An `H`-equivariant `k`-linear map between two left representations of `H`. -/
structure BialgRepHom {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M N : BialgRep k H) where
  hom : M.V →ₗ[k] N.V
  comm : ∀ h : H, hom.comp (M.ρ h) = (N.ρ h).comp hom

instance bialgRepHomAddCommGroup {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M N : BialgRep k H) : AddCommGroup (BialgRepHom M N) :=
  let inj : Function.Injective (BialgRepHom.hom : BialgRepHom M N → M.V →ₗ[k] N.V) :=
    fun a b h => match a, b, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let zeroH : BialgRepHom M N := ⟨0, fun h => LinearMap.ext fun _ => (map_zero (N.ρ h)).symm⟩
  let addH (f g : BialgRepHom M N) : BialgRepHom M N :=
    ⟨f.hom + g.hom, fun h => LinearMap.ext fun v =>
      (congrArg₂ (· + ·) (LinearMap.congr_fun (f.comm h) v)
        (LinearMap.congr_fun (g.comm h) v)).trans (map_add (N.ρ h) (f.hom v) (g.hom v)).symm⟩
  let negH (f : BialgRepHom M N) : BialgRepHom M N :=
    ⟨-f.hom, fun h => LinearMap.ext fun v =>
      (congrArg Neg.neg (LinearMap.congr_fun (f.comm h) v)).trans
        (map_neg (N.ρ h) (f.hom v)).symm⟩
  let subH (f g : BialgRepHom M N) : BialgRepHom M N :=
    ⟨f.hom - g.hom, fun h => LinearMap.ext fun v =>
      (congrArg₂ (· - ·) (LinearMap.congr_fun (f.comm h) v)
        (LinearMap.congr_fun (g.comm h) v)).trans (map_sub (N.ρ h) (f.hom v) (g.hom v)).symm⟩
  let nsmulH (n : ℕ) (f : BialgRepHom M N) : BialgRepHom M N :=
    ⟨n • f.hom, fun h => LinearMap.ext fun v =>
      (congrArg (n • ·) (LinearMap.congr_fun (f.comm h) v)).trans
        (map_nsmul (N.ρ h) n (f.hom v)).symm⟩
  let zsmulH (n : ℤ) (f : BialgRepHom M N) : BialgRepHom M N :=
    ⟨n • f.hom, fun h => LinearMap.ext fun v =>
      (congrArg (n • ·) (LinearMap.congr_fun (f.comm h) v)).trans
        (map_zsmul (N.ρ h) n (f.hom v)).symm⟩
  letI : Zero (BialgRepHom M N) := ⟨zeroH⟩
  letI : Add (BialgRepHom M N) := ⟨addH⟩
  letI : Neg (BialgRepHom M N) := ⟨negH⟩
  letI : Sub (BialgRepHom M N) := ⟨subH⟩
  letI : SMul ℕ (BialgRepHom M N) := ⟨nsmulH⟩
  letI : SMul ℤ (BialgRepHom M N) := ⟨zsmulH⟩
  inj.addCommGroup BialgRepHom.hom rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance bialgRepHomModule {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M N : BialgRep k H) : Module k (BialgRepHom M N) :=
  let inj : Function.Injective (BialgRepHom.hom : BialgRepHom M N → M.V →ₗ[k] N.V) :=
    fun a b h => match a, b, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let smulH (c : k) (f : BialgRepHom M N) : BialgRepHom M N :=
    ⟨c • f.hom, fun h => LinearMap.ext fun v =>
      (congrArg (c • ·) (LinearMap.congr_fun (f.comm h) v)).trans
        (map_smul (N.ρ h) c (f.hom v)).symm⟩
  letI : SMul k (BialgRepHom M N) := ⟨smulH⟩
  let homAdd : BialgRepHom M N →+ (M.V →ₗ[k] N.V) :=
    { toFun := BialgRepHom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl }
  inj.module k homAdd fun _ _ => rfl

instance bialgRepCategory (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    Category (BialgRep k H) where
  Hom := BialgRepHom
  id _ := { hom := LinearMap.id, comm := fun _ => rfl }
  comp f g :=
    { hom := g.hom.comp f.hom
      comm := fun h => LinearMap.ext fun v =>
        (congrArg g.hom (LinearMap.congr_fun (f.comm h) v)).trans
          (LinearMap.congr_fun (g.comm h) (f.hom v)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance bialgRepPreadditive (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    Preadditive (BialgRep k H) where
  homGroup M N := bialgRepHomAddCommGroup M N
  add_comp L M N (f f' : BialgRepHom L M) (g : BialgRepHom M N) :=
    have eqH : ∀ (a b : BialgRepHom L N), a.hom = b.hom → a = b
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    eqH _ _ (LinearMap.ext fun v => map_add g.hom (f.hom v) (f'.hom v))
  comp_add _ _ _ _ _ _ := rfl

instance bialgRepLinear (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    Linear k (BialgRep k H) where
  homModule M N :=
    let inj : Function.Injective (BialgRepHom.hom : (M ⟶ N) → M.V →ₗ[k] N.V) :=
      fun a b h => match a, b, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    let smulH (c : k) (f : M ⟶ N) : M ⟶ N := ⟨c • f.hom, fun h => LinearMap.ext fun v =>
      (congrArg (c • ·) (LinearMap.congr_fun (f.comm h) v)).trans
        (map_smul (N.ρ h) c (f.hom v)).symm⟩
    letI : SMul k (M ⟶ N) := ⟨smulH⟩
    let homAdd : (M ⟶ N) →+ (M.V →ₗ[k] N.V) :=
      { toFun := BialgRepHom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl }
    inj.module k homAdd fun _ _ => rfl
  smul_comp L M N c (f : BialgRepHom L M) (g : BialgRepHom M N) :=
    have eqH : ∀ (a b : BialgRepHom L N), a.hom = b.hom → a = b
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    eqH _ _ (LinearMap.ext fun v => map_smul g.hom c (f.hom v))
  comp_smul _ _ _ _ _ _ := rfl

/-- Construct an isomorphism in `BialgRep k H` from an `H`-equivariant `k`-linear equivalence. -/
def bialgIsoOfLinearEquiv {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    {M N : BialgRep k H} (e : M.V ≃ₗ[k] N.V)
    (hcomm : ∀ h : H, e.toLinearMap.comp (M.ρ h) = (N.ρ h).comp e.toLinearMap) : M ≅ N :=
  have eqM : ∀ (a b : BialgRepHom M M), a.hom = b.hom → a = b
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have eqN : ∀ (a b : BialgRepHom N N), a.hom = b.hom → a = b
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { hom := { hom := e.toLinearMap, comm := hcomm }
    inv :=
      { hom := e.symm.toLinearMap
        comm := fun x => LinearMap.ext fun v =>
          ((e.symm_apply_apply (M.ρ x (e.symm v))).symm.trans
            ((congrArg e.symm (LinearMap.congr_fun (hcomm x) (e.symm v))).trans
              (congrArg (fun w => e.symm (N.ρ x w)) (e.apply_symm_apply v)))).symm }
    hom_inv_id := eqM _ _ (LinearMap.ext e.symm_apply_apply)
    inv_hom_id := eqN _ _ (LinearMap.ext e.apply_symm_apply) }

/-- The diagonal `k`-algebra action of `H ⊗[k] H` on `M.V ⊗[k] N.V`. -/
noncomputable def pairAction {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M N : BialgRep k H) : (H ⊗[k] H) →ₐ[k] Module.End k (M.V ⊗[k] N.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M.V) (N := N.V)).comp
    (Algebra.TensorProduct.map M.ρ N.ρ)

/-- Tensor product of two left `H`-representations via `Coalgebra.comul`. -/
noncomputable def bialgTensorObj {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M N : BialgRep k H) : BialgRep k H where
  V := M.V ⊗[k] N.V
  ρ := (pairAction M N).comp (Bialgebra.comulAlgHom k H)

/-- Monoidal unit representation `k` of `H` via `Coalgebra.counit`. -/
noncomputable def bialgTensorUnit (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    BialgRep k H where
  V := k
  ρ := (Algebra.lmul k k).comp (Bialgebra.counitAlgHom k H)

/-- Tensor product of two morphisms of left `H`-representations. -/
noncomputable def bialgTensorHom {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    {M₁ N₁ M₂ N₂ : BialgRep k H} (f : BialgRepHom M₁ M₂) (g : BialgRepHom N₁ N₂) :
    BialgRepHom (bialgTensorObj M₁ N₁) (bialgTensorObj M₂ N₂) where
  hom := TensorProduct.map f.hom g.hom
  comm h :=
    have hlin : (LinearMap.llcomp k _ _ _ (TensorProduct.map f.hom g.hom)).comp
          (pairAction M₁ N₁).toLinearMap =
        ((LinearMap.llcomp k _ _ _).flip (TensorProduct.map f.hom g.hom)).comp
          (pairAction M₂ N₂).toLinearMap :=
      TensorProduct.ext' fun a b => TensorProduct.ext' fun m n =>
        congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (f.comm a) m) (LinearMap.congr_fun (g.comm b) n)
    LinearMap.congr_fun hlin (Coalgebra.comul h)

/-- Associator isomorphism `(L ⊗ M) ⊗ N ≅ L ⊗ (M ⊗ N)` in `BialgRep k H`. -/
noncomputable def bialgAssociator {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (L M N : BialgRep k H) :
    bialgTensorObj (bialgTensorObj L M) N ≅ bialgTensorObj L (bialgTensorObj M N) :=
  let e : (L.V ⊗[k] M.V) ⊗[k] N.V ≃ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
    TensorProduct.assoc k L.V M.V N.V
  let aH : (H ⊗[k] H) ⊗[k] H ≃ₗ[k] H ⊗[k] (H ⊗[k] H) := TensorProduct.assoc k H H H
  let mapL := TensorProduct.AlgebraTensorModule.homTensorHomMap k k k
    (L.V ⊗[k] M.V) N.V (L.V ⊗[k] M.V) N.V
  let mapR := TensorProduct.AlgebraTensorModule.homTensorHomMap k k k
    L.V (M.V ⊗[k] N.V) L.V (M.V ⊗[k] N.V)
  let actL : ((H ⊗[k] H) ⊗[k] H) →ₗ[k] Module.End k ((L.V ⊗[k] M.V) ⊗[k] N.V) :=
    mapL.comp (TensorProduct.map (pairAction L M).toLinearMap N.ρ.toLinearMap)
  let actR : (H ⊗[k] (H ⊗[k] H)) →ₗ[k] Module.End k (L.V ⊗[k] (M.V ⊗[k] N.V)) :=
    mapR.comp (TensorProduct.map L.ρ.toLinearMap (pairAction M N).toLinearMap)
  have hactL : (pairAction (bialgTensorObj L M) N).toLinearMap =
      actL.comp ((Coalgebra.comul (R := k)).rTensor H) :=
    TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl
  have hactR : (pairAction L (bialgTensorObj M N)).toLinearMap =
      actR.comp ((Coalgebra.comul (R := k)).lTensor H) :=
    TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl
  have hinterLin :
      (LinearMap.llcomp k _ _ _ e.toLinearMap).comp actL =
      (((LinearMap.llcomp k _ _ _).flip e.toLinearMap).comp actR).comp aH.toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl
  bialgIsoOfLinearEquiv e fun h =>
    have h1 : e.toLinearMap.comp ((bialgTensorObj (bialgTensorObj L M) N).ρ h) =
        e.toLinearMap.comp (actL ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h))) :=
      congrArg (e.toLinearMap.comp ·) (LinearMap.congr_fun hactL (Coalgebra.comul h))
    have h2 : e.toLinearMap.comp (actL ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h))) =
        (actR (aH ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h)))).comp e.toLinearMap :=
      LinearMap.congr_fun hinterLin ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h))
    have h3 :
        (actR (aH ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h)))).comp e.toLinearMap =
        (actR ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul h))).comp e.toLinearMap :=
      congrArg (fun s => (actR s).comp e.toLinearMap) (Coalgebra.coassoc_apply h)
    have h4 :
        (actR ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul h))).comp e.toLinearMap =
        ((bialgTensorObj L (bialgTensorObj M N)).ρ h).comp e.toLinearMap :=
      congrArg (·.comp e.toLinearMap) (LinearMap.congr_fun hactR (Coalgebra.comul h)).symm
    h1.trans (h2.trans (h3.trans h4))

/-- Left unitor isomorphism `𝟙 ⊗ M ≅ M` in `BialgRep k H`. -/
noncomputable def bialgLeftUnitor {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M : BialgRep k H) : bialgTensorObj (bialgTensorUnit k H) M ≅ M :=
  let e : k ⊗[k] M.V ≃ₗ[k] M.V := TensorProduct.lid k M.V
  have hpt : ∀ (a b : H) (c : k) (m : M.V),
      (Coalgebra.counit (R := k) a * c) • M.ρ b m =
        M.ρ (Coalgebra.counit (R := k) a • b) (c • m) := fun a b c m =>
    (congrArg (· • M.ρ b m) (mul_comm (Coalgebra.counit (R := k) a) c)).trans
      ((mul_smul c (Coalgebra.counit (R := k) a) (M.ρ b m)).trans
        ((congrArg (c • ·)
            (congrArg (fun f : Module.End k M.V => f m)
              (map_smul M.ρ (Coalgebra.counit (R := k) a) b).symm)).trans
          (map_smul (M.ρ (Coalgebra.counit (R := k) a • b)) c m).symm))
  have hlin : (LinearMap.llcomp k _ _ _ e.toLinearMap).comp
        (pairAction (bialgTensorUnit k H) M).toLinearMap =
      ((LinearMap.llcomp k _ _ _).flip e.toLinearMap).comp
        (M.ρ.toLinearMap.comp
          ((TensorProduct.lid k H).toLinearMap.comp
            ((Coalgebra.counit (R := k)).rTensor H))) :=
    TensorProduct.ext' fun a b => TensorProduct.ext' fun c m => hpt a b c m
  bialgIsoOfLinearEquiv e fun h =>
    (LinearMap.congr_fun hlin (Coalgebra.comul h)).trans
      (congrArg (fun x => (M.ρ x).comp e.toLinearMap)
        ((congrArg (TensorProduct.lid k H) (Coalgebra.rTensor_counit_comul h)).trans
          (one_smul k h)))

/-- Right unitor isomorphism `M ⊗ 𝟙 ≅ M` in `BialgRep k H`. -/
noncomputable def bialgRightUnitor {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (M : BialgRep k H) : bialgTensorObj M (bialgTensorUnit k H) ≅ M :=
  let e : M.V ⊗[k] k ≃ₗ[k] M.V := TensorProduct.rid k M.V
  have hpt : ∀ (a b : H) (m : M.V) (c : k),
      (Coalgebra.counit (R := k) b * c) • M.ρ a m =
        M.ρ (Coalgebra.counit (R := k) b • a) (c • m) := fun a b m c =>
    (congrArg (· • M.ρ a m) (mul_comm (Coalgebra.counit (R := k) b) c)).trans
      ((mul_smul c (Coalgebra.counit (R := k) b) (M.ρ a m)).trans
        ((congrArg (c • ·)
            (congrArg (fun f : Module.End k M.V => f m)
              (map_smul M.ρ (Coalgebra.counit (R := k) b) a).symm)).trans
          (map_smul (M.ρ (Coalgebra.counit (R := k) b • a)) c m).symm))
  have hlin : (LinearMap.llcomp k _ _ _ e.toLinearMap).comp
        (pairAction M (bialgTensorUnit k H)).toLinearMap =
      ((LinearMap.llcomp k _ _ _).flip e.toLinearMap).comp
        (M.ρ.toLinearMap.comp
          ((TensorProduct.rid k H).toLinearMap.comp
            ((Coalgebra.counit (R := k)).lTensor H))) :=
    TensorProduct.ext' fun a b => TensorProduct.ext' fun m c => hpt a b m c
  bialgIsoOfLinearEquiv e fun h =>
    (LinearMap.congr_fun hlin (Coalgebra.comul h)).trans
      (congrArg (fun x => (M.ρ x).comp e.toLinearMap)
        ((congrArg (TensorProduct.rid k H) (Coalgebra.lTensor_counit_comul h)).trans
          (one_smul k h)))

noncomputable instance bialgRepMonoidalCategory (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    MonoidalCategory (BialgRep k H) :=
  have eqH : ∀ {M N : BialgRep k H} (a b : BialgRepHom M N), a.hom = b.hom → a = b
    | _, _, ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  letI : MonoidalCategoryStruct (BialgRep k H) :=
    { tensorObj := bialgTensorObj
      whiskerLeft := fun X _ _ f => bialgTensorHom (𝟙 X) f
      whiskerRight := fun f Y => bialgTensorHom f (𝟙 Y)
      tensorHom := fun f g => bialgTensorHom f g
      tensorUnit := bialgTensorUnit k H
      associator := bialgAssociator
      leftUnitor := bialgLeftUnitor
      rightUnitor := bialgRightUnitor }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => eqH _ _ (TensorProduct.ext' fun _ _ => rfl))
    (tensorHom_comp_tensorHom := fun _ _ _ _ => eqH _ _ (TensorProduct.ext' fun _ _ => rfl))
    (associator_naturality := fun _ _ _ => eqH _ _ (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (leftUnitor_naturality := fun {X _} f =>
      eqH _ _ (TensorProduct.ext' fun (c : k) (m : X.V) => (map_smul f.hom c m).symm))
    (rightUnitor_naturality := fun {X _} f =>
      eqH _ _ (TensorProduct.ext' fun (m : X.V) (c : k) => (map_smul f.hom c m).symm))
    (pentagon := fun W X Y Z =>
      eqH _ _ (TensorProduct.ext (TensorProduct.ext (TensorProduct.ext
        (LinearMap.ext₂ fun (w : W.V) (x : X.V) => LinearMap.ext₂ fun (y : Y.V) (z : Z.V) =>
          (rfl : w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))))))))
    (triangle := fun X Y =>
      eqH _ _ (TensorProduct.ext_threefold fun (x : X.V) (c : k) (y : Y.V) =>
        (TensorProduct.smul_tmul c x y : (c • x) ⊗ₜ[k] y = x ⊗ₜ[k] (c • y)).symm))
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)

/-- An element `x` of a `k`-Hopf algebra `H` is `(g, h)`-skew-primitive if `g` and `h` are
grouplike elements of `H` and `Δ(x) = g ⊗ x + x ⊗ h`. -/
def IsSkewPrimitive (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (g h x : H) : Prop :=
  IsGroupLikeElem k g ∧ IsGroupLikeElem k h ∧
    Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h

/-- A skew-primitive element `x ∈ H` is nontrivial if it is `(g, h)`-skew-primitive for some
grouplike `g, h ∈ H` and is not of the trivial form `c • (g - h)` with `c ∈ k`. -/
def IsNontrivialSkewPrimitive (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (x : H) : Prop :=
  ∃ g h : H, IsSkewPrimitive k g h x ∧ ¬ ∃ c : k, x = c • (g - h)

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (H H' : Type u) [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H'],
      Nonempty (H ≃ₐ[k] H') →
      (∃ F : BialgRep k H ⥤ BialgRep k H',
        F.IsEquivalence ∧ F.Linear k ∧ Nonempty F.Monoidal) →
      ((∃ x : H, IsNontrivialSkewPrimitive k x) ↔
       (∃ x : H', IsNontrivialSkewPrimitive k x)) := by
  sorry

end OMA.S_mo_286695
