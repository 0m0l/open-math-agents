import Mathlib

/-!
# Tannakian categories equivalent as abelian categories

Source: https://mathoverflow.net/questions/48033
Asker: AFK
Credit: @evnsnclr
-/

namespace OMA.S_mo_48033

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

/-- A finite-dimensional right comodule over the coordinate Hopf algebra of an
affine group scheme, giving a finite-dimensional algebraic representation. -/
structure RationalRep (A : CommHopfAlgCat.{u} k) where
  V : ModuleCat.{u} k
  finite : Module.Finite k V
  coact : V →ₗ[k] V ⊗[k] A
  coassoc :
    (TensorProduct.assoc k V A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
      (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ coact
  counit :
    (TensorProduct.rid k V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ coact = LinearMap.id

variable {A : CommHopfAlgCat.{u} k}

abbrev Intertwiner (V W : RationalRep A) :=
  {f : V.V ⟶ W.V // f.hom.rTensor A ∘ₗ V.coact = W.coact ∘ₗ f.hom}

instance : Category (RationalRep A) where
  Hom := Intertwiner
  id V := ⟨𝟙 V.V, by simp [LinearMap.rTensor_id]⟩
  comp {V W X} f g := ⟨f.val ≫ g.val, by
    change (g.val.hom ∘ₗ f.val.hom).rTensor A ∘ₗ V.coact =
      X.coact ∘ₗ g.val.hom ∘ₗ f.val.hom
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, f.property,
      ← LinearMap.comp_assoc, g.property, LinearMap.comp_assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def forgetRep (A : CommHopfAlgCat.{u} k) : RationalRep A ⥤ ModuleCat.{u} k where
  obj V := V.V
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forgetRep A).Faithful where
  map_injective := Subtype.ext

/-- The trivial representation. -/
noncomputable def trivial (A : CommHopfAlgCat.{u} k) : RationalRep A where
  V := ModuleCat.of k k
  finite := inferInstanceAs (Module.Finite k k)
  coact := (TensorProduct.mk k k A).flip 1
  coassoc := by
    apply LinearMap.ext
    intro x
    simp [Algebra.TensorProduct.one_def]
  counit := by
    apply LinearMap.ext
    intro x
    simp

/-- The invariant-vector characterization of pro-unipotence for affine group schemes. -/
def ProUnipotent (A : CommHopfAlgCat.{u} k) : Prop :=
  ∀ V : RationalRep A, Nontrivial V.V →
    ∃ v : V.V, v ≠ 0 ∧ V.coact v = v ⊗ₜ[k] (1 : A)

/-- Pair the vector factors and multiply the two coefficient factors. -/
noncomputable def combine (D : Type u) [CommRing D] [Algebra k D]
    (V W : ModuleCat.{u} k) : (V ⊗[k] D) ⊗[k] (W ⊗[k] D) →ₗ[k] (V ⊗[k] W) ⊗[k] D :=
  (Algebra.TensorProduct.lmul' k (S := D)).toLinearMap.lTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V D W D).toLinearMap

/-- The usual diagonal tensor product of algebraic representations. -/
noncomputable def tensorRep (V W : RationalRep A) : RationalRep A := by
  letI := V.finite
  letI := W.finite
  let D := combine A V.V W.V
  let d := D ∘ₗ TensorProduct.map V.coact W.coact
  refine ⟨V.V ⊗ W.V, inferInstanceAs (Module.Finite k (V.V ⊗[k] W.V)), d, ?_, ?_⟩
  · let Δ := Bialgebra.comulAlgHom k A
    let aV := (TensorProduct.assoc k V.V A A).toLinearMap ∘ₗ V.coact.rTensor A
    let aW := (TensorProduct.assoc k W.V A A).toLinearMap ∘ₗ W.coact.rTensor A
    let D₂ := combine (A ⊗[k] A) V.V W.V
    have hV : aV ∘ₗ V.coact = Δ.toLinearMap.lTensor V.V ∘ₗ V.coact := V.coassoc
    have hW : aW ∘ₗ W.coact = Δ.toLinearMap.lTensor W.V ∘ₗ W.coact := W.coassoc
    have first :
        (TensorProduct.assoc k (V.V ⊗[k] W.V) A A).toLinearMap ∘ₗ d.rTensor A ∘ₗ D =
          D₂ ∘ₗ TensorProduct.map aV aW := by
      apply TensorProduct.ext_fourfold'
      intro v a w b
      simp [D, D₂, d, aV, aW, combine]
      induction V.coact v using TensorProduct.induction_on with
      | zero => simp
      | tmul v' a' =>
        induction W.coact w using TensorProduct.induction_on with
        | zero => simp
        | tmul w' b' => simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
      | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
    have second :
        Δ.toLinearMap.lTensor (V.V ⊗[k] W.V) ∘ₗ D =
          D₂ ∘ₗ TensorProduct.map (Δ.toLinearMap.lTensor V.V) (Δ.toLinearMap.lTensor W.V) := by
      apply TensorProduct.ext_fourfold'
      intro v a w b
      simp [D, D₂, combine, map_mul]
    change (TensorProduct.assoc k (V.V ⊗[k] W.V) A A).toLinearMap ∘ₗ
        d.rTensor A ∘ₗ (D ∘ₗ TensorProduct.map V.coact W.coact) =
      Δ.toLinearMap.lTensor (V.V ⊗[k] W.V) ∘ₗ (D ∘ₗ TensorProduct.map V.coact W.coact)
    simp only [← LinearMap.comp_assoc, first, second]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, hV, hW]
  · let ε := Bialgebra.counitAlgHom k A
    let eV := (TensorProduct.rid k V.V).toLinearMap ∘ₗ ε.toLinearMap.lTensor V.V
    let eW := (TensorProduct.rid k W.V).toLinearMap ∘ₗ ε.toLinearMap.lTensor W.V
    have hV : eV ∘ₗ V.coact = LinearMap.id := V.counit
    have hW : eW ∘ₗ W.coact = LinearMap.id := W.counit
    have h :
        (TensorProduct.rid k (V.V ⊗[k] W.V)).toLinearMap ∘ₗ
          ε.toLinearMap.lTensor (V.V ⊗[k] W.V) ∘ₗ D = TensorProduct.map eV eW := by
      apply TensorProduct.ext_fourfold'
      intro v a w b
      simp [D, combine, eV, eW, map_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        mul_smul, smul_comm (ε a) (ε b) v]
    change (TensorProduct.rid k (V.V ⊗[k] W.V)).toLinearMap ∘ₗ
      ε.toLinearMap.lTensor (V.V ⊗[k] W.V) ∘ₗ (D ∘ₗ TensorProduct.map V.coact W.coact) = _
    simp only [← LinearMap.comp_assoc, h]
    rw [← TensorProduct.map_comp, hV, hW, TensorProduct.map_id]

noncomputable def tensorIntertwiner {V V' W W' : RationalRep A}
    (f : V ⟶ V') (g : W ⟶ W') : tensorRep V W ⟶ tensorRep V' W' := by
  refine ⟨f.val ⊗ₘ g.val, ?_⟩
  let f₀ := f.val.hom
  let g₀ := g.val.hom
  have h : (TensorProduct.map f₀ g₀).rTensor A ∘ₗ combine A V.V W.V =
      combine A V'.V W'.V ∘ₗ TensorProduct.map (f₀.rTensor A) (g₀.rTensor A) := by
    apply TensorProduct.ext_fourfold'
    intro v a w b
    simp [combine]
  change (TensorProduct.map f₀ g₀).rTensor A ∘ₗ
      (combine A V.V W.V ∘ₗ TensorProduct.map V.coact W.coact) =
    (combine A V'.V W'.V ∘ₗ TensorProduct.map V'.coact W'.coact) ∘ₗ
      TensorProduct.map f₀ g₀
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp, f.property, g.property]

/-- Lift a vector space isomorphism that intertwines the two coactions. -/
noncomputable def liftRepIso {V W : RationalRep A} (e : V.V ≅ W.V)
    (he : e.hom.hom.rTensor A ∘ₗ V.coact = W.coact ∘ₗ e.hom.hom) : V ≅ W := by
  have h₁ : e.inv.hom ∘ₗ e.hom.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom e.hom_inv_id
  have h₂ : e.hom.hom ∘ₗ e.inv.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom e.inv_hom_id
  refine ⟨⟨e.hom, he⟩, ⟨e.inv, ?_⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩
  calc
    e.inv.hom.rTensor A ∘ₗ W.coact =
        e.inv.hom.rTensor A ∘ₗ ((W.coact ∘ₗ e.hom.hom) ∘ₗ e.inv.hom) := by
      rw [LinearMap.comp_assoc, h₂, LinearMap.comp_id]
    _ = V.coact ∘ₗ e.inv.hom := by
      rw [← he, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp,
        h₁, LinearMap.rTensor_id, LinearMap.id_comp]

noncomputable def repAssociator (V W X : RationalRep A) :
    tensorRep (tensorRep V W) X ≅ tensorRep V (tensorRep W X) := by
  refine liftRepIso (α_ V.V W.V X.V) ?_
  change (TensorProduct.assoc k V.V W.V X.V).toLinearMap.rTensor A ∘ₗ
    (combine A (V.V ⊗ W.V) X.V ∘ₗ
      TensorProduct.map (combine A V.V W.V ∘ₗ TensorProduct.map V.coact W.coact) X.coact) =
    (combine A V.V (W.V ⊗ X.V) ∘ₗ
      TensorProduct.map V.coact (combine A W.V X.V ∘ₗ TensorProduct.map W.coact X.coact)) ∘ₗ
      (TensorProduct.assoc k V.V W.V X.V).toLinearMap
  apply TensorProduct.ext_threefold
  intro v w x
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul v' a =>
    induction W.coact w using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hb, hc]
    | tmul w' b =>
      induction X.coact x using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp [TensorProduct.tmul_add, map_add, hc, hd]
      | tmul x' c =>
        simp [combine, mul_assoc]
        rfl

noncomputable def repLeftUnitor (V : RationalRep A) : tensorRep (trivial A) V ≅ V := by
  refine liftRepIso (λ_ V.V) ?_
  change (TensorProduct.lid k V.V).toLinearMap.rTensor A ∘ₗ
    (combine A (ModuleCat.of k k) V.V ∘ₗ
      TensorProduct.map ((TensorProduct.mk k k A).flip 1) V.coact) =
    V.coact ∘ₗ (TensorProduct.lid k V.V).toLinearMap
  apply TensorProduct.ext'
  intro r v
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.tmul_add, map_add, smul_add, ha, hb]
  | tmul v' a => simp [combine, TensorProduct.smul_tmul']

noncomputable def repRightUnitor (V : RationalRep A) : tensorRep V (trivial A) ≅ V := by
  refine liftRepIso (ρ_ V.V) ?_
  change (TensorProduct.rid k V.V).toLinearMap.rTensor A ∘ₗ
    (combine A V.V (ModuleCat.of k k) ∘ₗ
      TensorProduct.map V.coact ((TensorProduct.mk k k A).flip 1)) =
    V.coact ∘ₗ (TensorProduct.rid k V.V).toLinearMap
  apply TensorProduct.ext'
  intro v r
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, map_add, smul_add, ha, hb]
  | tmul v' a => simp [combine, TensorProduct.smul_tmul']

noncomputable instance : MonoidalCategoryStruct (RationalRep A) where
  tensorObj := tensorRep
  tensorHom := tensorIntertwiner
  whiskerLeft V _ _ f := tensorIntertwiner (𝟙 V) f
  whiskerRight f V := tensorIntertwiner f (𝟙 V)
  tensorUnit := trivial A
  associator := repAssociator
  leftUnitor := repLeftUnitor
  rightUnitor := repRightUnitor

noncomputable def forgetRepMonoidalData : Monoidal.InducingFunctorData (forgetRep A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by
    intros
    simp only [Iso.refl_inv, Iso.refl_hom]
    rfl
  whiskerRight_eq := by
    intros
    simp only [Iso.refl_inv, Iso.refl_hom]
    rfl
  tensorHom_eq := by
    intros
    simp only [Iso.refl_inv, Iso.refl_hom]
    rfl
  associator_eq X Y Z := by
    change (α_ X.V Y.V Z.V).hom =
      (𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V : ModuleCat k) ⊗ₘ 𝟙 Z.V)) ≫
        (α_ X.V Y.V Z.V).hom ≫ ((𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V : ModuleCat k)) ≫ 𝟙 _)
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq X := by
    change (λ_ X.V).hom =
      (𝟙 _ ≫ (𝟙 (𝟙_ (ModuleCat k)) ⊗ₘ 𝟙 X.V)) ≫ (λ_ X.V).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq X := by
    change (ρ_ X.V).hom =
      (𝟙 _ ≫ (𝟙 X.V ⊗ₘ 𝟙 (𝟙_ (ModuleCat k)))) ≫ (ρ_ X.V).hom
    simp only [id_tensorHom_id, Category.id_comp]

noncomputable instance : MonoidalCategory (RationalRep A) :=
  Monoidal.induced (forgetRep A) forgetRepMonoidalData

noncomputable instance : (forgetRep A).Monoidal :=
  Monoidal.fromInducedMonoidal (forgetRep A) forgetRepMonoidalData

/-- The usual flip of the two representation factors. -/
noncomputable def repBraiding (V W : RationalRep A) : V ⊗ W ≅ W ⊗ V := by
  refine liftRepIso (β_ V.V W.V) ?_
  let flip := (TensorProduct.comm k V.V W.V).toLinearMap
  let flipCoact := (TensorProduct.comm k (V.V ⊗[k] A) (W.V ⊗[k] A)).toLinearMap
  have h : flip.rTensor A ∘ₗ combine A V.V W.V =
      combine A W.V V.V ∘ₗ flipCoact := by
    apply TensorProduct.ext_fourfold'
    intro v a w b
    simp [flip, flipCoact, combine, mul_comm a b]
  have naturality : flipCoact ∘ₗ TensorProduct.map V.coact W.coact =
      TensorProduct.map W.coact V.coact ∘ₗ flip := by
    apply TensorProduct.ext'
    intro v w
    simp [flip, flipCoact]
  change flip.rTensor A ∘ₗ (combine A V.V W.V ∘ₗ TensorProduct.map V.coact W.coact) =
    (combine A W.V V.V ∘ₗ TensorProduct.map W.coact V.coact) ∘ₗ flip
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, naturality, LinearMap.comp_assoc]

noncomputable instance : BraidedCategory (RationalRep A) :=
  .ofFaithful (forgetRep A) repBraiding (fun _ _ => by
    change 𝟙 _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id])

noncomputable instance : (forgetRep A).Braided where
  braided _ _ := by
    change 𝟙 _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

noncomputable instance : SymmetricCategory (RationalRep A) :=
  .ofFaithful (forgetRep A)

/--
AFK, https://mathoverflow.net/questions/48033.

Does a unit-preserving equivalence of abelian representation categories force
the original groups to be isomorphic when the first group is pro-unipotent?

The opening sentence specifies Tannakian representation categories over k.
The groups are affine group schemes over the same field, encoded contravariantly
by their commutative coordinate Hopf algebras. The field has arbitrary
characteristic. The equality F(1_A) = 1_B means isomorphism of the two trivial objects.
An equivalence of the underlying categories of abelian categories is
automatically additive. The parenthetical exclusion of a tensor equivalence
means that the given functor has no strong monoidal structure preserving the
usual symmetry of the representation tensor products, as used for Tannakian
categories and in Theo Johnson-Freyd’s comment on symmetric monoidal structures.
The central question specifies pro-unipotence
of the first group, expressed by the invariant-vector criterion for all
nonzero finite-dimensional representations.

Not stated here: the general inquiry about G and H and the reference
request about tensor deformations are open-ended.

Controls: over the prime fields of orders 2, 3 and 5, compared the augmented
representation algebras of the group schemes alpha_p and the constant Z/pZ
with k[t]/(t^p), checked the diagonal actions of t on the regular-module
tensor square, and counted field-valued points (1 and p). For p = 2 and p = 3,
also enumerated the invertible multipliers on the regular-module tensor square.
Both group schemes are unipotent. The common augmentation identifies the
trivial modules. The two values of the coproduct on t differ by t tensor t. Naturality
with respect to the separate regular-module multiplications makes any
candidate tensorator at the pair of regular modules commute with both
actions of t. An invertible tensorator would then identify the coproducts.
See also Etingof and Gelaki, Corollary 6.4, https://arxiv.org/pdf/1901.00528#page=22.
-/
theorem main : ∀ (G H : CommHopfAlgCat.{u} k) (F : RationalRep G ≌ RationalRep H),
    Nonempty (F.functor.obj (trivial G) ≅ trivial H) →
    (¬ Nonempty F.functor.Braided) → ProUnipotent G → Nonempty (G ≅ H) := by
  sorry

end OMA.S_mo_48033
