import OMAStatements.S_mo_319879
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Cover.Sigma
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Unramified.Field
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-
Crux. For every universe u, every scheme X in universe u, every commutative
ring R in universe u, every map Spec R → X, and every degree-one fppf
cohomology class on that object over X with coefficients in the additive
sheaf Y ↦ Γ(Y, ⊤), the class is zero. The needed descent step is exactness
of S → S ⊗[R] S → S ⊗[R] (S ⊗[R] S) for every faithfully flat R-algebra S,
with the maps given by alternating sums of unit insertions.

The degree-two obstruction uses two copies of the affine line in
characteristic two glued over the punctured line. The Frobenius connecting
class of the inverse coordinate on the overlap cannot be the difference
of restrictions from the charts. Its Mayer–Vietoris boundary gives the
locally trivial class.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

private lemma coeff_toLaurent_neg_one {k : Type*} [CommRing k] (p : Polynomial k) :
    p.toLaurent.coeff (-1) = 0 := by
  by_contra h
  have hm : (-1 : ℤ) ∈ p.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr h
  rw [support_coeff_toLaurent] at hm
  obtain ⟨n, _, hn⟩ := Finset.mem_map.mp hm
  change (n : ℤ) = -1 at hn
  omega

private lemma coeff_sq_neg_one {k : Type*} [CommRing k] [CharP k 2]
    (f : k[T;T⁻¹]) : (f ^ 2).coeff (-1) = 0 := by
  letI : CharP (k[T;T⁻¹]) 2 :=
    charP_of_injective_ringHom (f := LaurentPolynomial.C) (by
      intro a b h
      simpa using congrArg (fun f : k[T;T⁻¹] => f.coeff 0) h) 2
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have h := map_add (frobenius (k[T;T⁻¹]) 2) p q
    change (p + q) ^ 2 = p ^ 2 + q ^ 2 at h
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | C_mul_T n a =>
    rw [mul_pow, T_pow, ← map_pow, ← single_eq_C_mul_T]
    have hn : (-1 : ℤ) ≠ (2 : ℤ) * n := by omega
    exact Finsupp.single_eq_of_ne hn

private lemma laurent_nonextendability {k : Type*} [CommRing k] [Nontrivial k] [CharP k 2]
    (p : Polynomial k) (f : k[T;T⁻¹]) : T (-1) ≠ p.toLaurent + f ^ 2 := by
  intro h
  have hc := congrArg (fun q : k[T;T⁻¹] => q.coeff (-1)) h
  simp only [T_apply, if_true, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_toLaurent_neg_one, coeff_sq_neg_one, add_zero] at hc
  exact one_ne_zero hc

open scoped TensorProduct
open Algebra.TensorProduct

section
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

private def cechZero : S →ₗ[R] S ⊗[R] S :=
  includeRight.toLinearMap - includeLeft.toLinearMap

private def cechOne : (S ⊗[R] S) →ₗ[R] S ⊗[R] (S ⊗[R] S) :=
  includeRight.toLinearMap -
    (includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S +
    (includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap.lTensor S

private lemma cechZero_apply (a : S) :
    cechZero R S a = (1 : S) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : S) := rfl

private lemma cechOne_apply (a b : S) :
    cechOne R S (a ⊗ₜ[R] b) =
      (1 : S) ⊗ₜ[R] (a ⊗ₜ[R] b) - a ⊗ₜ[R] ((1 : S) ⊗ₜ[R] b) +
        a ⊗ₜ[R] (b ⊗ₜ[R] (1 : S)) := rfl

private def cechContract (A : Type*) [AddCommGroup A] [Module R A] :
    (S ⊗[R] (S ⊗[R] A)) →ₗ[R] S ⊗[R] A :=
  (TensorProduct.map (LinearMap.mul' R S) LinearMap.id).comp
    (TensorProduct.assoc R S S A).symm.toLinearMap

private lemma cechContract_apply {A : Type*} [AddCommGroup A] [Module R A]
    (a b : S) (c : A) :
    cechContract R S A (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = (a * b) ⊗ₜ[R] c := by
  simp [cechContract, LinearMap.mul'_apply]

private lemma cech_comp_zero : (cechOne R S).comp (cechZero R S) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, cechZero_apply, map_sub, cechOne_apply,
    LinearMap.zero_apply]
  abel

private lemma cechContract_homotopy :
    (cechContract R S (S ⊗[R] S)).comp ((cechOne R S).lTensor S) +
      ((cechZero R S).lTensor S).comp (cechContract R S S) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a z
  let l := TensorProduct.mk R S (S ⊗[R] S) a
  change ((cechContract R S (S ⊗[R] S)).comp ((cechOne R S).lTensor S) +
      ((cechZero R S).lTensor S).comp (cechContract R S S)).comp l z =
    LinearMap.id.comp l z
  apply DFunLike.congr_fun
  apply TensorProduct.ext'
  intro b c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    cechOne_apply, cechZero_apply, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    map_add, map_sub, cechContract_apply, mul_one, LinearMap.id_apply, l,
    TensorProduct.mk_apply]
  abel

private lemma cech_exact [Module.FaithfullyFlat R S] :
    Function.Exact (cechZero R S) (cechOne R S) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  intro z
  constructor
  · intro hz
    refine ⟨cechContract R S S z, ?_⟩
    have h := LinearMap.congr_fun (cechContract_homotopy R S) z
    simpa [hz] using h
  · rintro ⟨x, rfl⟩
    have h : ((cechOne R S).lTensor S).comp ((cechZero R S).lTensor S) = 0 := by
      rw [← LinearMap.lTensor_comp, cech_comp_zero, LinearMap.lTensor_zero]
    exact LinearMap.congr_fun h x
end


open CategoryTheory Limits AlgebraicGeometry Abelian Opposite OMA.S_mo_319879
universe u v w
noncomputable section

private abbrev sectionGroups : Scheme.{u}ᵒᵖ ⥤ Ab.{u + 1} :=
  Scheme.Γ ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} Ab.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1}

private def sectionRepresentation :
    yoneda.obj (Spec (CommRingCat.of (MvPolynomial (ULift.{u} Unit) (ULift.{u} ℤ)))) ≅
      Scheme.Γ ⋙ forget CommRingCat.{u} :=
  NatIso.ofComponents (fun Y =>
    ((AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)).trans
      (Equiv.funUnique (ULift.{u} Unit) _)).toIso) (by
    intro Y Z f
    apply ConcreteCategory.hom_ext
    intro g
    exact AffineSpace.toSpecMvPolyIntEquiv_comp _ f.unop g (ULift.up ()))

private lemma sectionGroups_isSheaf :
    Presheaf.IsSheaf Scheme.fppfTopology (sectionGroups.{u}) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab.{u + 1})).2
  change Presheaf.IsSheaf Scheme.fppfTopology
    ((Scheme.Γ ⋙ forget CommRingCat.{u}) ⋙ uliftFunctor.{u + 1})
  rw [← Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerRight sectionRepresentation (uliftFunctor.{u + 1}))]
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  exact Presieve.isSheaf_comp_uliftFunctor _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj (Spec (CommRingCat.of (MvPolynomial (ULift.{u} Unit) (ULift.{u} ℤ))))))

private def additiveSections (X : Scheme.{u}) : Sheaf (FppfSite X) Ab.{u + 1} :=
  (Scheme.fppfTopology.overPullback Ab.{u + 1} X).obj ⟨sectionGroups, sectionGroups_isSheaf⟩


private lemma two_zero_of_over (X : Scheme.{u}) (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2))))
    (Y : Over X) : (2 : Γ(Y.left, ⊤)) = 0 := by
  let f := (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} (ZMod 2)))).inv ≫
    (Y.hom ≫ base).appTop
  have h : (2 : ULift.{u} (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  simpa only [map_ofNat, map_zero] using congrArg (fun a : ULift.{u} (ZMod 2) ↦ f a) h

private def squaring {X : Scheme.{u}} (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) :
    additiveSections X ⟶ additiveSections X where
  hom :=
    { app := fun Y ↦ AddCommGrpCat.ofHom
        { toFun := fun z ↦ ULift.up ((show Γ(Y.unop.left, ⊤) from z.down) ^ 2)
          map_zero' := by
            apply ULift.ext
            change (0 : Γ(Y.unop.left, ⊤)) ^ 2 = 0
            exact zero_pow (by decide : (2 : ℕ) ≠ 0)
          map_add' := fun a b ↦ by
            apply ULift.ext
            let a' : Γ(Y.unop.left, ⊤) := a.down
            let b' : Γ(Y.unop.left, ⊤) := b.down
            change (a' + b')^2 = a'^2 + b'^2
            have sqadd (x y : Γ(Y.unop.left, ⊤)) : (x + y)^2 = x^2 + y^2 := by
              simp only [add_sq, two_zero_of_over X base Y.unop, zero_mul, add_zero]
            exact sqadd a' b'  }
      naturality := by
        intro U V g
        apply ConcreteCategory.hom_ext
        intro z
        apply ULift.ext
        change (g.unop.left.appTop z.down)^2 = g.unop.left.appTop ((show Γ(U.unop.left, ⊤) from z.down)^2)
        rw [map_pow] }

private def frobeniusSequence {X : Scheme.{u}}
    (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) :
    ShortComplex (Sheaf (FppfSite X) Ab.{u + 1}) :=
  ShortComplex.kernelSequence (squaring base)

private lemma frobeniusSequence_exact {X : Scheme.{u}}
    (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2))))
    [Epi (squaring base)] : (frobeniusSequence base).ShortExact :=
  by
    unfold frobeniusSequence
    exact { exact := ShortComplex.kernelSequence_exact _, epi_g := ‹Epi (squaring base)› }

private lemma exists_flat_root (R : CommRingCat.{u}) (x : R) :
    ∃ (S : CommRingCat.{u}) (i : R ⟶ S) (y : S),
      i.hom.FaithfullyFlat ∧ i.hom.FinitePresentation ∧ y ^ 2 = i x := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · refine ⟨R, 𝟙 _, 0, ?_, ?_, Subsingleton.elim _ _⟩
    · exact (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := R)).2 inferInstance
    · exact RingHom.FinitePresentation.id R
  let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.C x
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C x (by decide : (2 : ℕ) ≠ 0)
  have hdeg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  let B := AdjoinRoot p
  haveI : Module.Free R B := hp.free_adjoinRoot
  haveI : Nontrivial B := by
    let Rb := (AdjoinRoot.powerBasis' hp).basis
    letI : Nonempty (Fin (AdjoinRoot.powerBasis' hp).dim) := ⟨⟨0, by change 0 < p.natDegree; rw [hdeg]; decide⟩⟩
    exact Rb.repr.symm.injective.nontrivial
  refine ⟨CommRingCat.of B, CommRingCat.ofHom (algebraMap R B), AdjoinRoot.root p,
    (RingHom.faithfullyFlat_algebraMap_iff).2 inferInstance, ?_, ?_⟩
  · exact (RingHom.finitePresentation_algebraMap).2 inferInstance
  · change AdjoinRoot.root p ^ 2 = algebraMap R B x
    rw [AdjoinRoot.algebraMap_eq]
    have hr := AdjoinRoot.eval₂_root p
    simpa only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] using hr

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

private lemma boundary_obstruction
    {W A B X : C}
    (j₀ : W ⟶ A) (j₁ : W ⟶ B) (i₀ : A ⟶ X) (i₁ : B ⟶ X)
    (h : j₀ ≫ i₀ = j₁ ≫ i₁)
    (S : ShortComplex C) (hs : S.ShortExact)
    (t : W ⟶ S.X₃)
    (hA : ∀ x : Ext.{w} A S.X₁ 1, ∃ f : A ⟶ S.X₃, (Ext.mk₀ f).comp hs.extClass (by simp) = x)
    (hB : ∀ x : Ext.{w} B S.X₁ 1, ∃ f : B ⟶ S.X₃, (Ext.mk₀ f).comp hs.extClass (by simp) = x)
    (ht : ∀ (a : A ⟶ S.X₃) (b : B ⟶ S.X₃) (c : W ⟶ S.X₂),
      t ≠ j₀ ≫ a - j₁ ≫ b + c ≫ S.g)
    (mv : (ShortComplex.mk (biprod.lift j₀ (-j₁)) (biprod.desc i₀ i₁)
      (by simp [biprod.lift_desc, h])).ShortExact) :
    ∃ a : Ext.{w} X S.X₁ 2, a ≠ 0 ∧
      (Ext.mk₀ i₀).comp a (zero_add 2) = 0 ∧ (Ext.mk₀ i₁).comp a (zero_add 2) = 0 := by
  let c : Ext.{w} W S.X₁ 1 := (Ext.mk₀ t).comp hs.extClass (by simp)
  let a : Ext.{w} X S.X₁ 2 := mv.extClass.comp c (by decide)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro ha
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ mv S.X₁ c (by decide : 1 + 1 = 2) ha
    let x₀ := (Ext.mk₀ (biprod.inl : A ⟶ A ⊞ B)).comp b (by simp : 0 + 1 = 1)
    let x₁ := (Ext.mk₀ (biprod.inr : B ⟶ A ⊞ B)).comp b (by simp : 0 + 1 = 1)
    obtain ⟨f₀, hf₀⟩ := hA x₀
    obtain ⟨f₁, hf₁⟩ := hB x₁
    have hb' : b = (Ext.mk₀ (biprod.desc f₀ f₁)).comp hs.extClass (by simp) := by
      apply Ext.biprod_ext
      · rw [Ext.mk₀_comp_mk₀_assoc, biprod.inl_desc]
        exact hf₀.symm
      · rw [Ext.mk₀_comp_mk₀_assoc, biprod.inr_desc]
        exact hf₁.symm
    change (Ext.mk₀ (biprod.lift j₀ (-j₁))).comp b _ = c at hb
    rw [hb', Ext.mk₀_comp_mk₀_assoc, biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg] at hb
    have hc : (Ext.mk₀ (t - (j₀ ≫ f₀ - j₁ ≫ f₁))).comp hs.extClass (zero_add 1) = 0 := by
      change (Ext.mk₀ (t - (j₀ ≫ f₀ - j₁ ≫ f₁))).comp hs.extClass (zero_add 1) = 0
      rw [show Ext.mk₀ (t - (j₀ ≫ f₀ - j₁ ≫ f₁)) =
        Ext.mk₀ t - Ext.mk₀ (j₀ ≫ f₀ - j₁ ≫ f₁) from Ext.addEquiv₀.symm.map_sub _ _,
        sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, hb]
      change c + -c = 0
      exact add_neg_cancel c
    obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₃ W hs _ (by simp : 0 + 1 = 1) hc
    obtain ⟨e, rfl⟩ := (Ext.mk₀_bijective W S.X₂).2 d
    change (Ext.mk₀ e).comp (Ext.mk₀ S.g) _ = _ at hd
    rw [Ext.mk₀_comp_mk₀] at hd
    exact ht f₀ f₁ e (by
      have he := (Ext.mk₀_bijective W S.X₃).1 hd
      calc
        t = (t - (j₀ ≫ f₀ - j₁ ≫ f₁)) + (j₀ ≫ f₀ - j₁ ≫ f₁) := by abel
        _ = _ := by rw [← he, add_comm])
  · have hz : (Ext.mk₀ (biprod.desc i₀ i₁)).comp a (by simp : 0 + 2 = 2) = 0 := by
      dsimp [a]
      exact mv.comp_extClass_assoc c (by decide)
    calc
      _ = (Ext.mk₀ (biprod.inl : A ⟶ A ⊞ B)).comp
          ((Ext.mk₀ (biprod.desc i₀ i₁)).comp a (zero_add 2)) (zero_add 2) := by
            rw [Ext.mk₀_comp_mk₀_assoc, biprod.inl_desc]
      _ = _ := by rw [hz, Ext.comp_zero]
  · have hz : (Ext.mk₀ (biprod.desc i₀ i₁)).comp a (by simp : 0 + 2 = 2) = 0 := by
      dsimp [a]
      exact mv.comp_extClass_assoc c (by decide)
    calc
      _ = (Ext.mk₀ (biprod.inr : B ⟶ A ⊞ B)).comp
          ((Ext.mk₀ (biprod.desc i₀ i₁)).comp a (zero_add 2)) (zero_add 2) := by
            rw [Ext.mk₀_comp_mk₀_assoc, biprod.inr_desc]
      _ = _ := by rw [hz, Ext.comp_zero]

private lemma boundary_lifts
    (A : C) (S : ShortComplex C) (hS : S.ShortExact)
    (h : ∀ x : Ext.{w} A S.X₂ 1, x = 0)
    (x : Ext.{w} A S.X₁ 1) :
    ∃ f : A ⟶ S.X₃, (Ext.mk₀ f).comp hS.extClass (zero_add 1) = x := by
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₁ A hS x (h _) (zero_add 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A S.X₃).2 e
  exact ⟨f, he⟩

private lemma h1_eq_zero_of_injective_lifts [EnoughInjectives C] (A F : C)
    (h : ∀ (I : InjectivePresentation F) (f : A ⟶ cokernel I.f),
      ∃ g : A ⟶ I.J, g ≫ cokernel.π I.f = f)
    (x : Ext.{w} A F 1) : x = 0 := by
  let I : InjectivePresentation F := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  obtain ⟨f, hf⟩ := boundary_lifts A S hs (fun e ↦ Ext.eq_zero_of_injective e) x
  obtain ⟨g, hg⟩ := h I f
  rw [← hf, ← hg, ← Ext.mk₀_comp_mk₀_assoc]
  rw [hs.comp_extClass, Ext.comp_zero]

private def freeHomEquiv {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U : Over X} {F : Sheaf J Ab.{u + 1}} :
    (((freeRepresentable J).obj U) ⟶ F) ≃ (F.obj.obj (op U)) :=
  ((sheafificationAdjunction J Ab.{u + 1}).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight (Over X)ᵒᵖ).homEquiv _ _).trans
      uliftYonedaEquiv)

private lemma freeHomEquiv_precomp {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U V : Over X} {F : Sheaf J Ab.{u + 1}} (f : U ⟶ V)
    (g : (freeRepresentable J).obj V ⟶ F) :
    freeHomEquiv ((freeRepresentable J).map f ≫ g) =
      F.obj.map f.op (freeHomEquiv g) := by
  simp only [freeHomEquiv, Equiv.trans_apply, Functor.comp_map, Functor.whiskeringRight_obj_map,
    Adjunction.homEquiv_naturality_left]
  rw [← Functor.whiskeringRight_obj_map]
  rw [Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality _ f.op).symm

private lemma freeHomEquiv_postcomp {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U : Over X} {F G : Sheaf J Ab.{u + 1}} (f : (freeRepresentable J).obj U ⟶ F)
    (g : F ⟶ G) :
    freeHomEquiv (f ≫ g) = g.hom.app (op U) (freeHomEquiv f) := by
  simp only [freeHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    uliftYonedaEquiv_comp]
  rfl

private lemma freeHomEquiv_add {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U : Over X} {F : Sheaf J Ab.{u + 1}} (f g : (freeRepresentable J).obj U ⟶ F) :
    freeHomEquiv (f + g) = freeHomEquiv f + freeHomEquiv g := by
  let t := 𝟙 ((freeRepresentable J).obj U)
  have hh (q : (freeRepresentable J).obj U ⟶ F) :
      freeHomEquiv q = q.hom.app (op U) (freeHomEquiv t) := by
    simpa only [t, Category.id_comp] using freeHomEquiv_postcomp t q
  rw [hh (f + g), hh f, hh g]
  rfl


private lemma squaring_epi {X : Scheme.{u}}
    (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) : Epi (squaring base) := by
  apply (Sheaf.isLocallySurjective_iff_epi' Ab (squaring base)).1
  constructor
  intro Y s
  change Presheaf.imageSieve (squaring base).hom s ∈ (Scheme.fppfTopology.over X) Y
  rw [GrothendieckTopology.mem_over_iff]
  let A := Y.left.affineOpenCover
  let R (j : A.I₀) := A.X j
  let p (j : A.I₀) : Spec (R j) ⟶ Y.left := A.f j
  let x (j : A.I₀) : R j :=
    (Scheme.ΓSpecIso (R j)).hom ((p j).appTop (show Γ(Y.left, ⊤) from s.down))
  choose S i y hi hfp hy using fun j ↦ exists_flat_root (R j) (x j)
  have hflat (j : A.I₀) : Flat (Spec.map (i j)) :=
    ((flat_and_surjective_SpecMap_iff (i j)).2 (hi j)).1
  have hsurj (j : A.I₀) : Surjective (Spec.map (i j)) :=
    ((flat_and_surjective_SpecMap_iff (i j)).2 (hi j)).2
  have hpres (j : A.I₀) : LocallyOfFinitePresentation (Spec.map (i j)) :=
    (LocallyOfFinitePresentation.SpecMap_iff (i j)).2 (hfp j)
  let f (j : A.I₀) : Spec (S j) ⟶ Y.left := Spec.map (i j) ≫ p j
  let U : Y.left.Cover Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers A.I₀ (fun j ↦ Spec (S j)) f
      (fun a ↦ by
        obtain ⟨b, hb⟩ := A.covers a
        obtain ⟨c, hc⟩ := (hsurj (A.idx a)).surj b
        exact ⟨A.idx a, c, by rw [Scheme.Hom.comp_apply, hc]; exact hb⟩)
      (fun j ↦ by
        have : IsOpenImmersion (p j) := A.map_prop j
        exact ⟨inferInstanceAs (Flat (Spec.map (i j) ≫ p j)),
          inferInstanceAs (LocallyOfFinitePresentation (Spec.map (i j) ≫ p j))⟩)
  apply Scheme.fppfTopology.superset_covering _ (Precoverage.generate_mem_toGrothendieck U.mem₀)
  rw [Sieve.giGenerate.gc.le_iff_le]
  rw [Presieve.ofArrows_le_iff]
  intro j
  apply (Sieve.overEquiv_iff _ _).2
  refine ⟨ULift.up ((Scheme.ΓSpecIso (S j)).inv (y j)), ?_⟩
  apply ULift.ext
  let z : Γ(Y.left, ⊤) := s.down
  change ((Scheme.ΓSpecIso (S j)).inv (y j))^2 = (f j).appTop z
  let e := Scheme.ΓSpecIso (S j)
  have hn : ((f j).appTop ≫ e.hom) = (p j).appTop ≫ (Scheme.ΓSpecIso (R j)).hom ≫ i j := by
    change ((Spec.map (i j) ≫ p j).appTop ≫ e.hom) = _
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  apply e.commRingCatIsoToRingEquiv.injective
  calc
    _ = (e.hom (e.inv (y j)))^2 := map_pow e.hom.hom _ 2
    _ = (y j)^2 := congrArg (fun t : S j ↦ t^2) (Iso.inv_hom_id_apply e _)
    _ = i j (x j) := hy j
    _ = _ := (congrArg (fun g : Γ(Y.left, ⊤) ⟶ S j ↦ g z) hn).symm

private abbrev k := ULift.{u} (ZMod 2)
private abbrev line := Spec (CommRingCat.of (Polynomial k.{u}))
private abbrev punctured := Spec (CommRingCat.of (k.{u}[T;T⁻¹]))

private def puncture : punctured.{u} ⟶ line.{u} :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

private instance : IsOpenImmersion (puncture.{u}) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial k.{u}) k.{u}[T;T⁻¹])))
  exact IsOpenImmersion.of_isLocalization Polynomial.X

private abbrev doubleDiagram := span puncture.{u} puncture.{u}
private instance : HasColimit (doubleDiagram.{u}) :=
  inferInstanceAs (HasPushout (puncture.{u}) (puncture.{u}))

private abbrev doubled := colimit doubleDiagram.{u}

private def chart (i : WalkingPair) : line.{u} ⟶ doubled.{u} :=
  match i with
  | .left => colimit.ι doubleDiagram.{u} WalkingSpan.left
  | .right => colimit.ι doubleDiagram.{u} WalkingSpan.right

private instance (i : WalkingPair) : IsOpenImmersion (chart.{u} i) :=
  by
    cases i
    · exact inferInstanceAs (IsOpenImmersion (colimit.ι doubleDiagram.{u} WalkingSpan.left))
    · exact inferInstanceAs (IsOpenImmersion (colimit.ι doubleDiagram.{u} WalkingSpan.right))

private lemma puncture_chart :
    puncture.{u} ≫ chart WalkingPair.left = puncture ≫ chart WalkingPair.right := by
  calc
    _ = colimit.ι doubleDiagram WalkingSpan.zero := colimit.w _ WalkingSpan.Hom.fst
    _ = _ := (colimit.w _ WalkingSpan.Hom.snd).symm

private lemma chart_covers (x : doubled.{u}) : ∃ i y, chart i y = x := by
  obtain ⟨i, y, hy⟩ := (Scheme.IsLocallyDirected.openCover doubleDiagram.{u}).exists_eq x
  change colimit.ι doubleDiagram.{u} i y = x at hy
  cases i with
  | none =>
    change punctured.{u} at y
    refine ⟨WalkingPair.left, puncture y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun f : punctured ⟶ doubled => f y)
      (colimit.w doubleDiagram.{u} WalkingSpan.Hom.fst)).trans hy
  | some i =>
    cases i
    · exact ⟨WalkingPair.left, y, hy⟩
    · exact ⟨WalkingPair.right, y, hy⟩

private def doubleOpenCover : doubled.{u}.OpenCover :=
  Scheme.Cover.mkOfCovers WalkingPair (fun _ ↦ line) chart chart_covers
    (fun i ↦ inferInstanceAs (IsOpenImmersion (chart i)))

private def doubleEtaleCover : doubled.{u}.Cover Scheme.etalePrecoverage :=
  Scheme.Cover.mkOfCovers WalkingPair (fun _ ↦ line) chart chart_covers
    (fun i ↦ by
      have : IsOpenImmersion (chart.{u} i) := inferInstance
      infer_instance)

private lemma doublePullback :
    IsPullback puncture.{u} puncture (chart WalkingPair.left) (chart WalkingPair.right) := by
  apply IsOpenImmersion.isPullback
  · exact puncture_chart.symm
  · ext y
    constructor
    · rintro ⟨x, hx⟩
      have h : chart WalkingPair.left x = chart WalkingPair.right y := hx
      obtain ⟨i, fi, fj, z, hi, hj⟩ :=
        (Scheme.IsLocallyDirected.ι_eq_ι_iff doubleDiagram.{u}
          (i := WalkingSpan.left) (j := WalkingSpan.right)).mp h
      cases i with
      | none =>
        obtain ⟨⟩ := fi
        obtain ⟨⟩ := fj
        exact ⟨z, hj⟩
      | some i =>
        cases i
        · change WidePushoutShape.Hom (.some .left : WalkingSpan) (.some .right) at fj
          nomatch fj
        · change WidePushoutShape.Hom (.some .right : WalkingSpan) (.some .left) at fi
          nomatch fi
    · rintro ⟨z, rfl⟩
      exact ⟨puncture z, by simp only [← Scheme.Hom.comp_apply, puncture_chart]⟩

private def lineStructure : line.{u} ⟶ Spec (CommRingCat.of k.{u}) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private def doubleStructure : doubled.{u} ⟶ Spec (CommRingCat.of k.{u}) :=
  pushout.desc lineStructure lineStructure rfl

private abbrev terminalOver : Over doubled.{u} := Over.mk (𝟙 doubled.{u})
private abbrev chartOver (i : WalkingPair) : Over doubled.{u} := Over.mk (chart.{u} i)
private abbrev overlapOver : Over doubled.{u} := Over.mk (puncture.{u} ≫ chart WalkingPair.left)

private def chartArrow (i : WalkingPair) : chartOver.{u} i ⟶ terminalOver.{u} :=
  Over.homMk (chart i) (by simp)

private def overlapArrow (i : WalkingPair) : overlapOver.{u} ⟶ chartOver.{u} i :=
  Over.homMk puncture (by cases i; exacts [rfl, puncture_chart.symm])

private def doubleSquare : Square (Over doubled.{u}) :=
  ⟨overlapArrow .left, overlapArrow .right, chartArrow .left, chartArrow .right,
    Over.OverMorphism.ext puncture_chart⟩

private lemma doubleSquare_isPullback : doubleSquare.{u}.IsPullback := by
  apply IsPullback.of_map (F := Over.forget _) doubleSquare.fac
  exact doublePullback

private instance (i : WalkingPair) : Mono (chartArrow.{u} i) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (chart i)))

private lemma doubleSquare_cover :
    Sieve.ofTwoArrows doubleSquare.{u}.f₂₄ doubleSquare.f₃₄ ∈
      FppfSite doubled doubleSquare.X₄ := by
  rw [GrothendieckTopology.mem_over_iff]
  let U : doubled.{u}.Cover Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers WalkingPair (fun _ ↦ line) chart chart_covers (fun i ↦ by
      have : IsOpenImmersion (chart i) := inferInstance
      exact ⟨inferInstanceAs (Flat (chart i)), inferInstanceAs (LocallyOfFinitePresentation (chart i))⟩)
  change (Sieve.overEquiv terminalOver (Sieve.ofTwoArrows (chartArrow .left) (chartArrow .right))) ∈
    Scheme.fppfTopology doubled
  apply Scheme.fppfTopology.superset_covering _ (Precoverage.generate_mem_toGrothendieck U.mem₀)
  rw [Sieve.giGenerate.gc.le_iff_le]
  rw [Presieve.ofArrows_le_iff]
  intro i
  apply (Sieve.overEquiv_iff _ _).2
  change Sieve.ofTwoArrows (chartArrow .left) (chartArrow .right) (chartArrow i)
  cases i
  · exact Sieve.ofArrows_mk _ _ WalkingPair.left
  · exact Sieve.ofArrows_mk _ _ WalkingPair.right

private instance : IsLocallyNoetherian (doubled.{u}) :=
  (isLocallyNoetherian_iff_openCover doubleOpenCover).2 (fun _ ↦ inferInstanceAs
    (IsLocallyNoetherian line.{u}))

private instance : IsReduced (doubled.{u}) := by
  letI (i : doubleOpenCover.{u}.I₀) : IsReduced (doubleOpenCover.X i) :=
    inferInstanceAs (IsReduced line.{u})
  exact IsReduced.of_openCover _ doubleOpenCover

private abbrev flatProperty : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Flat.{u}
private abbrev lfpProperty : MorphismProperty Scheme.{u} := @AlgebraicGeometry.LocallyOfFinitePresentation.{u}
private abbrev fppfProperty : MorphismProperty Scheme.{u} := flatProperty.{u} ⊓ lfpProperty.{u}

private instance : fppfProperty.{u}.IsMultiplicative where
  id_mem X := ⟨inferInstanceAs (Flat (𝟙 X)), inferInstanceAs (LocallyOfFinitePresentation (𝟙 X))⟩
  comp_mem f g hf hg := by
    letI : Flat f := hf.1
    letI : Flat g := hg.1
    letI : LocallyOfFinitePresentation f := hf.2
    letI : LocallyOfFinitePresentation g := hg.2
    exact ⟨inferInstanceAs (Flat (f ≫ g)), inferInstanceAs (LocallyOfFinitePresentation (f ≫ g))⟩

private instance : fppfProperty.{u}.IsStableUnderBaseChange :=
  inferInstanceAs (MorphismProperty.IsStableUnderBaseChange (flatProperty.{u} ⊓ lfpProperty.{u}))

private lemma finiteAffineRefinement {X : Scheme.{u}} (Y : Over X) [IsAffine Y.left]
    (R : Sieve Y) (hR : R ∈ FppfSite X Y) :
    ∃ (V : Scheme.AffineCover.{u} (fppfProperty.{u}) Y.left),
      Finite V.I₀ ∧ ∀ j, R (Over.homMk (V.f j) rfl :
        Over.mk (V.f j ≫ Y.hom) ⟶ Y) := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨U, hUR⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    (P := fppfProperty.{u}) hR
  have hqc : QuasiCompactCover U.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap (fun j ↦ by
      have h : Flat (U.f j) ∧ LocallyOfFinitePresentation (U.f j) := U.map_prop j
      have := h.1
      have := h.2
      exact (U.f j).isOpenMap)
  obtain ⟨V, f, hfinite, _⟩ := QuasiCompactCover.exists_hom U
  refine ⟨V, hfinite, fun j ↦ ?_⟩
  apply (Sieve.overEquiv_iff _ _).1
  change (Sieve.overEquiv Y R) (V.cover.f j)
  rw [← f.w₀ j]
  exact (Sieve.overEquiv Y R).downward_closed (hUR _ _ (Presieve.ofArrows.mk (f.s₀ j))) _

private lemma cover_over {X : Scheme.{u}} (Y : Over X)
    (U : Y.left.Cover Scheme.fppfPrecoverage) :
    Sieve.ofArrows (fun j ↦ Over.mk (U.f j ≫ Y.hom))
      (fun j ↦ (Over.homMk (U.f j) rfl : Over.mk (U.f j ≫ Y.hom) ⟶ Y)) ∈
      FppfSite X Y := by
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.fppfTopology.superset_covering _ (Precoverage.generate_mem_toGrothendieck U.mem₀)
  rw [Sieve.giGenerate.gc.le_iff_le, Presieve.ofArrows_le_iff]
  intro j
  exact (Sieve.overEquiv_iff _ _).2 (Sieve.ofArrows_mk _ _ j)

private abbrev values {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u + 1}) :=
  F.obj ⋙ forget Ab.{u + 1}

private lemma values_sheafFor {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u + 1})
    {Y : Over X} {R : Presieve Y} (h : Sieve.generate R ∈ FppfSite X Y) :
    R.IsSheafFor (values F) :=
  ((isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab.{u + 1})).1 F.property)).isSheafFor _ h

private lemma empty_sections {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u + 1})
    (Y : Over X) [IsEmpty Y.left] (x y : F.obj.obj (op Y)) : x = y := by
  let U : Scheme.Cover.{u} Scheme.fppfPrecoverage Y.left :=
    Scheme.Cover.mkOfCovers PEmpty.{u+1} (fun i ↦ i.elim) (fun i ↦ i.elim)
      (fun t ↦ isEmptyElim t) (fun i ↦ i.elim)
  exact (values_sheafFor F (cover_over Y U)).isSeparatedFor.ext
    (fun _ _ ⟨i⟩ ↦ i.elim)

private lemma affine_local_lift {X : Scheme.{u}} {I Q : Sheaf (FppfSite X) Ab.{u + 1}}
    (q : I ⟶ Q) [Epi q] (Y : Over X) [IsAffine Y.left] (s : Q.obj.obj (op Y)) :
    ∃ (W : Over X) (_ : IsAffine W.left) (p : W ⟶ Y)
      (_ : Flat p.left) (_ : Surjective p.left) (_ : LocallyOfFinitePresentation p.left),
      ∃ t : I.obj.obj (op W), q.hom.app (op W) t = Q.obj.map p.op s := by
  have hR := ((Sheaf.isLocallySurjective_iff_epi' Ab q).2 inferInstance).imageSieve_mem s
  obtain ⟨V, hfinite, hV⟩ := finiteAffineRefinement Y _ hR
  let U : Scheme.Cover.{u} (Scheme.precoverage fppfProperty) Y.left := V.cover
  letI : Finite U.I₀ := hfinite
  let f : (∐ U.X) ⟶ Y.left := Sigma.desc U.f
  let W := Over.mk (f ≫ Y.hom)
  let p : W ⟶ Y := Over.homMk f rfl
  have hcomp (j : U.I₀) : Sigma.ι U.X j ≫ f = U.f j := Sigma.ι_desc _ _
  letI (j : U.I₀) : IsAffine (U.X j) := by
    change IsAffine (Spec (V.X j))
    infer_instance
  letI (j : U.I₀) : Flat (U.f j) := (U.map_prop j).1
  letI (j : U.I₀) : LocallyOfFinitePresentation (U.f j) := (U.map_prop j).2
  have hf : Flat f := inferInstanceAs (Flat (Sigma.desc U.f))
  have hlfp : LocallyOfFinitePresentation f :=
    IsZariskiLocalAtSource.sigmaDesc (P := lfpProperty.{u}) (fun j ↦ show LocallyOfFinitePresentation (U.f j) from inferInstance)
  have hfs : Surjective f := ⟨fun y ↦ by
    obtain ⟨j, z, rfl⟩ := U.exists_eq y
    exact ⟨Sigma.ι U.X j z, by simp [← Scheme.Hom.comp_apply, hcomp]⟩⟩
  have hAff : IsAffine (∐ U.X) := inferInstance
  refine ⟨W, hAff, p, hf, hfs, hlfp, ?_⟩
  let Z (j : U.I₀) := Over.mk (U.f j ≫ Y.hom)
  let inc (j : U.I₀) : Z j ⟶ W := Over.homMk (Sigma.ι U.X j) (by
    change Sigma.ι U.X j ≫ (f ≫ Y.hom) = U.f j ≫ Y.hom
    rw [← Category.assoc, hcomp])
  have hp (j : U.I₀) : inc j ≫ p = Over.homMk (U.f j) rfl :=
    Over.OverMorphism.ext (hcomp j)
  let openCov := sigmaOpenCover U.X
  have hi : Sieve.ofArrows Z inc ∈ FppfSite X W := by
    let A : W.left.Cover Scheme.fppfPrecoverage :=
      Scheme.Cover.mkOfCovers U.I₀ U.X (Sigma.ι U.X) (fun x ↦ openCov.exists_eq x)
        (fun i ↦ ⟨inferInstanceAs (Flat (Sigma.ι U.X i)),
          inferInstanceAs (LocallyOfFinitePresentation (Sigma.ι U.X i))⟩)
    apply (FppfSite X).superset_covering _ (cover_over W A)
    rw [Sieve.giGenerate.gc.le_iff_le, Presieve.ofArrows_le_iff]
    intro j
    change U.I₀ at j
    -- Use the cover with the evident structure maps to the base.
    let e : Over.mk (A.f j ≫ W.hom) ⟶ Z j :=
      Over.homMk (𝟙 _) (by
        change 𝟙 (U.X j) ≫ (U.f j ≫ Y.hom) = Sigma.ι U.X j ≫ (f ≫ Y.hom)
        rw [Category.id_comp, ← Category.assoc, hcomp])
    have he := (Sieve.ofArrows Z inc).downward_closed (Sieve.ofArrows_mk _ _ j) e
    convert he using 1
    apply Over.OverMorphism.ext
    change Sigma.ι U.X j = 𝟙 (U.X j) ≫ Sigma.ι U.X j
    exact (Category.id_comp _).symm
  choose t ht using hV
  have compat : Presieve.Arrows.Compatible (values I) inc t := by
    intro i j B a b hab
    by_cases hij : i = j
    · subst j
      have hm : Mono (inc i) := (Over.forget X).mono_of_mono_map
        (inferInstanceAs (Mono (Sigma.ι U.X i)))
      obtain rfl := (cancel_mono (inc i)).1 hab
      rfl
    · have hleft : a.left ≫ Sigma.ι U.X i = b.left ≫ Sigma.ι U.X j :=
        congrArg (fun m : B ⟶ W ↦ m.left) hab
      have : IsEmpty B.left := isEmpty_of_commSq_sigmaι_of_ne ⟨hleft⟩ hij
      exact empty_sections I B _ _
  obtain ⟨v, hv, _⟩ := (Presieve.isSheafFor_arrows_iff (values I) inc).1
    (values_sheafFor I hi) t compat
  refine ⟨v, ?_⟩
  have hinj := ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompabible (values Q) inc).1
    (values_sheafFor Q hi)).injective
  apply hinj
  apply Subtype.ext
  funext j
  change Q.obj.map (inc j).op (q.hom.app (op W) v) =
    Q.obj.map (inc j).op (Q.obj.map p.op s)
  rw [← ConcreteCategory.comp_apply, ← q.hom.naturality, ConcreteCategory.comp_apply]
  change q.hom.app (op (Z j)) ((values I).map (inc j).op v) = _
  rw [hv j, ← ConcreteCategory.comp_apply, ← Q.obj.map_comp, ← op_comp, hp j]
  exact ht j

private abbrev res {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u+1}) {U V : Over X}
    (f : U ⟶ V) := F.obj.map f.op

private lemma res_comp {X : Scheme.{u}} (F : Sheaf (FppfSite X) Ab.{u+1})
    {U V W : Over X} (f : U ⟶ V) (g : V ⟶ W) (x : F.obj.obj (op W)) :
    res F f (res F g x) = res F (f ≫ g) x := by
  change F.obj.map f.op (F.obj.map g.op x) = F.obj.map (f ≫ g).op x
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

private lemma res_naturality {X : Scheme.{u}} {F G : Sheaf (FppfSite X) Ab.{u+1}}
    (m : F ⟶ G) {U V : Over X} (f : U ⟶ V) (x : F.obj.obj (op V)) :
    m.hom.app (op U) (res F f x) = res G f (m.hom.app (op V) x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (m.hom.naturality f.op)) x

private lemma freeHomEquiv_zero {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U : Over X} {F : Sheaf J Ab.{u + 1}} :
    (freeHomEquiv (0 : (freeRepresentable J).obj U ⟶ F)) = 0 := by
  have h := freeHomEquiv_postcomp (𝟙 ((freeRepresentable J).obj U)) (0 : _ ⟶ F)
  simpa using h

private lemma mono_app_injective {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {F G : Sheaf J Ab.{u+1}} (m : F ⟶ G) [Mono m] (U : Over X) :
    Function.Injective (m.hom.app (op U)) := by
  intro a b h
  have hm : (freeHomEquiv.symm a) ≫ m = (freeHomEquiv.symm b) ≫ m := by
    apply freeHomEquiv.injective
    simpa only [freeHomEquiv_postcomp, Equiv.apply_symm_apply] using h
  exact freeHomEquiv.symm.injective ((cancel_mono _).1 hm)

private lemma cokernel_app_exact {X : Scheme.{u}} {F I : Sheaf (FppfSite X) Ab.{u+1}}
    (m : F ⟶ I) [Mono m] (U : Over X) (d : I.obj.obj (op U))
    (hd : (cokernel.π m).hom.app (op U) d = 0) :
    ∃ z, m.hom.app (op U) z = d := by
  let g : (freeRepresentable (FppfSite X)).obj U ⟶ I := freeHomEquiv.symm d
  have hg : g ≫ cokernel.π m = 0 := by
    apply freeHomEquiv.injective
    simpa only [freeHomEquiv_postcomp, freeHomEquiv_zero, g, Equiv.apply_symm_apply] using hd
  refine ⟨freeHomEquiv (Abelian.monoLift m g hg), ?_⟩
  rw [← freeHomEquiv_postcomp, Abelian.monoLift_comp]
  exact freeHomEquiv.apply_symm_apply d

private def specSections {X : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    ((additiveSections X).obj.obj (op (Over.mk a))) ≃+ A where
  toFun x := (Scheme.ΓSpecIso A).hom x.down
  invFun x := ULift.up ((Scheme.ΓSpecIso A).inv x)
  left_inv x := ULift.ext _ _ (Iso.hom_inv_id_apply _ _)
  right_inv x := Iso.inv_hom_id_apply _ _
  map_add' _ _ := map_add (Scheme.ΓSpecIso A).hom.hom _ _

private lemma specSections_naturality {X : Scheme.{u}} {A B : CommRingCat.{u}}
    {a : Spec A ⟶ X} {b : Spec B ⟶ X}
    (f : A ⟶ B) (h : Spec.map f ≫ a = b)
    (x : (additiveSections X).obj.obj (op (Over.mk a))) :
    specSections b (res (additiveSections X) (Over.homMk (Spec.map f) h) x) =
      f (specSections a x) :=
  congrArg (fun g : Γ(Spec A, ⊤) ⟶ B ↦ g x.down) (Scheme.ΓSpecIso_naturality f)

section
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private abbrev firstTensor : S →ₐ[R] S ⊗[R] S := includeLeft
private abbrev secondTensor : S →ₐ[R] S ⊗[R] S := includeRight
private abbrev faceZero : (S ⊗[R] S) →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight
private abbrev faceOne : (S ⊗[R] S) →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) (secondTensor R S)
private abbrev faceTwo : (S ⊗[R] S) →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) (firstTensor R S)

private lemma cechOne_faces (z : S ⊗[R] S) :
    cechOne R S z = faceZero R S z - faceOne R S z + faceTwo R S z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [cechOne_apply, Algebra.TensorProduct.map_tmul]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

private lemma face_comp_first (x : S) :
    faceOne R S (firstTensor R S x) = faceTwo R S (firstTensor R S x) := by
  simp [Algebra.TensorProduct.map_tmul]

private lemma face_comp_middle (x : S) :
    faceZero R S (firstTensor R S x) = faceTwo R S (secondTensor R S x) := by
  simp [Algebra.TensorProduct.map_tmul]

private lemma face_comp_last (x : S) :
    faceZero R S (secondTensor R S x) = faceOne R S (secondTensor R S x) := by
  simp [Algebra.TensorProduct.map_tmul]

end

private lemma specMap_comp {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Spec.map g ≫ Spec.map f = Spec.map (f ≫ g) := (Spec.map_comp f g).symm

private lemma affine_single_cover_lift {X : Scheme.{u}} {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (a : Spec (CommRingCat.of R) ⟶ X)
    {I : Sheaf (FppfSite X) Ab.{u+1}} (m : additiveSections X ⟶ I) [Mono m]
    (s : (cokernel m).obj.obj (op (Over.mk a))) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let v : Over.mk (p ≫ a) ⟶ Over.mk a := Over.homMk p rfl
    Sieve.generate (Presieve.singleton v) ∈ FppfSite X (Over.mk a) →
    (∃ t : I.obj.obj (op (Over.mk (p ≫ a))),
      (cokernel.π m).hom.app _ t = res (cokernel m) v s) →
    ∃ y : I.obj.obj (op (Over.mk a)), (cokernel.π m).hom.app _ y = s := by
  intro p v hcov hlift
  obtain ⟨t, ht⟩ := hlift
  let G := additiveSections X
  let Q := cokernel m
  let q := cokernel.π m
  let p₀ := Spec.map (CommRingCat.ofHom (firstTensor R S).toRingHom)
  let p₁ := Spec.map (CommRingCat.ofHom (secondTensor R S).toRingHom)
  have hp : IsPullback p₀ p₁ p p :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S S)
  let b := p ≫ a
  let c := p₀ ≫ b
  let V := Over.mk b
  let W := Over.mk c
  let x₀ : W ⟶ V := Over.homMk p₀ rfl
  let x₁ : W ⟶ V := Over.homMk p₁ (by
    change p₁ ≫ p ≫ a = p₀ ≫ p ≫ a
    simp only [← Category.assoc, hp.w])
  have hx : x₀ ≫ v = x₁ ≫ v := Over.OverMorphism.ext hp.w
  have hpOver : IsPullback x₀ x₁ v v := IsPullback.of_map (F := Over.forget X) hx hp
  let d := res I x₁ t - res I x₀ t
  have hd : q.hom.app (op W) d = 0 := by
    dsimp only [d]
    rw [map_sub, res_naturality, res_naturality, ht, res_comp, res_comp, hx, sub_self]
  obtain ⟨z, hz⟩ := cokernel_app_exact m W d hd
  let f₀ := Spec.map (CommRingCat.ofHom (faceZero R S).toRingHom)
  let f₁ := Spec.map (CommRingCat.ofHom (faceOne R S).toRingHom)
  let f₂ := Spec.map (CommRingCat.ofHom (faceTwo R S).toRingHom)
  have h02 : f₀ ≫ p₀ = f₂ ≫ p₁ := by
    rw [specMap_comp, specMap_comp]
    congr 1
  have h01 : f₀ ≫ p₁ = f₁ ≫ p₁ := by
    rw [specMap_comp, specMap_comp]
    congr 1
  have h12 : f₁ ≫ p₀ = f₂ ≫ p₀ := by
    rw [specMap_comp, specMap_comp]
    congr 1
  let e := f₀ ≫ c
  let P := Over.mk e
  let ψ₀ : P ⟶ W := Over.homMk f₀ rfl
  let ψ₁ : P ⟶ W := Over.homMk f₁ (by
    change f₁ ≫ p₀ ≫ b = f₀ ≫ p₀ ≫ b
    have hh : p₀ ≫ b = p₁ ≫ b := by
      change p₀ ≫ p ≫ a = p₁ ≫ p ≫ a
      simp only [← Category.assoc, hp.w]
    calc
      f₁ ≫ p₀ ≫ b = f₂ ≫ p₀ ≫ b := by simpa only [Category.assoc] using congrArg (fun g ↦ g ≫ b) h12
      _ = f₂ ≫ p₁ ≫ b := by rw [hh]
      _ = f₀ ≫ p₀ ≫ b := by simpa only [Category.assoc] using congrArg (fun g ↦ g ≫ b) h02.symm)
  let ψ₂ : P ⟶ W := Over.homMk f₂ (by
    change f₂ ≫ p₀ ≫ b = f₀ ≫ p₀ ≫ b
    have hh : p₀ ≫ b = p₁ ≫ b := by
      change p₀ ≫ p ≫ a = p₁ ≫ p ≫ a
      simp only [← Category.assoc, hp.w]
    calc
      f₂ ≫ p₀ ≫ b = f₁ ≫ p₀ ≫ b := by simpa only [Category.assoc] using congrArg (fun g ↦ g ≫ b) h12.symm
      _ = f₁ ≫ p₁ ≫ b := by rw [hh]
      _ = f₀ ≫ p₁ ≫ b := by simpa only [Category.assoc] using congrArg (fun g ↦ g ≫ b) h01.symm
      _ = f₀ ≫ p₀ ≫ b := by rw [hh])
  have hz' : res G ψ₀ z - res G ψ₁ z + res G ψ₂ z = 0 := by
    apply mono_app_injective m P
    rw [map_zero, map_add, map_sub, res_naturality, res_naturality, res_naturality, hz]
    dsimp only [d]
    simp only [map_sub, res_comp]
    rw [show ψ₀ ≫ x₀ = ψ₂ ≫ x₁ from Over.OverMorphism.ext h02,
      show ψ₀ ≫ x₁ = ψ₁ ≫ x₁ from Over.OverMorphism.ext h01,
      show ψ₁ ≫ x₀ = ψ₂ ≫ x₀ from Over.OverMorphism.ext h12]
    abel
  have hcz : cechOne R S (specSections c z) = 0 := by
    have he := congrArg (specSections e) hz'
    simp only [map_add, map_sub, map_zero, cechOne_faces] at he ⊢
    rw [show specSections e (res G ψ₀ z) = faceZero R S (specSections c z) from
      specSections_naturality _ _ z,
      show specSections e (res G ψ₁ z) = faceOne R S (specSections c z) from
      specSections_naturality _ _ z,
      show specSections e (res G ψ₂ z) = faceTwo R S (specSections c z) from
      specSections_naturality _ _ z] at he
    exact he
  obtain ⟨w, hw⟩ := (cech_exact R S _).1 hcz
  let w' := (specSections b).symm w
  have hw' : res G x₁ w' - res G x₀ w' = z := by
    apply (specSections c).injective
    rw [map_sub, show specSections c (res G x₁ w') = secondTensor R S (specSections b w')
      from specSections_naturality _ _ w',
      show specSections c (res G x₀ w') = firstTensor R S (specSections b w')
      from specSections_naturality _ _ w', show specSections b w' = w from
        (specSections b).apply_symm_apply w]
    exact hw
  let t' := t - m.hom.app (op V) w'
  have hcompat : res I x₀ t' = res I x₁ t' := by
    have h := congrArg (m.hom.app (op W)) hw'
    rw [map_sub, res_naturality, res_naturality, hz] at h
    dsimp only [t']
    dsimp only [d] at h
    rw [map_sub, map_sub]
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    exact (add_comm _ _).trans h
  obtain ⟨y, hy, _⟩ := (Presieve.isSheafFor_singleton (P := values I)).1
    (values_sheafFor I hcov) t' (by
      intro Z g₀ g₁ hg
      obtain ⟨f, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hpOver.isLimit _ _ hg
      change res I (f ≫ x₀) t' = res I (f ≫ x₁) t'
      calc
        _ = res I f (res I x₀ t') := (res_comp I f x₀ t').symm
        _ = res I f (res I x₁ t') := congrArg (fun y ↦ res I f y) hcompat
        _ = _ := res_comp I f x₁ t')
  refine ⟨y, ?_⟩
  apply (Presieve.isSeparatedFor_singleton (P := values Q)).1
    (values_sheafFor Q hcov).isSeparatedFor
  change res Q v (q.hom.app _ y) = _
  rw [← res_naturality]
  change q.hom.app _ ((values I).map v.op y) = _
  rw [hy]
  dsimp only [t']
  rw [map_sub]
  change q.hom.app (op V) t - _ = res Q v s
  rw [ht]
  have hzq : q.hom.app (op V) (m.hom.app (op V) w') = 0 := by
    rw [← ConcreteCategory.comp_apply]
    change (m ≫ q).hom.app _ _ = _
    change (m ≫ cokernel.π m).hom.app _ _ = _
    rw [cokernel.condition]
    rfl
  rw [hzq, sub_zero]

private lemma singleton_over {X Y Z : Scheme.{u}} (a : Y ⟶ X) (f : Z ⟶ Y)
    [Flat f] [Surjective f] [LocallyOfFinitePresentation f] :
    Sieve.generate (Presieve.singleton
      (Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a)) ∈ FppfSite X (Over.mk a) := by
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.fppfTopology.superset_covering _
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage f))
  rw [Sieve.giGenerate.gc.le_iff_le]
  rintro _ _ ⟨⟩
  exact (Sieve.overEquiv_iff _ _).2 (Sieve.le_generate _ _ _ (Presieve.singleton_self _))

private lemma affine_spec_lift {X : Scheme.{u}} {R : CommRingCat.{u}} (a : Spec R ⟶ X)
    {I : Sheaf (FppfSite X) Ab.{u+1}} (m : additiveSections X ⟶ I) [Mono m]
    (s : (cokernel m).obj.obj (op (Over.mk a))) :
    ∃ y : I.obj.obj (op (Over.mk a)), (cokernel.π m).hom.app _ y = s := by
  letI : IsAffine (Over.mk a).left := inferInstanceAs (IsAffine (Spec R))
  obtain ⟨W, hW, p, hp₁, hp₂, hp₃, t, ht⟩ :=
    affine_local_lift (cokernel.π m) (Over.mk a) s
  let f := W.left.isoSpec.inv ≫ p.left
  obtain ⟨φ, hφ⟩ := Spec.map_surjective f
  have hf₁ : Flat (Spec.map φ) := hφ.symm ▸ inferInstanceAs (Flat (W.left.isoSpec.inv ≫ p.left))
  have hf₂ : Surjective (Spec.map φ) :=
    hφ.symm ▸ inferInstanceAs (Surjective (W.left.isoSpec.inv ≫ p.left))
  have hf₃ : LocallyOfFinitePresentation (Spec.map φ) :=
    hφ.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (W.left.isoSpec.inv ≫ p.left))
  let S := Γ(W.left, ⊤)
  letI : Algebra R S := φ.hom.toAlgebra
  have hff : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.1
    ((flat_and_surjective_SpecMap_iff φ).1 ⟨hf₁, hf₂⟩)
  apply affine_single_cover_lift (S := S) a m s
  · exact singleton_over a (Spec.map φ)
  · let e : Over.mk (Spec.map φ ≫ a) ⟶ W := Over.homMk W.left.isoSpec.inv (by
      rw [hφ]
      change W.left.isoSpec.inv ≫ W.hom = (W.left.isoSpec.inv ≫ p.left) ≫ a
      rw [Category.assoc]
      congr 1
      exact (Over.w p).symm)
    have he : e ≫ p = Over.homMk (Spec.map φ) rfl := Over.OverMorphism.ext hφ.symm
    refine ⟨res I e t, ?_⟩
    calc
      _ = res (cokernel m) e ((cokernel.π m).hom.app (op W) t) :=
        res_naturality (cokernel.π m) e t
      _ = res (cokernel m) e (res (cokernel m) p s) :=
        congrArg (res (cokernel m) e) ht
      _ = _ := (res_comp (cokernel m) e p s).trans (congrArg
        (fun g : Over.mk (Spec.map φ ≫ a) ⟶ Over.mk a ↦ res (cokernel m) g s) he)

private lemma affine_h1_zero {X : Scheme.{u}} {R : CommRingCat.{u}} (a : Spec R ⟶ X)
    (x : Cohomology (additiveSections X) 1 (Over.mk a)) : x = 0 := by
  apply h1_eq_zero_of_injective_lifts
  intro I f
  obtain ⟨y, hy⟩ := affine_spec_lift a I.f (freeHomEquiv f)
  refine ⟨freeHomEquiv.symm y, ?_⟩
  apply freeHomEquiv.injective
  simpa only [freeHomEquiv_postcomp, Equiv.apply_symm_apply] using hy

private lemma square_sheaf_pullback {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    (sq : Square (Over X)) [Mono sq.f₂₄] [Mono sq.f₃₄]
    (h₁ : sq.IsPullback) (h₂ : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (F : Sheaf J (Type (u + 1))) : (sq.op.map F.obj).IsPullback := by
  have restrict_eq {V A B W : Over X} {T : Type (u + 1)}
      (f : V ⟶ A) (g : V ⟶ B) (h : W ⟶ V)
      (a : T ⟶ F.obj.obj (op A)) (b : T ⟶ F.obj.obj (op B))
      (eq : a ≫ F.obj.map f.op = b ≫ F.obj.map g.op) :
      a ≫ F.obj.map (h ≫ f).op = b ≫ F.obj.map (h ≫ g).op := by
    have hf : F.obj.map (h ≫ f).op = F.obj.map f.op ≫ F.obj.map h.op :=
      F.obj.map_comp f.op h.op
    have hg : F.obj.map (h ≫ g).op = F.obj.map g.op ≫ F.obj.map h.op :=
      F.obj.map_comp g.op h.op
    calc
      _ = (a ≫ F.obj.map f.op) ≫ F.obj.map h.op :=
        (congrArg (a ≫ ·) hf).trans (Category.assoc _ _ _).symm
      _ = (b ≫ F.obj.map g.op) ≫ F.obj.map h.op := eq =≫ F.obj.map h.op
      _ = _ := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hg.symm)
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ F.2.amalgamateOfArrows _ h₂
      (fun j ↦ WalkingPair.casesOn j s.fst s.snd)
      (fun W ↦ by
        rintro (_ | _) (_ | _) a b fac
        · obtain rfl : a = b := (cancel_mono sq.f₂₄).1 fac
          rfl
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' h₁.isLimit _ _ fac
          have hs : s.fst ≫ F.obj.map sq.f₁₂.op = s.snd ≫ F.obj.map sq.f₁₃.op :=
            s.condition
          exact restrict_eq sq.f₁₂ sq.f₁₃ φ s.fst s.snd hs
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' h₁.isLimit _ _ fac.symm
          have hs : s.fst ≫ F.obj.map sq.f₁₂.op = s.snd ≫ F.obj.map sq.f₁₃.op :=
            s.condition
          exact restrict_eq sq.f₁₃ sq.f₁₂ φ s.snd s.fst hs.symm
        · obtain rfl : a = b := (cancel_mono sq.f₃₄).1 fac
          rfl)) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
  · apply F.2.hom_ext_ofArrows _ h₂
    rintro (_ | _)
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
      exact hm₁
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
      exact hm₂

private lemma freeMV_isPushout {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    (sq : Square (Over X)) [Mono sq.f₂₄] [Mono sq.f₃₄]
    (hp : sq.IsPullback) (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄) :
    (sq.map (freeRepresentable J)).IsPushout := by
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  intro F
  let G : Sheaf J (Type (u + 1)) := ⟨F.obj ⋙ forget Ab, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).1 F.property⟩
  refine (Square.IsPullback.iff_of_equiv _ (sq.op.map G.obj)
    freeHomEquiv freeHomEquiv freeHomEquiv freeHomEquiv ?_ ?_ ?_ ?_).2
    (square_sheaf_pullback sq hp hc G)
  all_goals
    ext z
    exact freeHomEquiv_precomp _ _

private lemma freeRep_mono {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U V : Over X} (f : U ⟶ V) [Mono f] : Mono ((freeRepresentable J).map f) := by
  change Mono ((presheafToSheaf J Ab.{u + 1}).map (freeRepresentablePresheaf.map f))
  infer_instance

private lemma freeMV_shortExact {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    (sq : Square (Over X)) [Mono sq.f₂₄] [Mono sq.f₃₄]
    (hp : sq.IsPullback) (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄) :
    (ShortComplex.mk (biprod.lift ((freeRepresentable J).map sq.f₁₂)
      (-((freeRepresentable J).map sq.f₁₃)))
      (biprod.desc ((freeRepresentable J).map sq.f₂₄) ((freeRepresentable J).map sq.f₃₄))
      (sq.map (freeRepresentable J)).cokernelCofork.condition).ShortExact := by
  let P := sq.map (freeRepresentable J)
  let S := ShortComplex.mk _ _ P.cokernelCofork.condition
  change S.ShortExact
  have hmono : Mono sq.f₁₃ := hp.mono_f₁₃
  have hmono' : Mono P.f₁₃ := freeRep_mono sq.f₁₃
  have hcomp : Mono (S.f ≫ biprod.snd) := by
    change Mono (biprod.lift P.f₁₂ (-P.f₁₃) ≫ biprod.snd)
    rw [biprod.lift_snd]
    infer_instance
  have hmonoS : Mono S.f := mono_of_mono _ biprod.snd
  have h := S.exact_and_epi_g_iff_g_is_cokernel.2
    ⟨(freeMV_isPushout sq hp hc).isColimitCokernelCofork⟩
  exact { exact := h.1, epi_g := h.2 }

private lemma reduced_etale_over_field {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) [Etale f] : AlgebraicGeometry.IsReduced Y := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ Y.affineCover).2
  intro j
  let V := Y.affineOpenCover
  change AlgebraicGeometry.IsReduced (Spec (V.X j))
  let a : Spec (V.X j) ⟶ Spec (CommRingCat.of K) := V.f j ≫ f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective a
  have ha : Etale a := by
    have : IsOpenImmersion (V.f j) := V.map_prop j
    exact inferInstanceAs (Etale (V.f j ≫ f))
  rw [← hφ] at ha
  have hφ' : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).1 ha
  algebraize [φ.hom]
  have : _root_.IsReduced (V.X j) := Algebra.FormallyUnramified.isReduced_of_field K _
  infer_instance

private lemma geometrically_reduced_etale {Y X : Scheme.{u}} (f : Y ⟶ X) [Etale f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd hp
  have : Etale snd := MorphismProperty.of_isPullback (P := @Etale) hp ‹Etale f›
  exact reduced_etale_over_field snd

private abbrev ep : MorphismProperty Scheme.{u} := @Etale
private abbrev functorE (X : Scheme.{u}) := MorphismProperty.Over.forget ep.{u} ⊤ X
private abbrev smallE (X : Scheme.{u}) := (functorE X).restrictedTopology (EtaleSite X)

private instance flat_functorE (X : Scheme.{u}) : RepresentablyFlat (functorE X) :=
  flat_of_preservesFiniteLimits _

private instance continuous_smallE (X : Scheme.{u}) :
    (functorE X).IsContinuous (smallE X) (EtaleSite X) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ((functorE X).coverPreserving_restrictedTopology (EtaleSite X))

private abbrev restrictE (X : Scheme.{u}) :=
  (functorE X).sheafPushforwardContinuous Ab.{u+1} (smallE X) (EtaleSite X)

private instance left_adjoint_restrictE (X : Scheme.{u}) : (restrictE X).IsLeftAdjoint :=
  ((functorE X).sheafAdjunctionCocontinuous Ab.{u+1} (smallE X) (EtaleSite X)).isLeftAdjoint

private def lanEvaluationIsoColimLarge
    {C : Type v} {D : Type w} {E : Type u} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim := by
  let Dg (G : C ⥤ E) := CostructuredArrow.proj F X ⋙ G
  let c (G : C ⥤ E) : Cocone (Dg G) :=
    (Functor.LeftExtension.mk (F.leftKanExtension G) (F.leftKanExtensionUnit G)).coconeAt X
  let hc (G : C ⥤ E) : IsColimit (c G) :=
    F.isPointwiseLeftKanExtensionLeftKanExtensionUnit G X
  let e (G : C ⥤ E) : (F.lan.obj G).obj X ≅ colimit (Dg G) :=
    (hc G).coconePointUniqueUpToIso (colimit.isColimit (Dg G))
  refine NatIso.ofComponents e (fun {G₁ G₂} φ ↦ ?_)
  change (F.lan.map φ).app X ≫ (e G₂).hom =
    (e G₁).hom ≫ colimMap (Functor.whiskerLeft (CostructuredArrow.proj F X) φ)
  apply (hc G₁).hom_ext
  intro T
  let eta (G : C ⥤ E) : G.obj T.left ⟶ (F.lan.obj G).obj (F.obj T.left) :=
    (F.leftKanExtensionUnit G).app T.left
  let incl (G : C ⥤ E) : G.obj T.left ⟶ (F.lan.obj G).obj X :=
    eta G ≫ (F.lan.obj G).map T.hom
  change incl G₁ ≫ ((F.lan.map φ).app X ≫ (e G₂).hom) =
    incl G₁ ≫ ((e G₁).hom ≫ colimMap (Functor.whiskerLeft (CostructuredArrow.proj F X) φ))
  have fac (G : C ⥤ E) : incl G ≫ (e G).hom = colimit.ι (Dg G) T :=
    (hc G).comp_coconePointUniqueUpToIso_hom (colimit.isColimit (Dg G)) T
  have natural : incl G₁ ≫ (F.lan.map φ).app X = φ.app T.left ≫ incl G₂ := by
    have h := (congr_app (F.lanUnit.naturality φ) T.left).symm
    change eta G₁ ≫ (F.lan.map φ).app (F.obj T.left) = φ.app T.left ≫ eta G₂ at h
    change (eta G₁ ≫ (F.lan.obj G₁).map T.hom) ≫ _ =
      _ ≫ (eta G₂ ≫ (F.lan.obj G₂).map T.hom)
    rw [Category.assoc, (F.lan.map φ).naturality, ← Category.assoc, h, Category.assoc]
  rw [← Category.assoc, natural, Category.assoc, fac, ← Category.assoc, fac]
  exact (ι_colimMap (Functor.whiskerLeft (CostructuredArrow.proj F X) φ) T).symm

private instance lan_exact_restrictE (X : Scheme.{u}) :
    PreservesFiniteLimits ((functorE X).op.lan :
      ((ep.{u}.Over ⊤ X)ᵒᵖ ⥤ Ab.{u+1}) ⥤ ((Over X)ᵒᵖ ⥤ Ab.{u+1})) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro K
  have : IsFiltered (CostructuredArrow (functorE X).op K) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (functorE X) K.unop)
  let e : CostructuredArrow (functorE X).op K ≌
      AsSmall.{u+1,u,u+1} (CostructuredArrow (functorE X).op K) := AsSmall.equiv
  have : IsFiltered (AsSmall.{u+1,u,u+1} (CostructuredArrow (functorE X).op K)) :=
    IsFiltered.of_equivalence e
  have : PreservesColimitsOfShape (CostructuredArrow (functorE X).op K) (forget Ab.{u+1}) :=
    preservesColimitsOfShape_of_equiv e.symm _
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimLarge (functorE X).op K).symm

private instance injective_restrictE (X : Scheme.{u}) :
    (restrictE X).PreservesInjectiveObjects := by
  let L := (functorE X).sheafPullback Ab.{u+1} (smallE X) (EtaleSite X)
  have : PreservesFiniteLimits L := by
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((functorE X).sheafAdjunctionContinuous Ab.{u+1} (smallE X) (EtaleSite X))

private lemma positive_two_of_small_zero {X : Scheme.{u}} (U : ep.{u}.Over ⊤ X)
    (F : Sheaf (EtaleSite X) Ab.{u+1}) (hF : IsZero ((restrictE X).obj F))
    (a : Cohomology F 2 ((functorE X).obj U)) : a = 0 := by
  let R := restrictE X
  let A := (freeRepresentable (EtaleSite X)).obj ((functorE X).obj U)
  let I : InjectivePresentation F := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have hh := hs.map_of_exact R
  letI hm : Mono ((S.map R).g) := hh.exact.mono_g (hF.eq_of_src _ _)
  letI he : Epi ((S.map R).g) := hh.epi_g
  letI hi : IsIso ((S.map R).g) := isIso_of_mono_of_epi _
  letI hQ : Injective (R.obj S.X₃) :=
    Injective.of_iso (@asIso _ _ _ _ ((S.map R).g) hi) (R.injective_obj I.J)
  have h1 (x : Ext.{u+1} A S.X₃ 1) : x = 0 := by
    apply h1_eq_zero_of_injective_lifts
    intro J f
    let T := ShortComplex.mk _ _ (cokernel.condition J.f)
    have ht : T.ShortExact := { exact := ShortComplex.exact_cokernel J.f }
    letI : Injective (T.map R).X₁ := hQ
    let hsplit := (ht.map_of_exact R).splittingOfInjective
    let s := freeHomEquiv f
    let v : J.J.obj.obj (op ((functorE X).obj U)) := hsplit.s.hom.app (op U) s
    let e : (A ⟶ J.J) ≃ J.J.obj.obj (op ((functorE X).obj U)) := freeHomEquiv
    refine ⟨e.symm v, ?_⟩
    apply freeHomEquiv.injective
    rw [freeHomEquiv_postcomp]
    change (cokernel.π J.f).hom.app (op ((functorE X).obj U)) (e (e.symm v)) = s
    rw [e.apply_symm_apply]
    have hh' := congrArg (fun g : (T.map R).X₃ ⟶ (T.map R).X₃ ↦
      g.hom.app (op U) s) hsplit.s_g
    exact hh'
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ A hs a
    (Ext.eq_zero_of_injective _) (by decide : 1 + 1 = 2)
  rw [← hx, h1 x, Ext.zero_comp]

private lemma restrictE_frobenius_zero {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    [IsLocallyNoetherian X] (base : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) :
    IsZero ((restrictE X).obj ((etaleDirectImage X).obj (frobeniusSequence base).X₁)) := by
  let F := (frobeniusSequence base).X₁
  let m := (frobeniusSequence base).f
  have : Mono m := by
    change Mono (kernel.ι (squaring base))
    infer_instance
  apply (IsZero.iff_id_eq_zero _).2
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change x = (0 : F.obj.obj (op ((functorE X).obj U.unop)))
  apply mono_app_injective m
  set V := (functorE X).obj U.unop
  have hEt : Etale V.hom := U.unop.prop
  have hGR : GeometricallyReduced V.hom := geometrically_reduced_etale V.hom
  have hred : AlgebraicGeometry.IsReduced V.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian V.hom
  rw [map_zero]
  let y := m.hom.app (op V) x
  have h := congrArg (fun g : F ⟶ additiveSections X ↦ g.hom.app (op V) x)
    (frobeniusSequence base).zero
  let z : Γ(V.left, ⊤) := y.down
  change (ULift.up (z ^ 2) : ULift.{u+1} Γ(V.left, ⊤)) = ULift.up 0 at h
  have hsq : z ^ 2 = 0 := congrArg ULift.down h
  have hz : z = 0 := IsReduced.eq_zero z ⟨2, hsq⟩
  exact ULift.ext _ _ hz

private lemma freeHomEquiv_sub {X : Scheme.{u}} {J : GrothendieckTopology (Over X)}
    {U : Over X} {F : Sheaf J Ab.{u + 1}} (f g : (freeRepresentable J).obj U ⟶ F) :
    freeHomEquiv (f - g) = freeHomEquiv f - freeHomEquiv g := by
  let t := 𝟙 ((freeRepresentable J).obj U)
  have hh (q : (freeRepresentable J).obj U ⟶ F) :
      freeHomEquiv q = q.hom.app (op U) (freeHomEquiv t) := by
    simpa only [t, Category.id_comp] using freeHomEquiv_postcomp t q
  rw [hh (f - g), hh f, hh g]
  rfl

private abbrev gaD := additiveSections doubled.{u}
private abbrev freeD := freeRepresentable (FppfSite doubled.{u})
private abbrev lineRing := CommRingCat.of (Polynomial k.{u})
private abbrev overlapRing := CommRingCat.of (k.{u}[T;T⁻¹])

private abbrev overlapSections :=
  specSections (A := overlapRing.{u}) (puncture ≫ chart .left)

private def poleHom : freeD.{u}.obj overlapOver ⟶ gaD.{u} :=
  freeHomEquiv.symm (overlapSections.symm (T (-1)))

private lemma specSections_square {X : Scheme.{u}} {A : CommRingCat.{u}} (a : Spec A ⟶ X)
    (base : X ⟶ Spec (CommRingCat.of k.{u}))
    (z : (additiveSections X).obj.obj (op (Over.mk a))) :
    specSections a ((squaring base).hom.app (op (Over.mk a)) z) = (specSections a z) ^ 2 := by
  let x : Γ(Spec A, ⊤) := z.down
  let e := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  change e (x ^ 2) = (e x) ^ 2
  exact map_pow e x 2

private lemma overlap_sections_restrict (i : WalkingPair)
    (z : gaD.{u}.obj.obj (op (chartOver i))) :
    overlapSections (res gaD (overlapArrow i) z) =
      Polynomial.toLaurent (specSections (A := lineRing) (chart i) z) := by
  let f : lineRing.{u} ⟶ overlapRing.{u} := CommRingCat.ofHom Polynomial.toLaurent
  have hi : Spec.map f ≫ chart i = puncture ≫ chart .left := by
    cases i
    · rfl
    · exact puncture_chart.symm
  exact @specSections_naturality doubled.{u} lineRing overlapRing (chart i)
    (puncture ≫ chart .left) f hi z

set_option maxHeartbeats 600000 in
private lemma poleHom_obstruction
    (a : freeD.{u}.obj (chartOver .left) ⟶ gaD.{u})
    (b : freeD.{u}.obj (chartOver .right) ⟶ gaD.{u})
    (c : freeD.{u}.obj overlapOver ⟶ gaD.{u}) :
    poleHom.{u} ≠ freeD.map (overlapArrow .left) ≫ a -
      freeD.map (overlapArrow .right) ≫ b + c ≫ squaring doubleStructure := by
  intro eq
  have he := congrArg (fun f : freeD.{u}.obj overlapOver ⟶ gaD.{u} ↦ freeHomEquiv f) eq
  rw [freeHomEquiv_add, freeHomEquiv_sub, freeHomEquiv_precomp, freeHomEquiv_precomp,
    freeHomEquiv_postcomp] at he
  let e : (freeD.{u}.obj overlapOver ⟶ gaD.{u}) ≃
      gaD.{u}.obj.obj (op overlapOver) := freeHomEquiv
  change e (e.symm (overlapSections.symm (T (-1)))) = _ at he
  rw [e.apply_symm_apply] at he
  have hh := congrArg (fun z : gaD.{u}.obj.obj (op overlapOver) ↦ overlapSections z) he
  change overlapSections (overlapSections.symm (T (-1))) =
    overlapSections (res gaD (overlapArrow .left) (freeHomEquiv a) -
      res gaD (overlapArrow .right) (freeHomEquiv b) +
      (squaring doubleStructure).hom.app (op overlapOver) (freeHomEquiv c)) at hh
  rw [AddEquiv.apply_symm_apply, map_add, map_sub, overlap_sections_restrict,
    overlap_sections_restrict, specSections_square, ← map_sub] at hh
  exact laurent_nonextendability _ _ hh

private lemma doubled_boundary :
    ∃ a : Cohomology (frobeniusSequence doubleStructure.{u}).X₁ 2 terminalOver.{u},
      a ≠ 0 ∧ restrictClass (chartArrow .left) a = 0 ∧
        restrictClass (chartArrow .right) a = 0 := by
  let S := frobeniusSequence doubleStructure.{u}
  let F := S.X₁
  letI : Epi (squaring doubleStructure.{u}) := squaring_epi _
  have hs : S.ShortExact := frobeniusSequence_exact _
  letI : Mono doubleSquare.{u}.f₂₄ := inferInstanceAs (Mono (chartArrow .left))
  letI : Mono doubleSquare.{u}.f₃₄ := inferInstanceAs (Mono (chartArrow .right))
  have hmv := freeMV_shortExact (J := FppfSite doubled.{u})
    doubleSquare doubleSquare_isPullback doubleSquare_cover
  have hl (i : WalkingPair) (x : Cohomology F 1 (chartOver.{u} i)) :
      ∃ f : freeD.obj (chartOver i) ⟶ S.X₃,
        (Ext.mk₀ f).comp hs.extClass (zero_add 1) = x := by
    apply boundary_lifts _ S hs
    exact affine_h1_zero (chart i)
  obtain ⟨a, hne, h₀, h₁⟩ := boundary_obstruction
    (freeD.map (overlapArrow .left)) (freeD.map (overlapArrow .right))
    (freeD.map (chartArrow .left)) (freeD.map (chartArrow .right))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg freeD.map doubleSquare.fac)
    S hs poleHom (hl .left) (hl .right) poleHom_obstruction hmv
  exact ⟨a, hne, h₀, h₁⟩

private def doubleEtaleCoverLift : Scheme.Cover.{v} Scheme.etalePrecoverage doubled.{u} :=
  Scheme.Cover.mkOfCovers (ULift.{v} WalkingPair) (fun _ ↦ line) (fun i ↦ chart i.down)
    (fun x ↦ by
      obtain ⟨i, y, hy⟩ := chart_covers x
      exact ⟨⟨i⟩, y, hy⟩)
    (fun i ↦ inferInstanceAs (Etale (chart i.down)))

private lemma doubled_etale_zero
    (b : Cohomology ((etaleDirectImage doubled.{u}).obj (frobeniusSequence doubleStructure).X₁)
      2 terminalOver) : b = 0 := by
  let U : ep.{u}.Over ⊤ doubled.{u} :=
    MorphismProperty.Over.mk _ (𝟙 doubled) (inferInstanceAs (Etale (𝟙 doubled)))
  exact positive_two_of_small_zero U ((etaleDirectImage doubled).obj (frobeniusSequence doubleStructure).X₁)
    (restrictE_frobenius_zero doubleStructure) b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319879.main) := by
  intro H
  have step := H doubled (frobeniusSequence doubleStructure).X₁ 2
  obtain ⟨a, hne, h₀, h₁⟩ := doubled_boundary
  obtain ⟨b, hb⟩ := step a ⟨doubleEtaleCoverLift, by
    rintro ⟨j⟩
    cases j
    · exact h₀
    · exact h₁⟩
  apply hne
  simpa [comparison, doubled_etale_zero b] using hb.symm
