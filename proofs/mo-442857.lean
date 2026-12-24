import OMAStatements.S_mo_442857
import Mathlib

-- Problem: mo-442857
-- Upstream: https://mathoverflow.net/questions/442857
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_442857
open OMA.S_mo_442857 AlgebraicGeometry CategoryTheory Limits TrivSqZeroExt
noncomputable section
abbrev V := ℕ →₀ ℚ
abbrev A := TrivSqZeroExt ℚ V

lemma trivialM (M : ModuleCat A) (h : CoherentModule A M) : Subsingleton M := by
  classical
  by_contra hn
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  have ex : ∃ y : M, y ≠ 0 ∧ ∀ v : V, (inr v : A) • y = 0 := by
    by_cases hh : ∀ v : V, (inr v : A) • x = 0
    · exact ⟨x,hx,hh⟩
    push Not at hh
    obtain ⟨v,hv⟩ := hh
    exact ⟨_,hv,fun w => by rw [← mul_smul, inr_mul_inr, zero_smul]⟩
  obtain ⟨y,hy,hy'⟩ := ex
  let f : (Fin 1 → A) →ₗ[A] M := (LinearMap.id.smulRight y).comp (LinearMap.proj 0)
  obtain ⟨s,hs⟩ := h.2 1 f
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (s.biUnion fun z => (z 0).snd.support)
  let z : Fin 1 → A := fun _ => inr (Finsupp.single n 1)
  have hz : z ∈ Submodule.span A (s : Set (Fin 1 → A)) := by
    rw [hs]
    exact LinearMap.mem_ker.mpr (hy' _)
  have key : (z 0).fst = 0 ∧ (z 0).snd n = 0 := by
    clear_value z
    induction hz using Submodule.span_induction with
    | mem w hw =>
      have hw' := Submodule.subset_span (R := A) hw
      rw [hs] at hw'
      have hzero : w 0 • y = 0 := LinearMap.mem_ker.mp hw'
      constructor
      · by_contra he
        have hu : IsUnit (w 0) := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr he)
        exact hy (hu.smul_left_cancel.mp (hzero.trans (smul_zero _).symm))
      · by_contra he
        exact hn (Finset.mem_biUnion.mpr ⟨w,hw,Finsupp.mem_support_iff.mpr he⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [ha.1,ha.2,hb.1,hb.2]
    | smul a b _ hb => simp [smul_eq_mul,snd_mul,hb.1,hb.2]
  have bad := key.2
  simp [z] at bad

lemma zeroModule {R : CommRingCat.{0}} (M : ModuleCat R) [Subsingleton M] :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext
  exact Subsingleton.elim _ _

open ZeroObject
lemma hasObj (X : Scheme.{0}) : Nonempty (Coh X) := by
  refine ⟨⟨0, ?_⟩⟩
  intro R j _
  let M := ModuleCat.of R PUnit
  refine ⟨M, ⟨inferInstance, ?_⟩, ?_⟩
  · intro n f
    have hf : f = 0 := by ext
    rw [hf, LinearMap.ker_zero]
    exact Module.Finite.fg_top
  · exact ⟨((tilde.functor R).map_isZero (zeroModule M)).iso
      ((Scheme.Modules.restrictFunctor j).map_isZero (isZero_zero _))⟩

lemma allZero (R : CommRingCat.{0})
    (h : ∀ M : ModuleCat R, CoherentModule R M → Subsingleton M)
    (F : Coh (Spec R)) : IsZero F := by
  obtain ⟨M,hM,⟨e⟩⟩ := F.property R (𝟙 _)
  have := h M hM
  have hz : IsZero F.obj := ((tilde.functor R).map_isZero (zeroModule M)).of_iso
    ((Scheme.Modules.restrictFunctorId.app F.obj).symm ≪≫ e.symm)
  exact ⟨fun Y => ⟨⟨⟨0⟩, fun f => by apply ObjectProperty.hom_ext; apply hz.eq_of_src⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => by apply ObjectProperty.hom_ext; apply hz.eq_of_tgt⟩⟩⟩

section
variable {C : Type*} [Category* C] [Preadditive C]

abbrev ab (c : C) (h : ∀ X : C, IsZero X) : Abelian C := by
  have eq {X Y : C} (f g : X ⟶ Y) := (h X).eq_of_src f g
  have : HasFiniteLimits C := by
    constructor
    intro J _ _
    constructor
    intro F
    exact ⟨⟨⟨⟨c,0⟩, { lift := fun _ => 0, fac := fun _ _ => eq _ _,
                       uniq := fun _ _ _ => eq _ _ }⟩⟩⟩
  have : HasFiniteColimits C := by
    constructor
    intro J _ _
    constructor
    intro F
    exact ⟨⟨⟨⟨c,0⟩, { desc := fun _ => 0, fac := fun _ _ => eq _ _,
                       uniq := fun _ _ _ => eq _ _ }⟩⟩⟩
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso f :=
    fun f => ⟨⟨0, eq _ _, eq _ _⟩⟩
  apply Abelian.ofCoimageImageComparisonIsIso
end

open DerivedCategory
lemma dz {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (h : ∀ X : C, IsZero X) (X : DerivedCategory.Bounded C) : IsZero X := by
  let F := Q (C := C)
  have hz : IsZero (F.obj (F.objPreimage X.obj)) := by
    apply F.map_isZero
    rw [IsZero.iff_id_eq_zero]
    ext i
    apply (h _).eq_of_src
  have hz' := hz.of_iso (F.objObjPreimageIso X.obj).symm
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply hz'.eq_of_src

open Pretriangulated
lemma equivZero {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (h : ∀ X : C, IsZero X) (k : ∀ Y : D, IsZero Y) :
    ∃ (e : C ≌ D) (s : e.functor.CommShift ℤ),
      letI := s
      e.functor.IsTriangulated := by
  have eq {X Y : D} (f g : X ⟶ Y) := (k X).eq_of_src f g
  let e : C ≌ D := {
    functor := 0
    inverse := 0
    unitIso := NatIso.ofComponents (fun _ => (h _).iso (h _)) (fun _ => (h _).eq_of_src _ _)
    counitIso := NatIso.ofComponents (fun _ => (k _).iso (k _)) (fun _ => eq _ _)
    functor_unitIso_comp := fun _ => eq _ _ }
  let s : e.functor.CommShift ℤ := {
    commShiftIso := fun _ => NatIso.ofComponents (fun _ => (k _).iso (k _)) (fun _ => eq _ _)
    commShiftIso_zero := by ext; apply eq
    commShiftIso_add := by intros; ext; apply eq }
  refine ⟨e,s,?_⟩
  constructor
  intro T _
  apply isomorphic_distinguished _ (contractible_distinguished (0 : D))
  exact Triangle.isoMk _ _ ((k _).iso (k _)) ((k _).iso (k _)) ((k _).iso (k _))
    (eq _ _) (eq _ _) (eq _ _)

lemma de (X Y : Scheme.{0}) (h : ∀ F : Coh X, IsZero F) (k : ∀ F : Coh Y, IsZero F) :
    derivedEquivalent X Y := by
  obtain ⟨x⟩ := hasObj X
  obtain ⟨y⟩ := hasObj Y
  let := ab x h
  let := ab y k
  refine ⟨‹Abelian (Coh X)›, ‹Abelian (Coh Y)›, ?_⟩
  let := HasDerivedCategory.standard (Coh X)
  let := HasDerivedCategory.standard (Coh Y)
  exact equivZero (dz h) (dz k)

end
end OMA.Aux_mo_442857

open OMA.Aux_mo_442857 AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442857.main) := by
  intro H
  let R := CommRingCat.of A
  let S := CommRingCat.of (ZMod 1)
  have hs : ∀ M : ModuleCat S, OMA.S_mo_442857.CoherentModule S M → Subsingleton M := by
    intro M _
    have : Subsingleton S := inferInstanceAs (Subsingleton (ZMod 1))
    exact Module.subsingleton S M
  have he := H _ _ (de _ _ (allZero R trivialM) (allZero S hs))
  have : IsEmpty (Spec S) := inferInstanceAs (IsEmpty (PrimeSpectrum (ZMod 1)))
  have : Nonempty (Spec R) := inferInstanceAs (Nonempty (PrimeSpectrum A))
  exact Order.krullDim_ne_bot_iff.mpr this (he.trans Order.krullDim_eq_bot)
