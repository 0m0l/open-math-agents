import OMAStatements.S_mo_303549

open CategoryTheory CategoryTheory.Limits TopologicalSpace OMA.S_mo_303549
universe u

namespace MoHelper
noncomputable section

abbrev R := ComplexScalars.{u}
abbrev C := Coefficients.{u}

variable {X : TopCat.{u}}

abbrev ΓX (X : TopCat.{u}) := Sheaf.Γ (Opens.grothendieckTopology X) C.{u}

def hZero (A : Set X) (F : X.Sheaf C.{u}) :
    relativeCohomology A F 0 ≅ (ΓX X).obj (relativeCoefficients A F) := by
  letI : (ΓX X).Additive := Functor.additive_of_preserves_binary_products _
  exact (ΓX X).rightDerivedZeroIsoSelf.app _

lemma fullZero (F : X.Sheaf C.{u}) :
    IsZero (relativeCohomology Set.univ F 0) := by
  let i : TopCat.of (Set.univ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : X ⟶ TopCat.of (Set.univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction C.{u} i
  let G := (TopCat.Sheaf.pushforward C.{u} j).obj F
  have e : F ≅ (TopCat.Sheaf.pushforward C.{u} i).obj G := Iso.refl _
  obtain ⟨g, hg⟩ := (adj.homEquiv F G).surjective e.hom
  rw [Adjunction.homEquiv_unit] at hg
  have : Mono (adj.unit.app F) := by
    constructor
    intro Z a b h
    apply (cancel_mono e.hom).mp
    rw [← hg, ← Category.assoc, h, Category.assoc]
  have z : IsZero (relativeCoefficients Set.univ F) :=
    isZero_kernel_of_mono (adj.unit.app F)
  exact ((ΓX X).map_isZero z).of_iso (hZero _ _)

def emptyIso (F : X.Sheaf C.{u}) : relativeCoefficients ∅ F ≅ F := by
  let i : TopCat.of (∅ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction C.{u} i
  have h : adj.unit.app F = 0 := by
    apply (sheafToPresheaf (Opens.grothendieckTopology X) C.{u}).map_injective
    apply NatTrans.ext
    funext U
    apply (((TopCat.Sheaf.pullback C.{u} i).obj F).isTerminalOfEqEmpty
      (U := (Opens.map i).obj U.unop) (by ext x; exact x.property.elim)).hom_ext
  change kernel (adj.unit.app F) ≅ F
  rw [h]
  exact kernelZeroIsoSource

lemma emptyNonzero (x : X) :
    ¬ IsZero (relativeCohomology ∅ (constantComplex X) 0) := by
  classical
  intro h
  let M := ModuleCat.of R.{u} R.{u}
  let F := constantComplex X
  let S := skyscraperSheaf x M
  let adj := constantSheafΓAdj (Opens.grothendieckTopology X) C.{u}
  have z : IsZero ((ΓX X).obj F) :=
    h.of_iso ((hZero ∅ F) ≪≫ (ΓX X).mapIso (emptyIso F)).symm
  have zF : IsZero F := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (adj.homEquiv M F).injective
    exact z.eq_of_tgt _ _
  have e : (ΓX X).obj S ≅ M := by
    refine (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).app S ≪≫ ?_
    change (skyscraperSheaf x M).obj.obj (Opposite.op ⊤) ≅ M
    rw [skyscraperSheaf_obj_obj, if_pos (show x ∈ (⊤ : Opens X) from trivial)]
  have ze : e.inv = 0 := by
    apply (adj.homEquiv M S).symm.injective
    exact zF.eq_of_src _ _
  have zm : IsZero M := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← e.inv_hom_id, ze, zero_comp]
  have : Subsingleton R.{u} := ModuleCat.isZero_iff_subsingleton.mp zm
  exact one_ne_zero (Subsingleton.elim (1 : R.{u}) 0)

lemma quotientZero {M : C.{u}} (P Q : Submodule R.{u} M)
    (hp : P = ⊤) (hq : Q = ⊥)
    (h : IsZero (ModuleCat.of R.{u} (P ⧸ Q.comap P.subtype))) : IsZero M := by
  have hs : Subsingleton (P ⧸ Q.comap P.subtype) :=
    ModuleCat.isZero_iff_subsingleton.mp h
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : M) : x = 0 := by
    let y : P := ⟨x, by simp [hp]⟩
    have hy := (Submodule.Quotient.mk_eq_zero (Q.comap P.subtype) (x := y)).mp
      (Subsingleton.elim _ _)
    change x ∈ Q at hy
    simpa [hq] using hy
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end
end MoHelper

open MoHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303549.main) := by
  intro h
  let X := TopCat.of PUnit.{_+1}
  obtain ⟨E, page, conv⟩ := h X X ∅ Set.univ isClosed_empty isClosed_univ
    (𝟙 X) (by intro x _; trivial)
  obtain ⟨F, _, h₀, h₁, gr⟩ := conv 0
  obtain ⟨e⟩ := page 0 0
  obtain ⟨g⟩ := gr 0 0 rfl
  apply emptyNonzero (X := X) PUnit.unit
  exact quotientZero (F 0) (F 1) h₀ h₁ (((fullZero _).of_iso e).of_iso g.symm)
