import OMAStatements.S_mo_303549

open OMA.S_mo_303549
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace OMA.P_mo_303549

universe u

theorem univ_zero {X : TopCat.{u}} (F : X.Sheaf Coefficients.{u}) :
    IsZero (relativeCoefficients Set.univ F) := by
  let i : TopCat.of (Set.univ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  have htop : hi.functor.obj ⊤ = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨⟨x, trivial⟩, trivial, rfl⟩⟩
  letI : (hi.sheafPullback Coefficients.{u}).Faithful := {
    map_injective {F G} {a b} h := by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      have e := congrArg
        (fun k => k.hom.app (op ((Opens.map i).obj U.unop))) h
      change a.hom.app (op (hi.functor.obj ((Opens.map i).obj U.unop))) =
        b.hom.app (op (hi.functor.obj ((Opens.map i).obj U.unop))) at e
      have eopen : hi.functor.obj ((Opens.map i).obj U.unop) = U.unop := by
        exact (Opens.functor_obj_map_obj hi.isOpenMap U.unop).trans
          (by rw [htop, top_inf_eq])
      have eop : op (hi.functor.obj ((Opens.map i).obj U.unop)) = U :=
        (congrArg op eopen).trans (op_unop U)
      exact (congrArg (fun V => a.hom.app V = b.hom.app V) eop).mp e }
  letI : (TopCat.Sheaf.pullback Coefficients.{u} i).Faithful :=
    Functor.Faithful.of_iso (hi.sheafPullbackIso Coefficients.{u}).symm
  exact isZero_kernel_of_mono
    ((TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i).unit.app F)

noncomputable def emptyCoefficientsIso {X : TopCat.{u}} (F : X.Sheaf Coefficients.{u}) :
    relativeCoefficients ∅ F ≅ F := by
  let i : TopCat.of (∅ : Set X) ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i
  let G := (TopCat.Sheaf.pullback Coefficients.{u} i).obj F
  let K := (TopCat.Sheaf.pushforward Coefficients.{u} i).obj G
  have hG : IsTerminal (K) := by
    refine IsTerminal.isTerminalOfObj (sheafToPresheaf _ _) _ (Functor.isTerminal ?_)
    intro U
    change IsTerminal (G.obj.obj (op ((Opens.map i).obj U.unop)))
    apply G.isTerminalOfEqEmpty
    ext x
    exact x.property.elim
  change kernel (adj.unit.app F) ≅ F
  have hzero : adj.unit.app F = 0 := hG.hom_ext _ _
  rw [hzero]
  exact asIso (kernel.ι (0 : F ⟶ K))

noncomputable def degreeZeroIso {X : TopCat.{u}} (A : Set X)
    (F : X.Sheaf Coefficients.{u}) :
    relativeCohomology A F 0 ≅
      (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}).obj
        (relativeCoefficients A F) := by
  let sections := CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  letI : sections.Additive := Functor.additive_of_preserves_binary_products _
  exact sections.rightDerivedZeroIsoSelf.app _

theorem univH0 {X : TopCat.{u}} (F : X.Sheaf Coefficients.{u}) :
    IsZero (relativeCohomology Set.univ F 0) := by
  let sections := CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  letI : sections.Additive := Functor.additive_of_preserves_binary_products _
  exact (sections.map_isZero (univ_zero F)).of_iso (degreeZeroIso _ F)

noncomputable def pointH0 :
    relativeCohomology ∅ (constantComplex (TopCat.of PUnit.{u+1})) 0 ≅
      ModuleCat.of ComplexScalars.{u} ComplexScalars.{u} := by
  let X : TopCat.{u} := TopCat.of PUnit.{u+1}
  let J := Opens.grothendieckTopology X
  letI : J.IsLocalSite := {
    eq_top_of_mem S hS := by
      let T : Opens X := ⊤_ (Opens X)
      have ht : (PUnit.unit : X) ∈ T :=
        (terminal.from (⊤ : Opens X)).le (show (PUnit.unit : X) ∈ (⊤ : Opens X) from trivial)
      obtain ⟨V, i, hi, hx⟩ := hS PUnit.unit ht
      have hv : V = T := le_antisymm i.le (by
        intro y _
        simpa only [show y = (PUnit.unit : X) from Subsingleton.elim _ _] using hx)
      subst V
      exact Sieve.id_mem_iff_eq_top.mp (by
        rwa [show i = 𝟙 T from Subsingleton.elim _ _] at hi) }
  let sections := CategoryTheory.Sheaf.Γ J Coefficients.{u}
  let adj := constantSheafΓAdj J Coefficients.{u}
  exact degreeZeroIso _ _ ≪≫ sections.mapIso (emptyCoefficientsIso _) ≪≫
    (asIso (adj.unit.app (ModuleCat.of ComplexScalars.{u} ComplexScalars.{u}))).symm

end OMA.P_mo_303549

open OMA.P_mo_303549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303549.main) := by
  intro h
  let X := TopCat.of PUnit
  obtain ⟨E, hpage, hconv⟩ :=
    h X X ∅ Set.univ isClosed_empty isClosed_univ (𝟙 X) (by simp [Set.MapsTo])
  obtain ⟨e⟩ := hpage 0 0
  have hz := (univH0 _).of_iso e
  obtain ⟨F, _, htop, hbot, hgraded⟩ := hconv 0
  obtain ⟨g⟩ := hgraded 0 0 rfl
  have hker : (F 1).comap (F 0).subtype = ⊥ := by
    rw [show F 1 = ⊥ from hbot, Submodule.comap_bot, Submodule.ker_subtype]
  let q := ((F 1).comap (F 0).subtype).quotEquivOfEqBot hker
  let t := (LinearEquiv.ofEq (F 0) ⊤ htop).trans Submodule.topEquiv
  have z := hz.of_iso (g ≪≫ (q.trans t).toModuleIso ≪≫ pointH0).symm
  exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.mp z).allEq 0 1)
