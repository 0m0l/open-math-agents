import OMAStatements.S_mo_406365

namespace MO406365Proof

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory TopologicalSpace
open CategoryTheory.Limits

universe u

private abbrev codisc (A : Type u) : SSet.{u} := nerve (Codiscrete A)

private def simplexVertex {K : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : K.obj d) (k : Fin (d.unop.len + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ d.unop k).op x

private def fromVertices {K : SSet.{u}} {A : Type u}
    (f : K _⦋0⦌ → A) : K ⟶ codisc A where
  app d := ↾fun x => Codiscrete.equivFun.symm (fun k => f (simplexVertex x k))
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Codiscrete.equivFun.injective
    funext k
    change f (simplexVertex (K.map g x) k) =
      f (simplexVertex x (g.unop.toOrderHom k))
    congr 1
    simp only [simplexVertex, ← Functor.map_comp_apply]
    rfl

private theorem fromVertices_app {K : SSet.{u}} {A : Type u}
    (f : K _⦋0⦌ → A) (x : K _⦋0⦌) :
    Codiscrete.equivFun ((fromVertices f).app (op ⦋0⦌) x) 0 = f x := by
  change f (simplexVertex x 0) = f x
  simp [simplexVertex]

private theorem codisc_ext {K : SSet.{u}} {A : Type u}
    {f g : K ⟶ codisc A}
    (h : ∀ x : K _⦋0⦌, Codiscrete.equivFun (f.app (op ⦋0⦌) x) 0 =
      Codiscrete.equivFun (g.app (op ⦋0⦌) x) 0) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Codiscrete.equivFun.injective
  funext k
  have vertex (p : K ⟶ codisc A) :
      Codiscrete.equivFun (p.app d x) k =
        Codiscrete.equivFun (p.app (op ⦋0⦌) (simplexVertex x k)) 0 := by
    change Codiscrete.equivFun
        ((codisc A).map (SimplexCategory.const ⦋0⦌ d.unop k).op (p.app d x)) 0 = _
    rw [← NatTrans.naturality_apply]
    rfl
  rw [vertex f, vertex g]
  exact h _

private theorem extendCodisc {K : SSet.{u}} {A : Type u} (z : A)
    (B : K.Subcomplex) (a : (B : SSet.{u}) ⟶ codisc A) :
    ∃ c : K ⟶ codisc A, B.ι ≫ c = a := by
  classical
  refine ⟨fromVertices (fun x => if h : x ∈ B.obj (op ⦋0⦌) then
    Codiscrete.equivFun (a.app (op ⦋0⦌) ⟨x, h⟩) 0 else z), ?_⟩
  apply codisc_ext
  intro x
  rw [NatTrans.comp_app, types_comp_apply]
  change Codiscrete.equivFun ((fromVertices _).app (op ⦋0⦌) x.1) 0 = _
  rw [fromVertices_app, dif_pos x.2]
  rfl

private theorem codiscKan (A : Type u) : SSet.KanComplex (codisc A) := by
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  let B := SSet.horn.{u} (n + 1) i
  obtain ⟨j, hj⟩ := exists_ne i
  let v : Δ[n] _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let z := Codiscrete.equivFun ((f j hj).app (op ⦋0⦌) v) 0
  obtain ⟨c, hc⟩ := extendCodisc z B (SSet.horn.IsCompatible.desc hf)
  refine ⟨c, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hc]
  exact SSet.horn.IsCompatible.ι_desc hf j hj

open OMA.S_mo_406365

private def codiscFunctor : Type u ⥤ SSet.{u} := Codiscrete.functorToCat ⋙ nerveFunctor

private abbrev space : TopCat.{u} := TopCat.of (ULift.{u} ℝ)
private abbrev Site := Opens space.{u}
private abbrev siteTopology := Opens.grothendieckTopology space.{u}

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private def choiceOpen (n : ℕ) (b : Bool) : Site.{u} :=
  match b with
  | false => ⟨ULift.down ⁻¹' Set.Ioo (-radius n) (radius n), isOpen_Ioo.preimage continuous_uliftDown⟩
  | true => ⟨ULift.down ⁻¹' {(0 : ℝ)}ᶜ, isClosed_singleton.isOpen_compl.preimage continuous_uliftDown⟩

/-- Sections select one of the two covering opens continuously. -/
private def choicePredicate (n : ℕ) : TopCat.LocalPredicate (fun _ : space.{u} => Bool) :=
  (TopCat.continuousLocal space.{u} Bool).and
    { pred := fun f => ∀ x, x.1 ∈ choiceOpen n (f x)
      res := fun g f h x => h ⟨x.1, g.le x.2⟩
      locality := by
        intro U f h x
        obtain ⟨V, hx, g, hg⟩ := h x
        exact hg ⟨x, hx⟩ }

private def choiceSheaf (n : ℕ) : TopCat.Sheaf (Type u) space.{u} :=
  TopCat.subsheafToTypes (choicePredicate n)

private abbrev Sections (n : ℕ) (U : Site.{u}) :=
  (choiceSheaf n).presheaf.obj (op U)

private def choicePresheaf (n : ℕ) : Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  (choiceSheaf n).presheaf ⋙ codiscFunctor

private def onePresheaf : Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  (Functor.const _).obj (codisc PUnit)

private theorem codiscUnit_hom_eq {K : SSet.{u}} (f g : K ⟶ codisc PUnit) : f = g :=
  codisc_ext (fun _ => Subsingleton.elim _ _)

private theorem codiscSheaf {F : Site.{u}ᵒᵖ ⥤ Type u}
    (h : Presheaf.IsSheaf siteTopology.{u} F) :
    DegreewiseSheaf siteTopology.{u} (F ⋙ codiscFunctor) := by
  intro d
  let P := coyoneda.obj (op (ULift.{u} (Fin (d.unop.len + 1)) : Type u))
  have hp : Presheaf.IsSheaf siteTopology.{u} (F ⋙ P) :=
    Presheaf.isSheaf_comp_of_isSheaf siteTopology.{u} F P h
  apply (Presheaf.isSheaf_of_iso_iff (J := siteTopology.{u}) ?_).mpr hp
  refine NatIso.ofComponents (fun U => ?_) ?_
  · exact (Codiscrete.equivFun.trans
      ((Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _)).trans TypeCat.homEquiv.symm)).toIso
  · intro U V g
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem oneSheaf : DegreewiseSheaf siteTopology.{u} onePresheaf := by
  intro d
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro ι U sections _
  refine ⟨Codiscrete.equivFun.symm (fun _ => PUnit.unit), ?_, ?_⟩
  · intro i
    apply Codiscrete.equivFun.injective
    funext k
    exact Subsingleton.elim _ _
  · intro s _
    apply Codiscrete.equivFun.injective
    funext k
    exact Subsingleton.elim _ _

private def choiceToOne (n : ℕ) : choicePresheaf n ⟶ onePresheaf where
  app _ := fromVertices (fun _ => PUnit.unit)
  naturality _ _ _ := codiscUnit_hom_eq _ _

private def coverSieve (n : ℕ) (U : Site.{u}) : Sieve U where
  arrows V _ := Nonempty (Sections n V)
  downward_closed := fun ⟨s⟩ g => ⟨(choiceSheaf n).presheaf.map g.op s⟩

private theorem coverSieve_covers (n : ℕ) (U : Site.{u}) :
    coverSieve n U ∈ siteTopology.{u} U := by
  apply (Opens.mem_grothendieckTopology (T := space.{u})).mpr
  intro x hx
  let label : Bool := if ULift.down x = 0 then false else true
  have hlabel : x ∈ choiceOpen n label := by
    by_cases h : ULift.down x = 0
    · simpa [label, choiceOpen, h] using radius_pos n
    · simp [label, h, choiceOpen]
  refine ⟨choiceOpen n label ⊓ U, homOfLE inf_le_right,
    ⟨⟨fun _ => label, continuous_const, fun y => y.2.1⟩⟩, ⟨hlabel, hx⟩⟩

private theorem choiceToOne_local (n : ℕ) :
    LocalWeakEquivalence siteTopology.{u} (choiceToOne n) := by
  intro U d a b _
  refine ⟨coverSieve n U, coverSieve_covers n U, ?_⟩
  intro V g hg
  obtain ⟨v⟩ := hg
  obtain ⟨c, hc⟩ := extendCodisc v (SSet.boundary d) (a ≫ (choicePresheaf n).map g.op)
  exact ⟨c, fromVertices (fun _ => PUnit.unit), hc,
    codiscUnit_hom_eq _ _, codiscUnit_hom_eq _ _, codiscUnit_hom_eq _ _⟩

/-- A common open neighborhood of zero cannot support sections in all factors. -/
private theorem no_common_sections (V : Site.{u}) (hV : ULift.up (0 : ℝ) ∈ V) :
    ¬ (∀ n, Nonempty (Sections n V)) := by
  intro h
  have hopen := V.isOpen.preimage (continuous_uliftUp : Continuous (ULift.up : ℝ → ULift.{u} ℝ))
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hV)
  let t := b / 2
  have ht : 0 < t := half_pos hb
  have htmem : t ∈ Set.Ioo a b := ⟨ha.trans ht, half_lt_self hb⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  obtain ⟨s⟩ := h n
  let z : V := ⟨ULift.up 0, hV⟩
  let w : V := ⟨ULift.up t, hsub htmem⟩
  have hz : s.1 z = false := by
    cases e : s.1 z
    · rfl
    · have hsz := s.2.2 z
      simp [e, z, choiceOpen] at hsz
  have hw : s.1 w = true := by
    cases e : s.1 w
    · have hsw := s.2.2 w
      rw [e] at hsw
      have htr : t < radius n := hsw.2
      exact (not_lt_of_ge hn.le htr).elim
    · rfl
  have hpre : PreconnectedSpace (Set.Ioo a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hcont : Continuous (fun x : Set.Ioo a b => (⟨ULift.up x.1, hsub x.2⟩ : V)) :=
    (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  have heq := hpre.constant (s.2.1.comp hcont)
    (x := ⟨0, ha, hb⟩) (y := ⟨t, htmem⟩)
  change s.1 z = s.1 w at heq
  rw [hz, hw] at heq
  contradiction

private def X : Discrete (ULift.{u} ℕ) ⥤ Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  Discrete.functor (fun n => choicePresheaf n.down)

private def Y : Discrete (ULift.{u} ℕ) ⥤ Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  Discrete.functor (fun _ : ULift.{u} ℕ => onePresheaf)

private def comparison : X ⟶ Y := Discrete.natTrans (fun n => choiceToOne n.as.down)

private def weightVertex (i : Discrete (ULift.{u} ℕ)) :
    (((bkWeight (Discrete (ULift.{u} ℕ))).obj ⦋0⦌).obj i) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm 0, ComposableArrows.mk₀ (Over.mk (𝟙 i)))

private theorem no_holim_vertex (V : Site.{u}) (hV : ULift.up (0 : ℝ) ∈ V) :
    IsEmpty (((sectionwiseHolim.obj X).obj (op V)) _⦋0⦌) := by
  constructor
  intro v
  apply no_common_sections V hV
  intro n
  let i : Discrete (ULift.{u} ℕ) := Discrete.mk (ULift.up n)
  change (bkWeight (Discrete (ULift.{u} ℕ))).obj ⦋0⦌ ⟶ X.flip.obj (op V) at v
  exact ⟨Codiscrete.equivFun ((v.app i).app (op ⦋0⦌) (weightVertex i)) 0⟩

private def oneHolimVertex (U : Site.{u}) :
    (((sectionwiseHolim.obj Y).obj (op U)) _⦋0⦌) :=
  { app := fun _ => fromVertices (fun _ => PUnit.unit)
    naturality := fun _ _ _ => codiscUnit_hom_eq _ _ }

private def emptyBoundary : IsInitial ((SSet.boundary 0 : SSet.{u})) := by
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- The vertex of the target violates local lifting at the empty boundary. -/
private theorem comparison_holim_not_local :
    ¬ LocalWeakEquivalence siteTopology.{u} (sectionwiseHolim.map comparison) := by
  intro h
  let U : Site.{u} := ⊤
  have hz : ULift.up (0 : ℝ) ∈ U := trivial
  let a : (SSet.boundary 0 : SSet.{u}) ⟶ (sectionwiseHolim.obj X).obj (op U) :=
    emptyBoundary.to _
  let b : (Δ[0] : SSet.{u}) ⟶ (sectionwiseHolim.obj Y).obj (op U) :=
    SSet.yonedaEquiv.symm (oneHolimVertex U)
  obtain ⟨S, hcover, hlift⟩ := h U 0 a b (emptyBoundary.hom_ext _ _)
  obtain ⟨V, g, hg, hV⟩ :=
    (Opens.mem_grothendieckTopology (T := space.{u})).mp hcover (ULift.up 0) hz
  obtain ⟨c, _, _⟩ := hlift g hg
  exact (no_holim_vertex V hV).false (SSet.yonedaEquiv c)

private theorem X_sheaves (i : Discrete (ULift.{u} ℕ)) :
    DegreewiseSheaf siteTopology.{u} (X.obj i) :=
  codiscSheaf (choiceSheaf i.as.down).2

private theorem Y_sheaves (i : Discrete (ULift.{u} ℕ)) :
    DegreewiseSheaf siteTopology.{u} (Y.obj i) :=
  oneSheaf

private theorem X_kan (i : Discrete (ULift.{u} ℕ)) (V : Site.{u}ᵒᵖ) :
    SSet.KanComplex ((X.obj i).obj V) :=
  codiscKan _

private theorem Y_kan (i : Discrete (ULift.{u} ℕ)) (V : Site.{u}ᵒᵖ) :
    SSet.KanComplex ((Y.obj i).obj V) :=
  codiscKan _

private theorem comparison_local (i : Discrete (ULift.{u} ℕ)) :
    LocalWeakEquivalence siteTopology.{u} (comparison.app i) :=
  choiceToOne_local i.as.down

set_option maxHeartbeats 1500000 in
private theorem refutation : ¬ (type_of% @OMA.S_mo_406365.main.{u}) := by
  intro h
  exact comparison_holim_not_local
    (h Site.{u} siteTopology.{u} (Discrete (ULift.{u} ℕ)) X Y comparison
      X_sheaves Y_sheaves X_kan Y_kan comparison_local)

end

end MO406365Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406365.main) :=
  MO406365Proof.refutation
