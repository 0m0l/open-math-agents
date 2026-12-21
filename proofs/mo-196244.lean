import OMAStatements.S_mo_196244

noncomputable section

open CategoryTheory TopologicalSpace Opposite

private abbrev RingSheaf (X : TopCat.{0}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{0}

private def realFunctions (X : TopCat.{0}) : RingSheaf X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj
    ⟨TopCat.presheafToTopCommRing X (TopCommRingCat.of ℝ),
      (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
        (TopCat.sheafToTop (X := X) (TopCat.of ℝ)).property⟩

private def pushedFunctions {X Y : TopCat.{0}} (i : Y ⟶ X) : RingSheaf X :=
  (TopCat.Sheaf.pushforward RingCat i).obj (realFunctions Y)

private def intoOpen {X Y : TopCat.{0}} (i : Y ⟶ X) (U : Opens X) :
    TopCat.of ((Opens.map i).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom
    ⟨fun p => ⟨i p.val, p.property⟩,
      (i.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def restrictFunctions {X Y : TopCat.{0}} (i : Y ⟶ X) :
    realFunctions X ⟶ pushedFunctions i :=
  ⟨{ app := fun U =>
        (forget₂ CommRingCat RingCat).map
          (TopCat.continuousFunctions.pullback (intoOpen i U.unop).op (TopCommRingCat.of ℝ))
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro s
       rfl }⟩

private abbrev asModule {X : TopCat.{0}} {O P : RingSheaf X} (r : O ⟶ P) :
    SheafOfModules.{0} O :=
  (SheafOfModules.restrictScalars r).obj (SheafOfModules.unit P)

private def moduleRestriction {X : TopCat.{0}} {O P : RingSheaf X} (r : O ⟶ P) :
    SheafOfModules.unit O ⟶ asModule r :=
  ⟨{ app := fun U => ModuleCat.ofHom (Y := (asModule r).val.obj U)
        { toFun := fun s => r.hom.app U s
          map_add' := (r.hom.app U).hom.map_add
          map_smul' := (r.hom.app U).hom.map_mul }
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro s
       exact CategoryTheory.congr_fun (r.hom.naturality f) s }⟩

private abbrev Diamond := Topology.WithUpperSet (Fin 2 × Fin 2)
private instance : DecidableEq Diamond := inferInstanceAs (DecidableEq (Fin 2 × Fin 2))
private abbrev X := TopCat.of Diamond
private def a : Diamond := Topology.WithUpperSet.toUpperSet (0, 0)
private def b : Diamond := Topology.WithUpperSet.toUpperSet (0, 1)
private def c : Diamond := Topology.WithUpperSet.toUpperSet (1, 0)
private def d : Diamond := Topology.WithUpperSet.toUpperSet (1, 1)
private abbrev Y := TopCat.of {x : Diamond // x ≠ d}

private theorem a_le (p : Diamond) : a ≤ p := by
  change (0, 0) ≤ Topology.WithUpperSet.ofUpperSet p
  exact ⟨Fin.zero_le _, Fin.zero_le _⟩

private theorem le_d (p : Diamond) : p ≤ d := by
  change Topology.WithUpperSet.ofUpperSet p ≤ (1, 1)
  exact ⟨Fin.le_last _, Fin.le_last _⟩

private theorem openV_upper : IsUpperSet {x : Diamond | x ≠ a} := by
  intro x y hxy hx hy
  have hx' : x ≤ a := hy ▸ hxy
  exact hx (le_antisymm (α := Fin 2 × Fin 2) hx' (a_le x))

private def V : Opens X :=
  ⟨{x | x ≠ a}, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr openV_upper⟩

private def intoX : Y ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev preV := (Opens.map intoX).obj V
private abbrev O := realFunctions X
private abbrev P := pushedFunctions intoX
private abbrev restriction := restrictFunctions intoX
private abbrev F := asModule restriction
private abbrev φ := moduleRestriction restriction

private theorem constant_along {Z : TopCat.{0}} (f : Z ⟶ TopCat.of ℝ)
    {p q : Z} (h : p ⤳ q) : f p = f q :=
  (h.map f.hom.continuous).eq

private theorem restriction_locally_surjective :
    TopCat.Presheaf.IsLocallySurjective ((SheafOfModules.toSheaf O).map φ).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  let W : Opens X := U ⊓
    ⟨Set.Ici x, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici x)⟩
  refine ⟨W, inf_le_left, ?_, ⟨hx, show x ≤ x from le_rfl⟩⟩
  change TopCat.of ((Opens.map intoX).obj U) ⟶ TopCat.of ℝ at s
  by_cases hx' : x ≠ d
  · let p : ((Opens.map intoX).obj U : Set Y) := ⟨⟨x, hx'⟩, hx⟩
    refine ⟨TopCat.ofHom (ContinuousMap.const W (s p)), ?_⟩
    apply TopCat.ext
    intro q
    change s p = s ⟨q.val, q.property.1⟩
    apply Eq.symm
    apply constant_along s
    rw [subtype_specializes_iff, subtype_specializes_iff, Topology.IsUpperSet.specializes_iff_le]
    exact q.property.2
  · refine ⟨TopCat.ofHom (ContinuousMap.const W 0), ?_⟩
    apply TopCat.ext
    intro q
    have hxD := not_ne_iff.mp hx'
    have hq : (q.val.val : Diamond) = d :=
      le_antisymm (α := Fin 2 × Fin 2) (le_d _) (hxD ▸ q.property.2)
    exact (q.val.property hq).elim

private theorem middle_eq :
    ∀ p q : Fin 2 × Fin 2, p ≠ (0, 0) → p ≠ (1, 1) →
      q ≠ (0, 0) → q ≠ (1, 1) → p ≤ q → p = q := by
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Prod.le_def]

private theorem preV_discrete : DiscreteTopology preV := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  let proj : preV → Diamond := fun q => q.val.val
  have hproj : Continuous proj := continuous_subtype_val.comp continuous_subtype_val
  have he : {p} = proj ⁻¹' Set.Ici (proj p) := by
    ext q
    change q = p ↔ proj p ≤ proj q
    constructor
    · rintro rfl
      exact le_rfl
    · intro hq
      apply Subtype.ext
      apply Subtype.ext
      exact (middle_eq _ _ p.property p.val.property q.property q.val.property hq).symm
  rw [he]
  exact hproj.isOpen_preimage _ (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici (proj p)))

private def pB : preV := ⟨⟨b, by decide⟩, by change b ≠ a; decide⟩
private def pC : preV := ⟨⟨c, by decide⟩, by change c ≠ a; decide⟩

private def target : TopCat.of preV ⟶ TopCat.of ℝ := by
  classical
  letI := preV_discrete
  exact TopCat.ofHom ⟨fun p => if p = pB then 0 else 1, continuous_of_discreteTopology⟩

private theorem pB_ne_pC : pB ≠ pC := by
  intro h
  have he := congrArg (fun p : preV => (p.val.val : Fin 2 × Fin 2)) h
  exact (show b ≠ c from by decide) he

private theorem target_ne : target pB ≠ target pC := by
  simp [target, pB_ne_pC.symm]

private theorem functions_restrict_surjective :
    Function.Surjective (O.obj.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  intro f
  change TopCat.of V ⟶ TopCat.of ℝ at f
  let p : V := ⟨d, by change d ≠ a; decide⟩
  refine ⟨TopCat.ofHom (ContinuousMap.const (⊤ : Opens X) (f p)), ?_⟩
  apply TopCat.ext
  intro q
  change ↥V at q
  change f p = f q
  have hs : p ⤳ q := (subtype_specializes_iff p q).mpr
    (Topology.IsUpperSet.specializes_iff_le.mpr (le_d q.val))
  exact constant_along f hs

private theorem target_restrict_not_surjective :
    ¬ Function.Surjective (F.val.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  intro surj
  obtain ⟨f, hf⟩ := surj target
  change TopCat.of ((Opens.map intoX).obj (⊤ : Opens X)) ⟶ TopCat.of ℝ at f
  let lift (q : preV) : (Opens.map intoX).obj (⊤ : Opens X) := ⟨q.val, trivial⟩
  let p : (Opens.map intoX).obj (⊤ : Opens X) := ⟨⟨a, by decide⟩, trivial⟩
  have he (q : preV) : f (lift q) = f p := by
    apply constant_along f
    rw [subtype_specializes_iff, subtype_specializes_iff, Topology.IsUpperSet.specializes_iff_le]
    exact a_le q.val.val
  apply target_ne
  have ht (q : preV) : f (lift q) = target q :=
    congrArg (fun s : TopCat.of preV ⟶ TopCat.of ℝ => s q) hf
  rw [← ht, ← ht, he, he]

theorem OMA.solution : type_of% @OMA.S_mo_196244.main := by
  refine ⟨X, O, F, φ, restriction_locally_surjective, a, V, ?_, ?_,
    functions_restrict_surjective, target_restrict_not_surjective⟩
  · intro U ha
    apply top_unique
    intro x _
    exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen) (a_le x) ha
  · intro surj
    apply target_restrict_not_surjective
    intro s
    obtain ⟨r, hr⟩ := surj s
    obtain ⟨t, ht⟩ := functions_restrict_surjective r
    refine ⟨φ.val.app (op (⊤ : Opens X)) t, ?_⟩
    have h := PresheafOfModules.naturality_apply φ.val
      (homOfLE (le_top : V ≤ ⊤)).op t
    change φ.val.app (op V) (O.obj.map (homOfLE (le_top : V ≤ ⊤)).op t) = _ at h
    rw [ht, hr] at h
    exact h.symm

end
