import OMAStatements.S_mo_347860

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_347860

namespace OMA.X_mo_347860

universe u v

variable {X : TopCat.{u}} {S : X.Sheaf (Type v)} {U : Opens X}

private theorem restrict_id {V : Opens X} (s : S.1.obj (op V)) :
    restrictSection S (le_rfl : V ≤ V) s = s := by simp [restrictSection]

private theorem restrict_comp {V W Y : Opens X} (h₁ : W ≤ V) (h₂ : Y ≤ W)
    (s : S.1.obj (op V)) :
    restrictSection S h₂ (restrictSection S h₁ s) = restrictSection S (h₂.trans h₁) s := by
  unfold restrictSection
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem exists_rep (A : SubsingletonSections S U) :
    ∃ p : PartialSection S U, Describes A p := by
  classical
  let D : Set (Opens X) := {W | (A.sections W).Nonempty}
  let V (i : D) := i.val
  let q (i : D) : S.1.obj (op (V i)) := i.property.choose
  have hq (i : D) : q i ∈ A.sections (V i) := i.property.choose_spec
  have hcompat : TopCat.Presheaf.IsCompatible S.1 V q := by
    intro i j
    exact A.unique _ (A.restrict inf_le_left (hq i)) (A.restrict inf_le_right (hq j))
  have hS : TopCat.Presheaf.IsSheaf S.1 := S.property
  obtain ⟨s,hs,_⟩ := hS.isSheafUniqueGluing_types (U := V) q hcompat
  have hU : iSup V ≤ U := iSup_le fun i => A.within (hq i)
  have hsA : s ∈ A.sections (iSup V) := by
    apply A.local_mem D
    intro i
    have h : restrictSection S (le_iSup V i) s = q i := hs i
    rw [h]
    exact hq i
  refine ⟨⟨⟨iSup V,hU⟩,s⟩, fun W t => ⟨?_,?_⟩⟩
  · intro ht
    let i : D := ⟨W,⟨t,ht⟩⟩
    refine ⟨le_iSup V i,?_⟩
    exact (hs i).trans (A.unique W (hq i) ht)
  · rintro ⟨h,rfl⟩
    exact A.restrict h hsA

private theorem rep_unique {A : SubsingletonSections S U} {p q : PartialSection S U}
    (hp : Describes A p) (hq : Describes A q) : p = q := by
  obtain ⟨⟨V,hV⟩,s⟩ := p
  obtain ⟨⟨W,hW⟩,t⟩ := q
  have hs := (hp V s).mpr ⟨le_rfl,restrict_id s⟩
  have ht := (hq W t).mpr ⟨le_rfl,restrict_id t⟩
  obtain ⟨hle,he⟩ := (hq V s).mp hs
  obtain ⟨hl,_⟩ := (hp W t).mp ht
  have hw : W = V := le_antisymm hl hle
  subst W
  change restrictSection S (le_rfl : V ≤ V) t = s at he
  rw [restrict_id] at he
  subst s
  rfl

private noncomputable def ofPartial (p : PartialSection S U) : SubsingletonSections S U where
  sections W := {s | ∃ h : W ≤ p.1.1, restrictSection S h p.2 = s}
  within := fun ⟨h,_⟩ => h.trans p.1.2
  unique W := by
    rintro s ⟨hs,rfl⟩ t ⟨ht,rfl⟩
    rfl
  restrict := by
    intro V W h s hmem
    change ∃ hV : V ≤ p.1.1, restrictSection S hV p.2 = s at hmem
    obtain ⟨hV,he⟩ : ∃ hV : V ≤ p.1.1, restrictSection S hV p.2 = s := hmem
    exact ⟨h.trans hV,(restrict_comp hV h p.2).symm.trans (congrArg _ he)⟩
  local_mem D s hs := by
    have h : (⨆ i : D, i.val) ≤ p.1.1 := iSup_le fun i => (hs i).choose
    refine ⟨h,?_⟩
    let V (i : D) := i.val
    let q (i : D) := restrictSection S (le_iSup V i) s
    have hcompat : TopCat.Presheaf.IsCompatible S.1 V q := by
      intro i j
      change restrictSection S inf_le_left (q i) = restrictSection S inf_le_right (q j)
      unfold q
      rw [restrict_comp,restrict_comp]
    have hS : TopCat.Presheaf.IsSheaf S.1 := S.property
    obtain ⟨t,ht,hu⟩ := hS.isSheafUniqueGluing_types (U := V) q hcompat
    have he : TopCat.Presheaf.IsGluing S.1 V q (restrictSection S h p.2) := by
      intro i
      change restrictSection S (le_iSup V i) (restrictSection S h p.2) = q i
      rw [restrict_comp]
      exact (hs i).choose_spec
    exact (hu _ he).trans (hu _ (fun _ => rfl)).symm

private theorem sections_ext {A B : SubsingletonSections S U}
    (h : A.sections = B.sections) : A = B := by
  cases A
  cases B
  cases h
  rfl

end OMA.X_mo_347860

open OMA.X_mo_347860

theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  classical
  intro X S U
  let p (A : SubsingletonSections S U) := (exists_rep A).choose
  have hp (A : SubsingletonSections S U) : Describes A (p A) := (exists_rep A).choose_spec
  refine ⟨{toFun := p, invFun := ofPartial, left_inv := ?_, right_inv := ?_}, hp⟩
  · intro A
    apply sections_ext
    funext W
    ext s
    exact (hp A W s).symm
  · intro q
    exact rep_unique (hp (ofPartial q)) (fun _ _ => Iff.rfl)
