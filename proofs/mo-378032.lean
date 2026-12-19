import OMAStatements.S_mo_378032
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace OMA.MO378032Work

def tail (k : ℕ) : Set (Option ℕ)
  | none => True
  | some j => k ≤ j

@[simp] theorem none_tail (k : ℕ) : none ∈ tail k := trivial
@[simp] theorem some_tail (k j : ℕ) : some j ∈ tail k ↔ k ≤ j := Iff.rfl

theorem tail_subset {i j : ℕ} (h : i ≤ j) : tail j ⊆ tail i := by
  intro x hx
  cases x with
  | none => trivial
  | some k => exact h.trans hx

abbrev tailsTopology : TopologicalSpace (Option ℕ) where
  IsOpen U := U = ∅ ∨ ∃ k, U = tail k
  isOpen_univ := Or.inr ⟨0, by ext x; cases x <;> simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨i, rfl⟩
    · exact Or.inl (by simp)
    rcases hV with rfl | ⟨j, rfl⟩
    · exact Or.inl (by simp)
    refine Or.inr ⟨max i j, ?_⟩
    ext x
    cases x with
    | none => simp
    | some k => simp
  isOpen_sUnion 𝒰 h𝒰 := by
    by_cases h : ∃ k, tail k ∈ 𝒰
    · classical
      let k := Nat.find h
      refine Or.inr ⟨k, Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem (Nat.find_spec h))⟩
      intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨U, hU, hxU⟩
      rcases h𝒰 U hU with rfl | ⟨j, rfl⟩
      · exact False.elim hxU
      exact tail_subset (Nat.find_min' h hU) hxU
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
      intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨U, hU, hxU⟩
      rcases h𝒰 U hU with rfl | ⟨j, rfl⟩
      · exact hxU
      exact h ⟨j, hU⟩

local instance : TopologicalSpace (Option ℕ) := tailsTopology

abbrev X : TopCat := TopCat.of (Option ℕ)

def point : X := none

def U (k : ℕ) : Opens X := ⟨tail k, Or.inr ⟨k, rfl⟩⟩

theorem open_cases (V : Opens X) : V = ⊥ ∨ ∃ k, V = U k := by
  rcases V.2 with h | ⟨k, h⟩
  · exact Or.inl (Opens.ext h)
  · exact Or.inr ⟨k, Opens.ext h⟩

theorem U_cases (V : Opens X) (h : point ∈ V) : ∃ k, V = U k := by
  rcases open_cases V with rfl | hk
  · exact False.elim h
  · exact hk

theorem U_anti {i j : ℕ} (h : i ≤ j) : U j ≤ U i := tail_subset h

theorem cover_top {ι : Type} (V : ι → Opens X) (h : point ∈ iSup V) :
    ∃ i, iSup V = V i := by
  classical
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  obtain ⟨k, hk⟩ := U_cases (V i) hi
  have hex : ∃ n, ∃ i, V i = U n := ⟨k, i, hk⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  refine ⟨a, le_antisymm (iSup_le fun j => ?_) (le_iSup V a)⟩
  rcases open_cases (V j) with hj | ⟨l, hl⟩
  · rw [hj]
    exact bot_le
  · rw [hl, ha]
    exact U_anti (Nat.find_min' hex ⟨j, hl⟩)

def sections (n : ℕ) (V : Opens X) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∀ j, ¬ (point ∈ V ∧ some j.val ∉ V) → v j = 0}
  zero_mem' := by simp
  add_mem' ha hb j h := by simp [ha j h, hb j h]
  neg_mem' ha j h := by simp [ha j h]

theorem sections_zero {n : ℕ} {V : Opens X} (h : point ∉ V) (v : sections n V) : v = 0 := by
  apply Subtype.ext
  funext j
  exact v.property j (by simp [h])

def restrict (n : ℕ) {V W : Opens X} (h : W ≤ V) : sections n V →+ sections n W := by
  classical
  by_cases hw : point ∈ W
  · exact
      { toFun := fun v => ⟨v.1, fun j hj => v.property j (fun hv => hj ⟨hw, fun hjW => hv.2 (h hjW)⟩)⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  · exact 0

theorem restrict_val {n : ℕ} {V W : Opens X} (h : W ≤ V)
    (hw : point ∈ W) (s : sections n V) :
    (restrict n h s).val = s.val := by
  simp [restrict, hw]

theorem restrict_empty {n : ℕ} {V W : Opens X} (h : W ≤ V)
    (hw : point ∉ W) (s : sections n V) : restrict n h s = 0 := by
  unfold restrict
  rw [dif_neg hw]
  rfl

theorem group_hom_ext {A B : AddCommGrpCat.{0}} {f g : A ⟶ B}
    (h : ∀ v : A, f v = g v) : f = g :=
  AddCommGrpCat.hom_ext (DFunLike.ext _ _ h)

def presheaf (n : ℕ) : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj V := AddCommGrpCat.of (sections n V.unop)
  map f := AddCommGrpCat.ofHom (restrict n (leOfHom f.unop))
  map_id V := by
    apply group_hom_ext
    intro v
    apply Subtype.ext
    change (restrict n (le_refl V.unop) v).val = v.val
    by_cases hv : point ∈ V.unop
    · exact restrict_val _ hv v
    · rw [sections_zero hv v]
      simp
  map_comp {V W Z} f g := by
    apply group_hom_ext
    intro v
    apply Subtype.ext
    change (restrict n (leOfHom (f ≫ g).unop) v).val =
      (restrict n (leOfHom g.unop) (restrict n (leOfHom f.unop) v)).val
    by_cases h : point ∈ Z.unop
    · simp only [restrict_val _ h, restrict_val _ (leOfHom g.unop h)]
    · simp [restrict, h]

theorem presheaf_isSheaf (n : ℕ) : (presheaf n).IsSheaf := by
  apply ((presheaf n).isSheaf_iff_isSheafUniqueGluing).2
  intro ι V sf hc
  by_cases h : point ∈ iSup V
  · obtain ⟨i, hi⟩ := cover_top V h
    let s : sections n (iSup V) := ⟨(sf i).val, by rw [hi]; exact (sf i).property⟩
    refine ⟨s, ?_, ?_⟩
    · intro j
      change restrict n (le_iSup V j) s = sf j
      by_cases hj : point ∈ V j
      · have hi' : point ∈ V i := hi ▸ h
        have hh : point ∈ V i ⊓ V j := ⟨hi', hj⟩
        have he := hc i j
        change restrict n (inf_le_left : V i ⊓ V j ≤ V i) (sf i) =
          restrict n (inf_le_right : V i ⊓ V j ≤ V j) (sf j) at he
        have he' := congrArg (fun v : sections n (V i ⊓ V j) => v.val) he
        exact Subtype.ext <| (restrict_val _ hj s).trans <|
          (restrict_val _ hh (sf i)).symm.trans (he'.trans (restrict_val _ hh (sf j)))
      · rw [sections_zero hj (restrict n _ s), sections_zero hj (sf j)]
    · intro t ht
      have hi' : point ∈ V i := hi ▸ h
      have he := ht i
      change restrict n (le_iSup V i) t = sf i at he
      exact Subtype.ext ((restrict_val _ hi' t).symm.trans (congrArg Subtype.val he))
  · refine ⟨0, ?_, fun s _ => sections_zero h s⟩
    intro j
    have hj : point ∉ V j := fun h' => h (le_iSup V j h')
    change restrict n (le_iSup V j) 0 = sf j
    rw [map_zero, sections_zero hj (sf j)]

def stage (n : ℕ) : X.Sheaf AddCommGrpCat.{0} := ⟨presheaf n, presheaf_isSheaf n⟩

def projectSections {m n : ℕ} (h : m ≤ n) (V : Opens X) :
    sections n V →+ sections m V where
  toFun v := ⟨fun j => v.val (j.castLE h), fun j hj => v.property (j.castLE h) hj⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def project {m n : ℕ} (h : m ≤ n) : stage n ⟶ stage m :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom (projectSections h V.unop)
     naturality := by
       intro V W f
       ext v
       apply Subtype.ext
       have he := leOfHom f.unop
       change (projectSections h W.unop (restrict n he v)).val =
           (restrict m he (projectSections h V.unop v)).val
       by_cases hW : point ∈ W.unop
       · rw [restrict_val _ hW]
         funext j
         exact congrFun (restrict_val _ hW v) (j.castLE h)
       · rw [restrict_empty he hW v, restrict_empty he hW (projectSections h V.unop v),
             map_zero] }⟩

def extendSections {m n : ℕ} (_h : m ≤ n) (V : Opens X) :
    sections m V →+ sections n V where
  toFun v := ⟨fun j => if hj : j.val < m then v.val ⟨j.val, hj⟩ else 0, by
    intro j hj
    by_cases hlt : j.val < m
    · simpa only [dif_pos hlt] using (v.property ⟨j.val, hlt⟩ hj)
    · simp [hlt]⟩
  map_zero' := by
    apply Subtype.ext
    funext j
    by_cases hlt : j.val < m <;> simp [hlt]
  map_add' v w := by
    apply Subtype.ext
    funext j
    by_cases hj : j.val < m <;> simp [hj]

def extend {m n : ℕ} (h : m ≤ n) : stage m ⟶ stage n :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom (extendSections h V.unop)
     naturality := by
       intro V W f
       ext v
       apply Subtype.ext
       have he := leOfHom f.unop
       change (extendSections h W.unop (restrict m he v)).val =
           (restrict n he (extendSections h V.unop v)).val
       by_cases hW : point ∈ W.unop
       · rw [restrict_val _ hW]
         funext j
         by_cases hlt : j.val < m
         · change (if h' : j.val < m then (restrict m he v).val ⟨j.val, h'⟩ else 0) =
               (if h' : j.val < m then v.val ⟨j.val, h'⟩ else 0)
           simp only [dif_pos hlt]
           exact congrFun (restrict_val _ hW v) ⟨j.val, hlt⟩
         · simp [extendSections, hlt]
       · rw [restrict_empty he hW v, restrict_empty he hW (extendSections h V.unop v),
             map_zero] }⟩

theorem extend_project {m n : ℕ} (h : m ≤ n) : extend h ≫ project h = 𝟙 (stage m) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply group_hom_ext
  intro v
  apply Subtype.ext
  funext j
  change (if hj : j.val < m then v.val ⟨j.val, hj⟩ else 0) = v.val j
  rw [dif_pos j.isLt]

def tower : ℕᵒᵖ ⥤ X.Sheaf AddCommGrpCat.{0} where
  obj n := stage n.unop
  map f := project (leOfHom f.unop)
  map_id n := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply group_hom_ext
    intro v
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply group_hom_ext
    intro v
    apply Subtype.ext
    rfl

abbrev atPoint : X.Sheaf AddCommGrpCat ⥤ AddCommGrpCat :=
  TopCat.Sheaf.forget _ _ ⋙ TopCat.Presheaf.stalkFunctor _ point

def ones (n : ℕ) : sections n (U n) :=
  ⟨fun _ => 1, fun j h => False.elim (h ⟨none_tail _, fun hmem => (Nat.not_le_of_lt j.isLt) hmem⟩)⟩

def oneGerm (n : ℕ) : (presheaf n).stalk point :=
  (presheaf n).germ (U n) point (none_tail _) (ones n)

theorem restrict_ones {m n : ℕ} (h : m ≤ n) :
    restrict m (U_anti h) (ones m) = projectSections h (U n) (ones n) := by
  apply Subtype.ext
  exact restrict_val _ (none_tail _) _

theorem oneGerm_map {a b : ℕᵒᵖ} (f : a ⟶ b) :
    ((tower ⋙ atPoint).map f) (oneGerm a.unop) = oneGerm b.unop := by
  let h : b.unop ≤ a.unop := leOfHom f.unop
  let g : presheaf a.unop ⟶ presheaf b.unop := (project h).hom
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat point).map (project h).hom
    ((presheaf a.unop).germ (U a.unop) point (none_tail _) (ones a.unop)) = oneGerm b.unop
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (U a.unop) point (none_tail _) g
    (ones a.unop)).trans ?_
  change (presheaf b.unop).germ (U a.unop) point (none_tail _)
      (projectSections h (U a.unop) (ones a.unop)) = oneGerm b.unop
  rw [← restrict_ones h]
  exact (presheaf b.unop).germ_res_apply (homOfLE (U_anti h)) point (none_tail _) _

def onesCone : Cone (tower ⋙ atPoint) where
  pt := AddCommGrpCat.of ℤ
  π :=
    { app := fun i => AddCommGrpCat.asHom (oneGerm i.unop)
      naturality := by
        intro i j f
        apply AddCommGrpCat.int_hom_ext
        change (1 : ℤ) • oneGerm j.unop =
          ((tower ⋙ atPoint).map f) ((1 : ℤ) • oneGerm i.unop)
        rw [one_zsmul, one_zsmul]
        exact (oneGerm_map f).symm }

def compare : atPoint.obj (limit tower) ⟶ limit (tower ⋙ atPoint) :=
  limit.lift _ (atPoint.mapCone (limit.cone tower))

def evalCocone (n : ℕ) (j : Fin n) :
    Cocone ((TopologicalSpace.OpenNhds.inclusion point).op ⋙ presheaf n) where
  pt := AddCommGrpCat.of ℤ
  ι :=
    { app := fun V => by
        change AddCommGrpCat.of (sections n V.unop.1) ⟶ AddCommGrpCat.of ℤ
        exact AddCommGrpCat.ofHom
          { toFun := fun v => v.val j
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
      naturality := by
        intro V W f
        ext v
        let h : W.unop.1 ≤ V.unop.1 :=
          leOfHom ((TopologicalSpace.OpenNhds.inclusion point).map f.unop)
        change (restrict n h v).val j = v.val j
        exact congrFun (restrict_val h W.unop.2 v) j }

def evalMap (n : ℕ) (j : Fin n) : (presheaf n).stalk point ⟶ AddCommGrpCat.of ℤ :=
  colimit.desc _ (evalCocone n j)

theorem eval_germ {n : ℕ} (j : Fin n) (V : Opens X) (hV : point ∈ V) (s : sections n V) :
    evalMap n j ((presheaf n).germ V point hV s) = s.val j := by
  exact ConcreteCategory.congr_hom (colimit.ι_desc (evalCocone n j) (op ⟨V, hV⟩)) s

theorem comparison_not_surjective : ¬ Function.Surjective compare := by
  intro h
  let y : ↑(limit (tower ⋙ atPoint)) := (limit.lift _ onesCone) (1 : ℤ)
  obtain ⟨x, hx⟩ := h y
  let L := (limit tower).presheaf
  obtain ⟨V, hV, s, hs⟩ := L.exists_germ_eq x
  obtain ⟨k, rfl⟩ := U_cases V hV
  let j : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let a : ℕᵒᵖ := op (k + 1)
  have hz := congrArg (fun t => evalMap (k + 1) j (limit.π (tower ⋙ atPoint) a t)) hx
  have hleft : evalMap (k + 1) j (limit.π (tower ⋙ atPoint) a (compare x)) = 0 := by
    have he : limit.π (tower ⋙ atPoint) a (compare x) =
        (atPoint.map (limit.π tower a)) x :=
      ConcreteCategory.congr_hom (limit.lift_π (atPoint.mapCone (limit.cone tower)) a) x
    rw [he]
    change evalMap (k + 1) j ((TopCat.Presheaf.stalkFunctor AddCommGrpCat point).map
      (limit.π tower a).hom x) = 0
    rw [← hs, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    let s' : sections (k + 1) (U k) := (limit.π tower a).hom.app (op (U k)) s
    change evalMap (k + 1) j ((presheaf (k + 1)).germ (U k) point hV s') = 0
    rw [eval_germ]
    exact s'.property j
      (fun hbad => hbad.2 (by change k ≤ k; exact le_rfl))
  have hright : evalMap (k + 1) j (limit.π (tower ⋙ atPoint) a y) = 1 := by
    have he : limit.π (tower ⋙ atPoint) a y = onesCone.π.app a (1 : ℤ) :=
      ConcreteCategory.congr_hom (limit.lift_π onesCone a) (1 : ℤ)
    rw [he]
    change evalMap (k + 1) j ((1 : ℤ) • oneGerm (k + 1)) = 1
    rw [one_zsmul]
    exact eval_germ j _ _ _
  exact Int.zero_ne_one (hleft.symm.trans (hz.trans hright))

end OMA.MO378032Work

open OMA.MO378032Work in
theorem OMA.solution : type_of% @OMA.S_mo_378032.main := by
  refine ⟨X, point, tower, ?_, ?_⟩
  · intro i j f
    exact ⟨extend (leOfHom f.unop), extend_project (leOfHom f.unop)⟩
  · exact comparison_not_surjective
