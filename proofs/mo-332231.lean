import OMAStatements.S_mo_332231

open OMA.S_mo_332231 CategoryTheory TopologicalSpace Opposite

namespace OMA.P_mo_332231

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def pt [T1Space X] [T1Space Y] (e : Closeds X ≃o Closeds Y) (x : X) : Y :=
  Classical.choose (Closeds.isAtom_iff.mp ((e.isAtom_iff _).mpr
    (Closeds.isAtom_iff.mpr ⟨x, rfl⟩)))

lemma pt_eq [T1Space X] [T1Space Y] (e : Closeds X ≃o Closeds Y) (x : X) :
    e ({x} : Closeds X) = {pt e x} :=
  Classical.choose_spec (Closeds.isAtom_iff.mp ((e.isAtom_iff _).mpr
    (Closeds.isAtom_iff.mpr ⟨x, rfl⟩)))

lemma pt_cont [T1Space X] [T1Space Y] (e : Closeds X ≃o Closeds Y) :
    Continuous (pt e) := by
  rw [continuous_iff_isClosed]
  intro s hs
  let C : Closeds Y := ⟨s, hs⟩
  have h : pt e ⁻¹' s = (e.symm C : Set X) := by
    ext x
    change pt e x ∈ C ↔ x ∈ e.symm C
    have H (z : X) (D : Closeds X) : z ∈ D ↔ ({z} : Closeds X) ≤ D := Set.singleton_subset_iff.symm
    have K (z : Y) (D : Closeds Y) : z ∈ D ↔ ({z} : Closeds Y) ≤ D := Set.singleton_subset_iff.symm
    rw [K, H, ← pt_eq, ← e.le_iff_le, e.apply_symm_apply]
  rw [h]
  exact (e.symm C).2

noncomputable def homeo [T1Space X] [T1Space Y] (e : Opens X ≃o Opens Y) : X ≃ₜ Y := by
  let c := ((Closeds.complOrderIso X).trans e.dual).trans (Closeds.complOrderIso Y).symm
  exact {
    toFun := pt c
    invFun := pt c.symm
    left_inv := fun x => Closeds.singleton_injective (by
      change ({pt c.symm (pt c x)} : Closeds X) = {x}
      rw [← pt_eq, ← pt_eq]; simp)
    right_inv := fun y => Closeds.singleton_injective (by
      change ({pt c (pt c.symm y)} : Closeds Y) = {y}
      rw [← pt_eq, ← pt_eq]; simp)
    continuous_toFun := pt_cont c
    continuous_invFun := pt_cont c.symm }

def rep (U : Opens X) : Topos X :=
  ⟨yoneda.obj U, (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr (by
    intro V S hS a ha
    have h : V ≤ U := by
      intro x hx
      obtain ⟨W, f, hf, hw⟩ := hS x hx
      exact (leOfHom (a f hf)) hw
    refine ⟨homOfLE h, ?_, ?_⟩
    · intro W f hf
      change (_ : W ⟶ U) = _
      exact Subsingleton.elim _ _
    · intro t ht
      change (_ : V ⟶ U) = _
      exact Subsingleton.elim _ _)⟩

lemma rep_sub (U : Opens X) : IsSubterminal (rep U) := by
  intro Z f g
  apply Sheaf.homEquiv.injective
  ext V x
  change (_ : V.unop ⟶ U) = _
  exact Subsingleton.elim _ _

lemma section_sub (F : Topos X) (h : IsSubterminal F) (U : Opens X) :
    Subsingleton (F.obj.obj (op U)) := by
  constructor
  intro a b
  exact yonedaEquiv.symm.injective (Sheaf.homEquiv.symm.injective
    (h (Sheaf.homEquiv.symm (yonedaEquiv.symm a) : rep U ⟶ F)
      (Sheaf.homEquiv.symm (yonedaEquiv.symm b))))

def support (F : Topos X) : Opens X where
  carrier := {x | ∃ U : Opens X, Nonempty (F.obj.obj (op U)) ∧ x ∈ U}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, hx⟩
    exact Filter.mem_of_superset (U.2.mem_nhds hx) (fun y hy => ⟨U, hU, hy⟩)

lemma support_sec (F : Topos X) (h : IsSubterminal F) (U : Opens X) :
    Nonempty (F.obj.obj (op U)) ↔ U ≤ support F := by
  constructor
  · exact fun h x hx => ⟨U, h, hx⟩
  · intro hU
    classical
    let S : Sieve U :=
      { arrows := fun V _ => Nonempty (F.obj.obj (op V))
        downward_closed := fun ht g => ⟨F.obj.map g.op (Classical.choice ht)⟩ }
    have hc : S ∈ Opens.grothendieckTopology X U := by
      intro x hx
      obtain ⟨V, hV, hv⟩ := hU hx
      exact ⟨V ⊓ U, homOfLE inf_le_right,
        ⟨F.obj.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (Classical.choice hV)⟩, hv, hx⟩
    let a : Presieve.FamilyOfElements F.obj S.arrows := fun _ _ ht => Classical.choice ht
    have ha : a.Compatible := by
      intro V W Z g k f l hf hl he
      exact (section_sub F h Z).elim _ _
    obtain ⟨t, _, _⟩ := ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp F.property) S hc a ha
    exact ⟨t⟩

lemma support_hom (F G : Topos X) (hG : IsSubterminal G) :
    Nonempty (F ⟶ G) ↔ support F ≤ support G := by
  constructor
  · rintro ⟨f⟩ x ⟨U, ⟨a⟩, hx⟩
    exact ⟨U, ⟨f.hom.app (op U) a⟩, hx⟩
  · intro hl
    classical
    refine ⟨Sheaf.homEquiv.symm {
      app := fun U => TypeCat.ofHom (fun a => by
        have hU : U.unop ≤ support F := fun x hx => ⟨U.unop, ⟨a⟩, hx⟩
        exact Classical.choice ((support_sec G hG U.unop).mpr (le_trans hU hl)))
      naturality := ?_ }⟩
    intro U V f
    ext a
    exact (section_sub G hG V.unop).elim _ _

lemma support_rep (U : Opens X) : support (rep U) = U := by
  apply le_antisymm
  · rintro x ⟨V, ⟨f⟩, hx⟩
    exact (leOfHom f) hx
  · exact (support_sec _ (rep_sub U) U).mp ⟨𝟙 U⟩

lemma sub_map (e : Topos X ≌ Topos Y) {F : Topos X} (h : IsSubterminal F) :
    IsSubterminal (e.functor.obj F) := by
  intro Z f g
  exact (e.symm.toAdjunction.homEquiv Z F).symm.injective (h _ _)

noncomputable def opensIso (e : Topos X ≌ Topos Y) : Opens X ≃o Opens Y := by
  let f : Opens X → Opens Y := fun U => support (e.functor.obj (rep U))
  have hr (U V : Opens X) : f U ≤ f V ↔ U ≤ V := by
    rw [← support_hom _ _ (sub_map e (rep_sub V))]
    constructor
    · rintro ⟨h⟩
      exact leOfHom (yonedaEquiv (Sheaf.homEquiv (e.functor.preimage h)))
    · intro h
      exact ⟨e.functor.map (Sheaf.homEquiv.symm (yonedaEquiv.symm (homOfLE h)))⟩
  have hs : Function.Surjective f := by
    intro V
    let G := e.inverse.obj (rep V)
    have hG : IsSubterminal G := sub_map e.symm (rep_sub V)
    let U := support G
    have a : rep U ⟶ G := Classical.choice ((support_hom _ _ hG).mpr (by rw [support_rep]))
    have b : G ⟶ rep U := Classical.choice ((support_hom _ _ (rep_sub U)).mpr (by rw [support_rep]))
    refine ⟨U, le_antisymm ?_ ?_⟩
    · rw [← support_rep V]
      exact (support_hom _ _ (rep_sub V)).mp ⟨e.functor.map a ≫ e.counitIso.hom.app _⟩
    · rw [← support_rep V]
      exact (support_hom _ _ (sub_map e (rep_sub U))).mp ⟨e.counitIso.inv.app _ ≫ e.functor.map b⟩
  exact { toEquiv := Equiv.ofBijective f ⟨fun a b h => le_antisymm ((hr a b).mp (le_of_eq h))
    ((hr b a).mp (le_of_eq h.symm)), hs⟩, map_rel_iff' := hr _ _ }

end OMA.P_mo_332231

open OMA.P_mo_332231

theorem OMA.solution : type_of% @OMA.S_mo_332231.main := by
  intro X Y d k _ _ _ _ _ _ _ _ _ _ _ _
  have make (h : X ≃ₜ Y) : Nonempty (SiteEquiv X Y) ∧ Nonempty (Topos X ≌ Topos Y) := by
    let i : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo h
    let e := (Opens.mapMapIso i).symm
    haveI hcc : e.functor.IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
      (e.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr (coverPreserving_opens_map i.hom)
    haveI hdd : e.inverse.IsCocontinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
      (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr (coverPreserving_opens_map i.inv)
    have hc : e.functor.IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
      by
        haveI : e.symm.functor.IsCocontinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) := hdd
        exact e.symm.toAdjunction.isContinuous_of_isCocontinuous _ _
    have hd : e.inverse.IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
      e.toAdjunction.isContinuous_of_isCocontinuous _ _
    have := e.isDenseSubsite_inverse_of_isCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
    exact ⟨⟨⟨e, hc, hd⟩⟩, ⟨e.sheafCongr _ _ (Type)⟩⟩
  exact ⟨⟨fun ⟨e⟩ => ⟨homeo e.equiv.toOrderIso⟩, fun ⟨h⟩ => (make h).1⟩,
    ⟨fun ⟨e⟩ => ⟨homeo (opensIso e)⟩, fun ⟨h⟩ => (make h).2⟩⟩
