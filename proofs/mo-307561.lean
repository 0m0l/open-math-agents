import OMAStatements.S_mo_307561

open CategoryTheory CategoryTheory.Limits Cardinal

universe v

namespace OMA.MO307561

/-- union-closed, finitely generated families of subsets -/
def Good {α : Type v} (𝓕 : Set (Set α)) : Prop :=
  (∀ T ⊆ 𝓕, ⋃₀ T ∈ 𝓕) ∧ (∀ Z ∈ 𝓕, ∀ z ∈ Z, ∃ F ∈ 𝓕, F.Finite ∧ z ∈ F ∧ F ⊆ Z)

abbrev Fam {α : Type v} (𝓕 : Set (Set α)) : Type v := {Z : Set α // Z ∈ 𝓕}

variable {α : Type v} {𝓕 : Set (Set α)}

lemma iUnion_mem (h : Good 𝓕) {J : Type v} (F : J → Fam 𝓕) : (⋃ j, (F j).1) ∈ 𝓕 := by
  rw [← Set.sUnion_range]
  exact h.1 _ (by rintro _ ⟨j, rfl⟩; exact (F j).2)

/-- any cocone whose point is the union is a colimit -/
def isColimitOfUnion {J : Type v} [SmallCategory J] {F : J ⥤ Fam 𝓕} (c : Cocone F)
    (hc : c.pt.1 ⊆ ⋃ j, (F.obj j).1) : IsColimit c where
  desc s := homOfLE (show c.pt.1 ⊆ s.pt.1 from
    hc.trans (Set.iUnion_subset fun j => leOfHom (s.ι.app j)))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

def unionCocone (h : Good 𝓕) {J : Type v} [SmallCategory J] (F : J ⥤ Fam 𝓕) : Cocone F where
  pt := ⟨⋃ j, (F.obj j).1, iUnion_mem h F.obj⟩
  ι := { app j := homOfLE (show (F.obj j).1 ⊆ ⋃ j, (F.obj j).1 from Set.subset_iUnion (fun j => (F.obj j).1) j) }

lemma hasColimits (h : Good 𝓕) : HasColimitsOfSize.{v, v} (Fam 𝓕) :=
  ⟨fun _ _ => ⟨fun F => HasColimit.mk ⟨unionCocone h F, isColimitOfUnion _ (fun _ hx => hx)⟩⟩⟩

lemma pt_eq (h : Good 𝓕) {J : Type v} [SmallCategory J] {F : J ⥤ Fam 𝓕} {c : Cocone F}
    (hc : IsColimit c) : c.pt.1 = ⋃ j, (F.obj j).1 := by
  apply le_antisymm
  · have h1 := leOfHom (hc.desc (unionCocone h F))
    exact h1
  · exact Set.iUnion_subset fun j => leOfHom (c.ι.app j)

lemma finite_sub_of_filtered {J : Type v} [SmallCategory J] [IsFiltered J] (G : J → Set α)
    (hG : ∀ {i j : J} (_ : i ⟶ j), G i ⊆ G j) {s : Set α} (hs : s.Finite)
    (hsub : s ⊆ ⋃ j, G j) : ∃ j, s ⊆ G j := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨IsFiltered.nonempty.some, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨j₁, hj₁⟩ := ih ((Set.subset_insert _ _).trans hsub)
    obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.1 (hsub (Set.mem_insert _ _))
    refine ⟨IsFiltered.max j₁ j₂, Set.insert_subset ?_ ?_⟩
    · exact hG (IsFiltered.rightToMax j₁ j₂) hj₂
    · exact hj₁.trans (hG (IsFiltered.leftToMax j₁ j₂))

lemma finite_presentable (h : Good 𝓕) (Z : Fam 𝓕) (hZ : Z.1.Finite) :
    IsFinitelyPresentable.{v} Z := by
  have := fact_isRegular_aleph0.{v}
  refine ⟨fun J _ hJ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 hJ
  have hpt := pt_eq h hc
  refine Types.FilteredColimit.isColimitOf (F := K ⋙ coyoneda.obj (Opposite.op Z)) _ ?_ ?_
  · intro x
    have hx : Z.1 ⊆ c.pt.1 := leOfHom (x : Z ⟶ c.pt)
    rw [hpt] at hx
    obtain ⟨j, hj⟩ := finite_sub_of_filtered (fun j => (K.obj j).1)
      (fun f => leOfHom (K.map f)) hZ hx
    exact ⟨j, (homOfLE hj : Z ⟶ K.obj j), Subsingleton.elim (α := Z ⟶ c.pt) _ _⟩
  · intro i j xi xj _
    exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j,
      Subsingleton.elim (α := Z ⟶ K.obj (IsFiltered.max i j)) _ _⟩

/-- finite members below `Z` -/
abbrev Below (Z : Fam 𝓕) : Type v := {F : Fam 𝓕 // F.1.Finite ∧ F ≤ Z}

def canon (Z : Fam 𝓕) : Below Z ⥤ Fam 𝓕 :=
  Monotone.functor (f := fun F : Below Z => F.1) (fun _ _ h => h)

lemma below_directed (h : Good 𝓕) (Z : Fam 𝓕) : IsDirected (Below Z) (· ≤ ·) := by
  constructor
  rintro ⟨A, hA, hAZ⟩ ⟨B, hB, hBZ⟩
  have hm : A.1 ∪ B.1 ∈ 𝓕 := by
    rw [← Set.sUnion_pair]
    exact h.1 _ (by rintro _ (rfl | rfl); exacts [A.2, B.2])
  refine ⟨⟨⟨A.1 ∪ B.1, hm⟩, hA.union hB, ?_⟩, ?_, ?_⟩
  · exact Set.union_subset hAZ hBZ
  · exact Set.subset_union_left
  · exact Set.subset_union_right

lemma below_nonempty (h : Good 𝓕) (Z : Fam 𝓕) : Nonempty (Below Z) := by
  have : (∅ : Set α) ∈ 𝓕 := by
    rw [← Set.sUnion_empty]; exact h.1 _ (Set.empty_subset _)
  exact ⟨⟨⟨∅, this⟩, Set.finite_empty, Set.empty_subset _⟩⟩

lemma below_filtered (h : Good 𝓕) (Z : Fam 𝓕) : IsFiltered (Below Z) := by
  have := below_directed h Z
  have := below_nonempty h Z
  infer_instance

def canonCocone (Z : Fam 𝓕) : Cocone (canon Z) where
  pt := Z
  ι := { app F := homOfLE F.2.2 }

def canonIsColimit (h : Good 𝓕) (Z : Fam 𝓕) : IsColimit (canonCocone Z) :=
  isColimitOfUnion _ (by
    intro z hz
    obtain ⟨F, hF, hfin, hzF, hFZ⟩ := h.2 Z.1 Z.2 z hz
    exact Set.mem_iUnion.2 ⟨⟨⟨F, hF⟩, hfin, hFZ⟩, hzF⟩)

lemma finite_of_presentable (h : Good 𝓕) (Z : Fam 𝓕) (hZ : IsFinitelyPresentable.{v} Z) :
    Z.1.Finite := by
  have := fact_isRegular_aleph0.{v}
  have := below_filtered h Z
  have hJ : IsCardinalFiltered (Below Z) ℵ₀ := (isCardinalFiltered_aleph0_iff _).2 this
  have hpres : PreservesColimitsOfShape (Below Z) (coyoneda.obj (Opposite.op Z)) :=
    hZ.preservesColimitOfShape (Below Z)
  have hc := isColimitOfPreserves (coyoneda.obj (Opposite.op Z)) (canonIsColimit h Z)
  obtain ⟨j, y, -⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 Z : Z ⟶ Z)
  have hy : Z.1 ⊆ j.1.1 := leOfHom (y : Z ⟶ j.1)
  exact j.2.1.subset hy

def finP : ObjectProperty (Fam 𝓕) := fun Z => Z.1.Finite

lemma isLFP (h : Good 𝓕) : OMA.S_mo_307561.IsLFP (Fam 𝓕) := by
  have := fact_isRegular_aleph0.{v}
  have hcol := hasColimits h
  have hgen : (finP (𝓕 := 𝓕)).IsCardinalFilteredGenerator ℵ₀ := by
    refine ⟨fun Z hZ => finite_presentable h Z hZ, fun Z => ?_⟩
    have := below_filtered h Z
    refine ⟨Below Z, inferInstance, (isCardinalFiltered_aleph0_iff _).2 this, ?_⟩
    exact ObjectProperty.ColimitOfShape.colimitsOfShape
      { diag := canon Z, ι := (canonCocone Z).ι, isColimit := canonIsColimit h Z,
        prop_diag_obj := fun F => F.2.1 }
  have : ObjectProperty.EssentiallySmall.{v} (finP (𝓕 := 𝓕)) :=
    ⟨⟨finP, inferInstance, ObjectProperty.le_isoClosure _⟩⟩
  exact { toHasCardinalFilteredGenerator := hgen.hasCardinalFilteredGenerator,
          toHasColimitsOfSize := hcol }

lemma good_univ : Good (Set.univ : Set (Set α)) :=
  ⟨fun _ _ => trivial, fun _ _ z hz =>
    ⟨{z}, trivial, Set.finite_singleton z, rfl, Set.singleton_subset_iff.2 hz⟩⟩

def inclF {𝓖 : Set (Set α)} (hsub : 𝓕 ⊆ 𝓖) : Fam 𝓕 ⥤ Fam 𝓖 :=
  Monotone.functor (f := fun Z : Fam 𝓕 => (⟨Z.1, hsub Z.2⟩ : Fam 𝓖)) (fun _ _ h => h)

lemma inclF_finitary {𝓖 : Set (Set α)} (h𝓕 : Good 𝓕) (h𝓖 : Good 𝓖) (hsub : 𝓕 ⊆ 𝓖) :
    OMA.S_mo_307561.IsFinitaryLeftAdjoint (inclF hsub) := by
  refine ⟨?_, fun Z hZ => finite_presentable h𝓖 _ (finite_of_presentable h𝓕 Z hZ)⟩
  let u : Fam 𝓖 → Fam 𝓕 := fun W =>
    ⟨⋃₀ {Z | Z ∈ 𝓕 ∧ Z ⊆ W.1}, h𝓕.1 _ (fun _ hZ => hZ.1)⟩
  have gc : GaloisConnection (fun Z : Fam 𝓕 => (⟨Z.1, hsub Z.2⟩ : Fam 𝓖)) u := by
    intro a b
    constructor
    · intro hab
      exact Set.subset_sUnion_of_mem (show a.1 ∈ {Z | Z ∈ 𝓕 ∧ Z ⊆ b.1} from ⟨a.2, hab⟩)
    · intro hab
      exact (show a.1 ⊆ _ from hab).trans (Set.sUnion_subset fun _ hZ => hZ.2)
  exact gc.adjunction.isLeftAdjoint

end OMA.MO307561

namespace OMA.MO307561

variable (C : Type v) [Category.{v} C]

def φ (z : C) : Set C := {y | IsEmpty (z ⟶ y)}

def Idx : Type v := {p : Set C × C // ∀ W ∈ Set.range (φ C), p.2 ∈ W → ¬ W ⊆ p.1}

def U (p : Idx C) : Set (Set C) := {Z | p.1.2 ∈ Z → ¬ Z ⊆ p.1.1}

def Sint : Set (Set C) := {Z | ∀ p, Z ∈ U C p}

lemma good_U (p : Idx C) : Good (U C p) := by
  constructor
  · intro T hT hx hsub
    obtain ⟨Z, hZT, hxZ⟩ := Set.mem_sUnion.1 hx
    exact hT hZT hxZ ((Set.subset_sUnion_of_mem hZT).trans hsub)
  · intro Z hZ z hz
    by_cases hzx : z = p.1.2
    · subst hzx
      obtain ⟨e, heZ, heX⟩ := Set.not_subset.1 (hZ hz)
      refine ⟨{p.1.2, e}, ?_, (Set.finite_singleton e).insert _, Set.mem_insert _ _, ?_⟩
      · intro _ hsub; exact heX (hsub (Set.mem_insert_of_mem _ rfl))
      · exact Set.insert_subset hz (Set.singleton_subset_iff.2 heZ)
    · refine ⟨{z}, ?_, Set.finite_singleton z, rfl, Set.singleton_subset_iff.2 hz⟩
      intro hx; exact absurd hx.symm hzx

variable {C}

lemma φ_le {z z' : C} : φ C z ⊆ φ C z' ↔ Nonempty (z ⟶ z') := by
  constructor
  · intro h
    by_contra hne
    have : z' ∈ φ C z := not_nonempty_iff.1 hne
    exact (h this).false (𝟙 z')
  · rintro ⟨f⟩ y hy
    exact ⟨fun g => hy.false (f ≫ g)⟩

lemma range_union [HasColimitsOfSize.{v, v} C] :
    ∀ T ⊆ Set.range (φ C), ⋃₀ T ∈ Set.range (φ C) := by
  intro T hT
  choose z hz using fun t : T => hT t.2
  refine ⟨∐ z, ?_⟩
  ext y
  simp only [φ, Set.mem_ofPred_eq, Set.mem_sUnion]
  constructor
  · intro hQ
    by_contra hne
    simp only [not_exists, not_and] at hne
    have : ∀ t : T, Nonempty (z t ⟶ y) := by
      intro t
      by_contra h'
      have hy : y ∈ φ C (z t) := not_nonempty_iff.1 h'
      rw [hz t] at hy
      exact hne t.1 t.2 hy
    exact hQ.false (Sigma.desc fun t => (this t).some)
  · rintro ⟨t, htT, hyt⟩
    refine ⟨fun g => ?_⟩
    have hy : y ∈ φ C (z ⟨t, htT⟩) := by rw [hz]; exact hyt
    exact hy.false (Sigma.ι z ⟨t, htT⟩ ≫ g)

lemma thin [HasColimitsOfSize.{v, v} C] {X Y : C} (f g : X ⟶ Y) : f = g := by
  classical
  by_contra hfg
  let I : Type v := Σ (a b : C), a ⟶ b
  let Φ : Set I → I := fun s =>
    ⟨∐ (fun _ : I => X), Y, Sigma.desc (fun i => if i ∈ s then f else g)⟩
  apply Function.cantor_injective Φ
  intro s s' hss
  have h1 : (Sigma.desc (fun i => if i ∈ s then f else g) : ∐ (fun _ : I => X) ⟶ Y) =
      Sigma.desc (fun i => if i ∈ s' then f else g) := by
    have := (Sigma.mk.inj_iff.1 hss).2
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq this)).2
  ext i
  have h2 := congrArg (fun k => Sigma.ι (fun _ : I => X) i ≫ k) h1
  simp only [Sigma.ι_desc] at h2
  by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp_all [eq_comm]

lemma sint_sub [HasColimitsOfSize.{v, v} C] {Z : Set C} (hZ : Z ∈ Sint C) :
    Z ∈ Set.range (φ C) := by
  let W0 := ⋃₀ {W | W ∈ Set.range (φ C) ∧ W ⊆ Z}
  have hW0 : W0 ∈ Set.range (φ C) := range_union _ (fun _ h => h.1)
  have hW0Z : W0 ⊆ Z := Set.sUnion_subset fun _ h => h.2
  by_cases heq : W0 = Z
  · rw [← heq]; exact hW0
  obtain ⟨x, hxZ, hxW⟩ := Set.not_subset.1 (fun h => heq (le_antisymm hW0Z h))
  let p : Idx C := ⟨(Z, x), fun W hW hxW' hWZ =>
    hxW (Set.mem_sUnion.2 ⟨W, ⟨hW, hWZ⟩, hxW'⟩)⟩
  exact (hZ p hxZ subset_rfl).elim

lemma range_sub_sint {Z : Set C} (hZ : Z ∈ Set.range (φ C)) : Z ∈ Sint C :=
  fun p hx hsub => p.2 Z hZ hx hsub


variable (C) in
def D : WidePullbackShape (Idx C) ⥤ Cat.{v, v} :=
  WidePullbackShape.wideCospan (Cat.of (Fam (Set.univ : Set (Set C))))
    (fun p => Cat.of (Fam (U C p)))
    (fun p => (inclF (fun _ _ => trivial : U C p ⊆ Set.univ)).toCatHom)

variable (C) in
def cone : Cone (D C) :=
  WidePullbackShape.mkCone (X := Cat.of (Fam (Sint C)))
    (inclF (fun _ _ => trivial : Sint C ⊆ Set.univ)).toCatHom
    (fun p => (inclF (fun _ h => h p : Sint C ⊆ U C p)).toCatHom) (fun _ => rfl)

lemma hw (s : Cone (D C)) (p : Idx C) (t : s.pt) :
    ((s.π.app none).toFunctor.obj t).1 = ((s.π.app (some p)).toFunctor.obj t).1 := by
  have := congrArg (fun F : s.pt ⟶ (D C).obj none => (F.toFunctor.obj t).1)
    (s.w (WidePullbackShape.Hom.term p))
  exact this.symm

def liftF (s : Cone (D C)) : s.pt ⥤ Fam (Sint C) where
  obj t := ⟨((s.π.app none).toFunctor.obj t).1, fun p => by
    rw [hw s p t]; exact ((s.π.app (some p)).toFunctor.obj t).2⟩
  map f := homOfLE (show ((s.π.app none).toFunctor.obj _).1 ⊆ ((s.π.app none).toFunctor.obj _).1
    from leOfHom ((s.π.app none).toFunctor.map f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

lemma homs_eq {β : Type v} {𝓖 : Set (Set β)} {Z W : Fam 𝓖} (f g : Z ⟶ W) : f = g :=
  Subsingleton.elim _ _

def coneIsLimit : IsLimit (cone C) where
  lift s := Cat.Hom.ofFunctor (liftF s)
  fac s j := by
    apply Cat.ext
    cases j with
    | none => exact CategoryTheory.Functor.ext (fun t => Subtype.ext rfl) (fun _ _ _ => homs_eq _ _)
    | some p =>
      exact CategoryTheory.Functor.ext (fun t => Subtype.ext (hw s p t)) (fun _ _ _ => homs_eq _ _)
  uniq s m hm := by
    apply Cat.ext
    exact CategoryTheory.Functor.ext (fun t => Subtype.ext
      (congrArg (fun F : s.pt ⟶ (D C).obj none => (F.toFunctor.obj t).1) (hm none)))
      (fun _ _ _ => homs_eq _ _)

def Φ : C ⥤ Fam (Sint C) where
  obj z := ⟨φ C z, range_sub_sint ⟨z, rfl⟩⟩
  map f := homOfLE (φ_le.2 ⟨f⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

lemma Φ_isEquivalence [HasColimitsOfSize.{v, v} C] : (Φ (C := C)).IsEquivalence where
  faithful := ⟨fun {_ _ f g} _ => thin f g⟩
  full := ⟨fun {_ _} f => ⟨(φ_le.1 (leOfHom f)).some, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun Z => by
    obtain ⟨z, hz⟩ := sint_sub Z.2
    exact ⟨z, ⟨eqToIso (Subtype.ext hz)⟩⟩⟩

end OMA.MO307561

open OMA.MO307561 in
theorem OMA.solution : type_of% @OMA.S_mo_307561.main := by
  intro C _ hC
  obtain ⟨κ, _, hκ⟩ := hC.exists_cardinal
  have := hκ.toHasColimitsOfSize
  have hE := Φ_isEquivalence (C := C)
  let hL : HasLimit (D C) := HasLimit.mk ⟨cone C, coneIsLimit⟩
  refine ⟨WidePullbackShape (Idx C), inferInstance, D C, hL, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · intro j
    cases j with
    | none => exact isLFP good_univ
    | some p => exact isLFP (good_U C p)
  · intro i j f
    match i, j, f with
    | _, _, WidePullbackShape.Hom.id j => exact ⟨⟨⟨𝟭 _, ⟨Adjunction.id⟩⟩⟩, fun X h => h⟩
    | _, _, WidePullbackShape.Hom.term p => exact inclF_finitary (good_U C p) good_univ (fun _ _ => trivial)
  · exact (Φ (C := C)).asEquivalence.trans
      (Cat.equivOfIso (IsLimit.conePointUniqueUpToIso coneIsLimit (limit.isLimit (D C))))
