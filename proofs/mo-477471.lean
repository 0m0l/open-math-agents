import OMAStatements.S_mo_477471
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open CategoryTheory.Limits TopologicalSpace
universe u
namespace OMA_Helpers
noncomputable section
open GrpObj Set

variable {B : Scheme.{u}} {S G : Over B} [GrpObj G]
abbrev tr (g : S ⟶ G) : S ⊗ G ⟶ S ⊗ G :=
  lift (fst _ _) (snd _ _ * (fst _ _ ≫ g))

def trans (g : S ⟶ G) : S ⊗ G ≅ S ⊗ G where
  hom := tr g
  inv := tr g⁻¹
  hom_inv_id := by ext <;> simp [tr, comp_mul, comp_inv]
  inv_hom_id := by ext <;> simp [tr, comp_mul, comp_inv]

def pt (a : S.left) (g : S ⟶ G) := (lift (𝟙 S) g).left a

lemma tr_pt (a : S.left) (g h : S ⟶ G) :
    (tr h).left (pt a g) = pt a (g * h) := by
  have he : lift (𝟙 S) g ≫ tr h = lift (𝟙 S) (g * h) := by simp [tr, comp_mul]
  exact congrArg (fun f : S ⟶ S ⊗ G => f.left a) he

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K]

lemma points (s : Spec (.of K) ⟶ Spec (.of k)) (a : Spec (.of K))
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] :
    ∀ x ∈ closedPoints (Over.mk s ⊗ X).left, ∃ g : Over.mk s ⟶ X, pt a g = x := by
  intro x hx
  let f := pullback.fst s X.hom
  let t := pointOfClosedPoint f x hx
  let q : Over.mk s ⟶ Over.mk s ⊗ X := Over.homMk t (by
    change t ≫ f ≫ s = s
    rw [← Category.assoc]
    rw [show t ≫ f = 𝟙 _ from pointOfClosedPoint_comp _ _ _, Category.id_comp])
  refine ⟨q ≫ snd _ _, ?_⟩
  have h : lift (𝟙 (Over.mk s)) (q ≫ snd _ _) = q := by
    ext
    · simp
      exact (show t ≫ f = 𝟙 _ from pointOfClosedPoint_comp _ _ _).symm
    · simp
  unfold pt
  rw [h]
  exact pointOfClosedPoint_apply _ _ _ _

omit [GrpObj G] in
lemma pteval (a : S.left) (g : S ⟶ G) : (snd S G).left (pt a g) = g.left a :=
  congrArg (fun f : S ⟶ G => f.left a) (lift_snd (𝟙 S) g)

lemma fiber_one (a : S.left) [Subsingleton S.left] (G : Over B) [GrpObj G]
    (x : (S ⊗ G).left) (hx : (snd S G).left x = (snd S G).left (pt a (1 : S ⟶ G))) :
    x = pt a (1 : S ⟶ G) := by
  rw [pteval] at hx
  let f := (snd S G).left
  let g := (1 : S ⟶ G).left
  obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x a hx
  let Y := Over.mk (pullback.fst f g ≫ (S ⊗ G).hom)
  let t : Y ⟶ S ⊗ G := Over.homMk (pullback.fst f g)
  let u : Y ⟶ S := Over.homMk (pullback.snd f g) (by
    change _ = pullback.fst f g ≫ (S ⊗ G).hom
    rw [← Over.w (snd S G)]
    rw [← Category.assoc, show pullback.fst f g ≫ (snd S G).left =
      pullback.snd f g ≫ (1 : S ⟶ G).left from pullback.condition, Category.assoc, Over.w])
  have ht : t = (t ≫ fst S G) ≫ lift (𝟙 S) (1 : S ⟶ G) := by
    have hh : t ≫ snd S G = u ≫ (1 : S ⟶ G) := Over.OverMorphism.ext pullback.condition
    ext <;> simp [hh, comp_one]
  rw [← hz]
  change t.left z = _
  conv_lhs => rw [ht]
  exact congrArg (lift (𝟙 S) (1 : S ⟶ G)).left (Subsingleton.elim _ a)

-- The generic point forces the whole component to descend when the fiber at e is a singleton.
lemma descend {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober X]
    (p : X → Y) (hp : Continuous p) (hc : IsClosedMap p) (hg : GeneralizingMap p)
    (hs : Function.Surjective p) {C : Set X} (ho : IsClopen C) (hi : IsIrreducible C)
    (e : X) (he : e ∈ C) (hf : ∀ x, p x = p e → x = e) :
    IsClopen (p '' C) ∧ p ⁻¹' (p '' C) = C := by
  have hd : p '' Cᶜ = (p '' C)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨z,hz,hzx⟩
      have h := hi.isGenericPoint_genericPoint ho.1
      have h1 := (h.specializes hz).map hp
      rw [hzx] at h1
      obtain ⟨w, hw, hw'⟩ := hg h1
      have h2 : p e ∈ p '' Cᶜ := by
        apply ((h.specializes he).map hp).mem_closed (hc _ ho.2.isClosed_compl)
        exact ⟨w, hw.mem_open ho.1.isOpen_compl hx, hw'⟩
      obtain ⟨v,hv,hv'⟩ := h2
      exact hv (hf v hv' ▸ he)
    · intro hy
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨x, fun hx => hy ⟨x,hx,rfl⟩, rfl⟩
  refine ⟨⟨hc _ ho.1, isClosed_compl_iff.mp (hd ▸ hc _ ho.2.isClosed_compl)⟩, ?_⟩
  exact subset_antisymm (fun x hx => by
    by_contra hn
    exact (show p x ∈ (p '' C)ᶜ from hd ▸ mem_image_of_mem p hn) hx) (subset_preimage_image _ _)

lemma localU (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ IsIrreducible U := by
  obtain ⟨_, ⟨V,hV,rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  have : NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  let y : V := ⟨x,hx⟩
  let U := (⋃₀ (irreducibleComponents V \ {irreducibleComponent y}))ᶜ
  have h : IsOpen U := by
    refine (show IsClosed (⋃₀ (irreducibleComponents V \ {irreducibleComponent y})) from ?_).isOpen_compl
    rw [sUnion_eq_biUnion]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hi : IsIrreducible U := by
    rw [← isIrreducible_iff_closure, show closure U = irreducibleComponent y from
      closure_sUnion_irreducibleComponents_sdiff_singleton TopologicalSpace.NoetherianSpace.finite_irreducibleComponents _ (irreducibleComponent_mem_irreducibleComponents y)]
    exact isIrreducible_irreducibleComponent
  exact ⟨_, V.2.isOpenMap_subtype_val U h, hi.image _ continuous_subtype_val.continuousOn⟩

-- Irreducible open neighborhoods at closed points make the closure of U open.
lemma clopen_piece {X : Type u} [TopologicalSpace X] [QuasiSober X] [JacobsonSpace X]
    (e : X) (h : ∀ x : X, x = e ∨ x ∈ closedPoints X →
      ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U) :
    ∃ C : Set X, IsClopen C ∧ IsIrreducible C ∧ e ∈ C := by
  obtain ⟨U,hu,hi,he⟩ := h e (.inl rfl)
  refine ⟨closure U, ⟨isClosed_closure, ?_⟩, hi.closure, subset_closure he⟩
  rw [← interior_eq_iff_isOpen]
  apply subset_antisymm interior_subset
  intro x hx
  by_contra hn
  obtain ⟨z,⟨hz,hz'⟩,hzc⟩ := nonempty_inter_closedPoints
    (show (closure U ∩ (interior (closure U))ᶜ).Nonempty from ⟨x,hx,hn⟩)
    (isClosed_closure.inter isOpen_interior.isClosed_compl).isLocallyClosed
  obtain ⟨V,hv,hj,hzv⟩ := h z (.inr hzc)
  obtain ⟨y,hyv,hyu⟩ := (mem_closure_iff.mp hz) V hv hzv
  apply hz'
  apply interior_maximal _ hv hzv
  intro w hw
  have hg := hj.isGenericPoint_genericPoint_closure
  exact (hg.specializes (subset_closure hw)).mem_closed isClosed_closure
    (subset_closure ((hg.specializes (subset_closure hyv)).mem_open hu hyu))

variable (s : Spec (.of K) ⟶ Spec (.of k)) (a : Spec (.of K))
    (F : Over (Spec (.of k))) [GrpObj F] [LocallyOfFiniteType F.hom]

omit [GrpObj F] [IsAlgClosed K] in
lemma jac : JacobsonSpace (Over.mk s ⊗ F).left := by
  change JacobsonSpace ↑(pullback s F.hom)
  exact LocallyOfFiniteType.jacobsonSpace (pullback.fst s F.hom)

lemma trOpen (g : S ⟶ G) : IsOpenMap (tr g).left := by
  let t := (Over.forget B).mapIso (trans g)
  exact t.hom.isOpenMap

set_option maxHeartbeats 800000 in
lemma geo :
    ∃ C : Set (Over.mk s ⊗ F).left, IsClopen C ∧ IsIrreducible C ∧
      pt a (1 : Over.mk s ⟶ F) ∈ C := by
  have := jac s F
  have : IsLocallyNoetherian (Over.mk s ⊗ F).left := by
    change IsLocallyNoetherian (pullback s F.hom)
    infer_instance
  let e := pt a (1 : Over.mk s ⟶ F)
  obtain ⟨U,hu,hi⟩ := localU _ e
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints hi.1 hu.isLocallyClosed
  obtain ⟨g,rfl⟩ := points s a F z hzc
  apply clopen_piece
  intro x hx
  obtain ⟨h,rfl⟩ : ∃ h : Over.mk s ⟶ F, pt a h = x := by
    rcases hx with rfl | hx
    · exact ⟨1,rfl⟩
    · exact points s a F x hx
  let f := g⁻¹ * h
  refine ⟨_, trOpen f U hu, hi.image _ (tr f).left.continuous.continuousOn, pt a g,hz,?_⟩
  rw [tr_pt]
  simp [f]

lemma detect (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] {V : Set X.left} (ho : IsOpen V)
    (h : ∀ g : Over.mk s ⟶ X, g.left a ∈ V) : ∀ x, x ∈ V := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.fst s X.hom)
  intro x
  by_contra hx
  let f := pullback.snd s X.hom
  obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := X.hom)
    a x (Subsingleton.elim _ _)
  have hn : (f ⁻¹' Vᶜ).Nonempty := ⟨y,by simpa [f,hy] using hx⟩
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints hn
    (ho.isClosed_compl.preimage f.continuous).isLocallyClosed
  obtain ⟨g,rfl⟩ := points s a X z hzc
  exact hz (show (snd (Over.mk s) X).left (pt a g) ∈ V by rw [pteval]; exact h g)

lemma factor {G H X : Over B} (i : H ⟶ G) [IsOpenImmersion i.left] (f : X ⟶ G)
    (h : range f.left ⊆ range i.left) : ∃ t : X ⟶ H, t ≫ i = f := by
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left f.left h) ?_, ?_⟩
  · rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]
  · apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _

-- The difference map on an affine neighborhood factors through this isomorphism.
def shear (g : S ⟶ G) : S ⊗ G ≅ S ⊗ G where
  hom := lift (fst _ _) ((fst _ _ ≫ g)⁻¹ * snd _ _)
  inv := lift (fst _ _) ((fst _ _ ≫ g) * snd _ _)
  hom_inv_id := by ext <;> simp [comp_mul]
  inv_hom_id := by ext <;> simp [comp_mul, comp_inv]

set_option maxHeartbeats 800000 in
omit [IsAlgClosed K] [LocallyOfFiniteType F.hom] in
lemma bound {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (i : X ⟶ F) [IsOpenImmersion i.left] :
    ∃ V : Set F.left, IsCompact V ∧ IsOpen V ∧
      ∀ g h : Over.mk s ⟶ F, g.left a ∈ range i.left → h.left a ∈ range i.left →
      (g⁻¹ * h).left a ∈ V := by
  let m := (X ◁ i) ≫ (shear i).hom ≫ snd X F
  have h1 : IsOpenImmersion (X ◁ i).left := by
    change IsOpenImmersion (pullback.map X.hom X.hom X.hom F.hom (𝟙 _) i.left (𝟙 _) (by simp) (by simp))
    infer_instance
  have h2 : IsOpenMap (shear i).hom.left := ((Over.forget _).mapIso (shear i)).hom.isOpenMap
  have h3 : UniversallyOpen (snd X F).left := by
    change UniversallyOpen (pullback.snd X.hom F.hom)
    infer_instance
  have ho : IsOpenMap m.left :=
    ((snd X F).left.isOpenMap.comp h2).comp (X ◁ i).left.isOpenEmbedding.isOpenMap
  have : CompactSpace (X ⊗ X).left := by
    change CompactSpace ↑(pullback X.hom X.hom)
    infer_instance
  refine ⟨_, isCompact_range m.left.continuous, ho.isOpen_range, ?_⟩
  intro g h hg hh
  obtain ⟨g',hg'⟩ := factor i g (range_subset_iff.mpr fun x => Subsingleton.elim a x ▸ hg)
  obtain ⟨h',hh'⟩ := factor i h (range_subset_iff.mpr fun x => Subsingleton.elim a x ▸ hh)
  have he : lift g' h' ≫ m = g⁻¹ * h := by
    simp [m,shear,comp_mul,comp_inv,hg',hh']
  exact ⟨(lift g' h').left a, congrArg (fun t : Over.mk s ⟶ F => t.left a) he⟩

set_option maxHeartbeats 800000 in
lemma compactD
    (D : Set F.left) (hd : IsClopen D)
    (hi : IsIrreducible ((snd (Over.mk s) F).left ⁻¹' D))
    (he : (1 : Over.mk s ⟶ F).left a ∈ D) : IsCompact D := by
  let p := (snd (Over.mk s) F).left
  let b := (1 : Over.mk s ⟶ F).left a
  obtain ⟨_, ⟨W,hW,rfl⟩, hb, -⟩ :=
    F.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ b) isOpen_univ
  let U : F.left.Opens := W
  let X := Over.mk (U.ι ≫ F.hom)
  let i : X ⟶ F := Over.homMk U.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ F.hom))
  have : CompactSpace X.left := isCompact_iff_compactSpace.mp hW.isCompact
  obtain ⟨V,hv,hvo,hm⟩ := bound s a F i
  apply hv.of_isClosed_subset hd.1
  have hi' : b ∈ range i.left := by rw [show range i.left = ↑U from Scheme.Opens.range_ι U]; exact hb
  have ho : IsOpen (range i.left) := i.left.isOpenEmbedding.isOpen_range
  have := jac s F
  have hall : ∀ x, x ∈ Dᶜ ∪ V := by
    apply detect s a F (hd.1.isOpen_compl.union hvo)
    intro g
    by_cases hg : g.left a ∈ D
    · right
      -- Find u in the neighborhood with u * g⁻¹ also in the neighborhood.
      let f := (tr g⁻¹).left
      have h1 : (p ⁻¹' D ∩ p ⁻¹' range i.left).Nonempty :=
        ⟨pt a 1, by rw [mem_preimage, show p (pt a 1) = b from pteval _ _]; exact he,
          by rw [mem_preimage, show p (pt a 1) = b from pteval _ _]; exact hi'⟩
      have h2 : (p ⁻¹' D ∩ f ⁻¹' (p ⁻¹' range i.left)).Nonempty := by
        refine ⟨pt a g, ?_, ?_⟩
        · change (snd (Over.mk s) F).left (pt a g) ∈ D
          rwa [pteval]
        · change (snd (Over.mk s) F).left ((tr g⁻¹).left (pt a g)) ∈ range i.left
          rw [tr_pt, mul_inv_cancel, pteval]
          exact hi'
      have hpo := ho.preimage p.continuous
      have hn := hi.2 _ _ hpo (hpo.preimage f.continuous) h1 h2
      obtain ⟨z,⟨-,hz,hz'⟩,hzc⟩ := nonempty_inter_closedPoints hn
        (((hd.2.preimage p.continuous).inter (hpo.inter
          (hpo.preimage f.continuous)))).isLocallyClosed
      obtain ⟨u,rfl⟩ := points s a F z hzc
      change (snd (Over.mk s) F).left (pt a u) ∈ range i.left at hz
      change (snd (Over.mk s) F).left ((tr g⁻¹).left (pt a u)) ∈ range i.left at hz'
      rw [pteval] at hz
      rw [tr_pt,pteval] at hz'
      simpa only [_root_.mul_inv_rev, _root_.inv_inv, _root_.mul_assoc, _root_.inv_mul_cancel, _root_.mul_one] using
        hm (u * g⁻¹) u hz' hz
    · exact Or.inl hg
  exact fun x hx => (hall x).resolve_left (not_not.mpr hx)

lemma induced {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {H G : C} [GrpObj G] (i : H ⟶ G) [Mono i]
    (e : 𝟙_ C ⟶ H) (m : H ⊗ H ⟶ H) (v : H ⟶ H)
    (he : e ≫ i = η) (hm : m ≫ i = (fst _ _ ≫ i) * (snd _ _ ≫ i))
    (hv : v ≫ i = i ≫ ι) : ∃ _ : GrpObj H, IsMonHom i := by
  let : MonObj H := {
    one := e
    mul := m
    one_mul := by
      apply (cancel_mono i).mp
      simp [hm, he, comp_mul, one_eq_one, leftUnitor_hom]
    mul_one := by
      apply (cancel_mono i).mp
      simp [hm, he, comp_mul, one_eq_one, rightUnitor_hom]
    mul_assoc := by
      apply (cancel_mono i).mp
      simp [hm, comp_mul, _root_.mul_assoc] }
  let : GrpObj H := {
    inv := v
    left_inv := by
      change lift v (𝟙 H) ≫ m = toUnit H ≫ e
      apply (cancel_mono i).mp
      simp [hm, he, hv, comp_mul, GrpObj.inv_eq_inv, comp_inv, one_eq_one, comp_one]
    right_inv := by
      change lift (𝟙 H) v ≫ m = toUnit H ≫ e
      apply (cancel_mono i).mp
      simp [hm, he, hv, comp_mul, GrpObj.inv_eq_inv, comp_inv, one_eq_one, comp_one] }
  refine ⟨inferInstance, he, ?_⟩
  change m ≫ i = _
  rw [hm, Hom.mul_def]
  congr 1
  ext <;> simp

set_option maxHeartbeats 1400000 in
lemma finish (G : Over (Spec (.of k))) [GrpObj G] [LocallyOfFiniteType G.hom]
    (D : Set G.left) (hd : IsClopen D) (hc : IsCompact D) (hi : IsIrreducible D)
    (he : ∀ x, η[G].left x ∈ D)
    (hm : ∀ g h : Over.mk s ⟶ G, g.left a ∈ D → h.left a ∈ D → (g * h).left a ∈ D) :
    ∃ (H : Over (Spec (CommRingCat.of k))) (_ : GrpObj H) (i : H ⟶ G),
        IsMonHom i ∧ IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
        (∀ x : (Spec (CommRingCat.of k)),
          Set.range i.left = connectedComponent (η[G].left x)) ∧
        LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom := by
  let W : G.left.Opens := ⟨D,hd.2⟩
  let H := Over.mk (W.ι ≫ G.hom)
  let i : H ⟶ G := Over.homMk W.ι
  have hr : range i.left = D := Scheme.Opens.range_ι W
  have hj : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hj' : IsClosedImmersion i.left := .of_isPreimmersion _ (hr.symm ▸ hd.1)
  have : Mono i := by
    constructor
    intro Y f g h
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun t : Y ⟶ G => t.left) h
  have hlt : LocallyOfFiniteType H.hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ G.hom))
  have hcp : CompactSpace H.left := isCompact_iff_compactSpace.mp hc
  have hd' (x) : D = connectedComponent (η[G].left x) :=
    subset_antisymm (hi.2.isPreconnected.subset_connectedComponent (he x))
      (hd.connectedComponent_subset (he x))
  obtain ⟨e,he'⟩ := factor i η[G] (by rw [hr]; exact range_subset_iff.mpr he)
  obtain ⟨v,hv⟩ := factor i (i ≫ ι) (by
    rw [hr]
    have h : range i.left ⊆ ι[G].left ⁻¹' D := by
      rw [hr]
      apply hi.2.isPreconnected.subset_isClopen (hd.preimage ι[G].left.continuous)
      let x : Spec (.of k) := IsLocalRing.closedPoint k
      refine ⟨_,he x,?_⟩
      change (η[G] ≫ ι).left x ∈ D
      rw [GrpObj.one_inv]
      exact he x
    exact range_subset_iff.mpr fun x => h (mem_range_self x))
  have : LocallyOfFiniteType (H ⊗ H).hom := by
    change LocallyOfFiniteType (pullback.fst H.hom H.hom ≫ H.hom)
    infer_instance
  let m := (fst H H ≫ i) * (snd H H ≫ i)
  obtain ⟨m',hm'⟩ := factor i m (by
    rw [hr]
    apply range_subset_iff.mpr
    apply detect s a _ (hd.2.preimage m.left.continuous)
    intro g
    change (g ≫ m).left a ∈ D
    unfold m
    rw [comp_mul]
    apply hm <;> rw [← hr] <;> exact ⟨_,rfl⟩)
  obtain ⟨inst,hinst⟩ := induced i e m' v he' hm' hv
  exact ⟨H,inst,i,hinst,hj,hj',fun x => hr.trans (hd' x), hlt, inferInstance⟩

set_option maxHeartbeats 1200000 in
include a in
lemma build [IsIntegralHom s] :
    ∃ (H : Over (Spec (CommRingCat.of k))) (_ : GrpObj H) (i : H ⟶ F),
        IsMonHom i ∧ IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
        (∀ x : (Spec (CommRingCat.of k)),
          Set.range i.left = connectedComponent (η[F].left x)) ∧
        LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom := by
  have : Subsingleton (Over.mk s).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  obtain ⟨C,hc,hi,he⟩ := geo s a F
  let p := (snd (Over.mk s) F).left
  have hp : IsClosedMap p := by
    change IsClosedMap (pullback.snd s F.hom)
    exact (pullback.snd s F.hom).isClosedMap
  have hg : GeneralizingMap p := Flat.generalizingMap (pullback.snd s F.hom)
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := F.hom)
      a x (Subsingleton.elim _ _)
    exact ⟨y,hy⟩
  let D := p '' C
  obtain ⟨hd,hpre⟩ := descend p p.continuous hp hg hs hc hi _ he (fiber_one (S := Over.mk s) a F)
  have hpt (g : Over.mk s ⟶ F) : g.left a ∈ D ↔ pt a g ∈ C := by
    rw [← hpre, mem_preimage, show p (pt a g) = g.left a from pteval _ _]
  have h1 := (hpt 1).mpr he
  have hcomp := compactD s a F D hd (by rw [show (snd (Over.mk s) F).left ⁻¹' D = C from hpre]; exact hi) h1
  apply finish s a F D hd hcomp (hi.image p p.continuous.continuousOn)
  · intro x
    have hu : (toUnit (Over.mk s)).left a = x := Subsingleton.elim _ _
    rw [← hu]
    exact h1
  · intro g h hg' hh
    rw [hpt, ← tr_pt]
    have hsub : C ⊆ (tr h).left ⁻¹' C := by
      apply hi.2.isPreconnected.subset_isClopen (hc.preimage (tr h).left.continuous)
      refine ⟨_,he,?_⟩
      rw [mem_preimage, tr_pt, _root_.one_mul]
      exact (hpt h).mp hh
    exact hsub ((hpt g).mp hg')

end
end OMA_Helpers

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_477471.main := by
  intro k _ X G _ _ _ _
  let K := AlgebraicClosure k
  let s := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : IsIntegralHom s := by
    unfold s
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral
  exact OMA_Helpers.build s (IsLocalRing.closedPoint K) G
