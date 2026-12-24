import OMAStatements.S_mo_242568

open OMA.S_mo_242568 CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace OMA.P_mo_242568

universe u v w

lemma unit_natural {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) :
    f ≫ unit Y = unit X ≫ U.map (A.map f) :=
  identityToΓSpec.naturality f

lemma factor_affine (X : LocallyRingedSpace.{u}) (R : CommRingCat.{u})
    (f : X ⟶ U.obj (Spec R)) :
    ∃! g : A.obj X ⟶ Spec R, unit X ≫ U.map g = f := by
  let adj := ΓSpec.locallyRingedSpaceAdjunction
  let e := adj.homEquiv X (op R)
  have he (k : LocallyRingedSpace.Γ.rightOp.obj X ⟶ op R) :
      e k = unit X ≫ U.map (Scheme.Spec.map k) :=
    adj.homEquiv_unit X (op R) k
  let f₀ : X ⟶ Spec.toLocallyRingedSpace.obj (op R) := f
  refine ⟨Scheme.Spec.map (e.symm f₀), ?_, ?_⟩
  · exact (he (e.symm f₀)).symm.trans (e.apply_symm_apply f₀)
  · intro g hg
    obtain ⟨k, rfl⟩ := Scheme.Spec.map_surjective g
    have H : e k = f₀ := (he k).trans hg
    exact congrArg (fun l : _ ⟶ op R => Scheme.Spec.map l) ((e.symm_apply_apply k).symm.trans
      (congrArg e.symm H))

lemma unit_local (X : LocallyRingedSpace.{u}) (h : LocalSpace X) : Universal (unit X) := by
  obtain ⟨x, hx⟩ := h
  have hs (z : A.obj X) : z ⤳ (unit X).base x := by
    let p : PrimeSpectrum (LocallyRingedSpace.Γ.obj (op X)) := z
    change p ⤳ X.toΓSpecFun x
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change p.asIdeal ≤ (X.toΓSpecFun x).asIdeal
    intro r hr
    by_contra hn
    have hxr := (X.toRingedSpace.mem_top_basicOpen r x).mpr
      ((X.notMem_prime_iff_unit_in_stalk r x).mp hn)
    exact p.asIdeal.notMem_of_isUnit
      (X.toRingedSpace.isUnit_of_isUnit_germ ⊤ r fun y _ =>
        (X.toRingedSpace.mem_top_basicOpen r y).mp
          ((hx y).mem_open (X.toRingedSpace.basicOpen r).isOpen hxr)) hr
  intro T f
  let C := T.affineOpenCover
  let i := C.idx (f.base x)
  let a := C.f i
  let b := U.map a
  have hb : IsOpen (Set.range b.base) := (show IsOpenImmersion a from C.map_prop i).base_open.isOpen_range
  have hbx : f.base x ∈ Set.range b.base := C.covers (f.base x)
  haveI : LocallyRingedSpace.IsOpenImmersion b := C.map_prop i
  have hr : Set.range f.base ⊆ Set.range b.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hx y).map f.base.hom.continuous).mem_open hb hbx
  let f' := LocallyRingedSpace.IsOpenImmersion.lift b f hr
  have hf' : f' ≫ b = f := LocallyRingedSpace.IsOpenImmersion.lift_fac b f hr
  obtain ⟨g, hg, hu⟩ := factor_affine X (C.X i) f'
  refine ⟨g ≫ a, ?_, ?_⟩
  · change unit X ≫ U.map (g ≫ a) = f
    rw [U.map_comp, ← Category.assoc, hg]
    exact hf'
  · intro k hk
    have hkx : (U.map k).base ((unit X).base x) = f.base x :=
      congrArg (fun q : X ⟶ U.obj T => q.base x) hk
    have hkr : Set.range (U.map k).base ⊆ Set.range b.base := by
      rintro _ ⟨z, rfl⟩
      exact ((hs z).map (U.map k).base.hom.continuous).mem_open hb (hkx ▸ hbx)
    let k' := IsOpenImmersion.lift a k hkr
    have hk' : k' ≫ a = k := IsOpenImmersion.lift_fac a k hkr
    have he : unit X ≫ U.map k' = f' := by
      rw [← cancel_mono b, Category.assoc, hf']
      change unit X ≫ U.map k' ≫ U.map a = f
      rw [← U.map_comp, hk', hk]
    rw [← hk', hu k' he]

lemma unit_unique {X : LocallyRingedSpace.{u}} {Y T : Scheme.{u}} {η : X ⟶ U.obj Y}
    (h : Universal η) {f g : Y ⟶ T} (e : η ≫ U.map f = η ≫ U.map g) : f = g := by
  obtain ⟨k, _, hu⟩ := h T (η ≫ U.map g)
  exact (hu f e).trans (hu g rfl).symm

lemma limit_criterion (X : LocallyRingedSpace.{u}) : Schemifiable X ↔
    ∃ c : Cone (tests X), Nonempty (IsLimit c) ∧
      ∃ S : Scheme.{u}, Nonempty (c.pt ≅ U.obj S) := by
  classical
  let base : Cone (tests X) := ⟨X, ⟨fun j => j.hom, fun i j f => by
    change 𝟙 X ≫ j.hom = i.hom ≫ U.map f.right
    rw [Category.id_comp]
    exact (StructuredArrow.w f).symm⟩⟩
  constructor
  · rintro ⟨Y, η, h⟩
    let g (j : StructuredArrow X U) := (h j.right j.hom).choose
    have hg (j : StructuredArrow X U) : η ≫ U.map (g j) = j.hom :=
      (h j.right j.hom).choose_spec.1
    let c : Cone (tests X) := ⟨U.obj Y, ⟨fun j => U.map (g j), by
      intro i j f
      change 𝟙 (U.obj Y) ≫ U.map (g j) = U.map (g i) ≫ U.map f.right
      rw [Category.id_comp]
      change U.map (g j) = U.map (g i) ≫ U.map f.right
      rw [← U.map_comp]
      congr 1
      apply unit_unique h
      rw [hg, U.map_comp, ← Category.assoc, hg, StructuredArrow.w]⟩⟩
    refine ⟨c, ⟨?_⟩, Y, ⟨Iso.refl _⟩⟩
    let j₀ := StructuredArrow.mk η
    have h₀ : g j₀ = 𝟙 Y := unit_unique h (by rw [hg, U.map_id, Category.comp_id]; rfl)
    have hπ : c.π.app j₀ = 𝟙 (U.obj Y) := congrArg (fun m : Y ⟶ Y => U.map m) h₀ |>.trans (U.map_id Y)
    refine ⟨fun s => s.π.app j₀, ?_, ?_⟩
    · intro s j
      have e := s.w (StructuredArrow.homMk (f := j₀) (f' := j) (g j) (hg j))
      exact e
    · intro s m hm
      have H := hm j₀
      change m ≫ c.π.app j₀ = s.π.app j₀ at H
      rw [hπ] at H
      exact (Category.comp_id m).symm.trans H
  · rintro ⟨c, ⟨hc⟩, Y, ⟨e⟩⟩
    let η : X ⟶ U.obj Y := hc.lift base ≫ e.hom
    let j₀ := StructuredArrow.mk η
    let p₀ : c.pt ⟶ U.obj Y := c.π.app j₀
    have fac (Z : Scheme.{u}) (f : X ⟶ U.obj Z) :
        η ≫ (e.inv ≫ (c.π.app (StructuredArrow.mk f) : c.pt ⟶ U.obj Z)) = f := by
      change (hc.lift base ≫ e.hom) ≫ (e.inv ≫
        (c.π.app (StructuredArrow.mk f) : c.pt ⟶ U.obj Z)) = f
      rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
      exact hc.fac base (StructuredArrow.mk f)
    have h₀ : p₀ ≫ e.inv = 𝟙 c.pt := by
      apply hc.hom_ext
      intro l
      let p : c.pt ⟶ U.obj l.right := c.π.app l
      let k : Y ⟶ l.right := U.preimage (e.inv ≫ p)
      have hk : η ≫ U.map k = l.hom := by
        change η ≫ U.map (U.preimage (e.inv ≫ p)) = l.hom
        rw [U.map_preimage]
        change (hc.lift base ≫ e.hom) ≫ (e.inv ≫ p) = l.hom
        rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
        exact hc.fac base l
      have hw : p₀ ≫ U.map k = p :=
        c.w (StructuredArrow.homMk (f := j₀) (f' := l) k hk)
      change p₀ ≫ U.map (U.preimage (e.inv ≫ p)) = p at hw
      rw [U.map_preimage] at hw
      change (p₀ ≫ e.inv) ≫ p = 𝟙 c.pt ≫ p
      rw [Category.assoc, Category.id_comp]
      exact hw
    have h₁ : p₀ = e.hom := (cancel_mono e.inv).mp (h₀.trans e.hom_inv_id.symm)
    refine ⟨Y, η, ?_⟩
    intro T f
    let j := StructuredArrow.mk f
    let p : c.pt ⟶ U.obj T := c.π.app j
    refine ⟨U.preimage (e.inv ≫ p), ?_, ?_⟩
    · change η ≫ U.map (U.preimage (e.inv ≫ p)) = f
      rw [U.map_preimage]
      exact fac T f
    · intro g hg
      apply U.map_injective
      rw [U.map_preimage]
      have hw : p₀ ≫ U.map g = p :=
        c.w (StructuredArrow.homMk (f := j₀) (f' := j) g hg)
      rw [← hw, h₁, ← Category.assoc, e.inv_hom_id, Category.id_comp]

section

variable {J : Type w} [Category.{v} J] {D : J ⥤ LocallyRingedSpace.{u}}
  {c : Cocone D}

noncomputable def comparison (d : Cocone (D ⋙ A)) : Cocone D where
  pt := U.obj d.pt
  ι :=
    { app := fun j => unit (D.obj j) ≫ U.map (d.ι.app j)
      naturality := fun i j f => by
        change D.map f ≫ (unit (D.obj j) ≫ U.map (d.ι.app j)) =
          (unit (D.obj i) ≫ U.map (d.ι.app i)) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, unit_natural, Category.assoc, ← U.map_comp]
        have hw : A.map (D.map f) ≫ d.ι.app j = d.ι.app i := d.w f
        rw [hw] }

noncomputable def reflectLegs (h : ∀ j, Universal (unit (D.obj j))) {Y : Scheme.{u}}
    (η : c.pt ⟶ U.obj Y) (j : J) : A.obj (D.obj j) ⟶ Y :=
  (h j Y (c.ι.app j ≫ η)).choose

lemma reflectLegs_fac (h : ∀ j, Universal (unit (D.obj j))) {Y : Scheme.{u}}
    (η : c.pt ⟶ U.obj Y) (j : J) :
    unit (D.obj j) ≫ U.map (reflectLegs h η j) = c.ι.app j ≫ η :=
  (h j Y (c.ι.app j ≫ η)).choose_spec.1

lemma reflectLegs_natural (h : ∀ j, Universal (unit (D.obj j))) {Y : Scheme.{u}}
    (η : c.pt ⟶ U.obj Y) {i j : J} (l : i ⟶ j) :
    A.map (D.map l) ≫ reflectLegs h η j = reflectLegs h η i := by
  refine unit_unique (h i) ?_
  have hw : D.map l ≫ c.ι.app j = c.ι.app i := c.w l
  rw [U.map_comp, ← Category.assoc, ← unit_natural, Category.assoc,
    reflectLegs_fac, reflectLegs_fac, ← Category.assoc, hw]

noncomputable def reflectCocone (h : ∀ j, Universal (unit (D.obj j))) {Y : Scheme.{u}}
    (η : c.pt ⟶ U.obj Y) : Cocone (D ⋙ A) where
  pt := Y
  ι :=
    { app := reflectLegs h η
      naturality := fun i j l =>
        (reflectLegs_natural h η l).trans
          (Category.comp_id (reflectLegs h η i)).symm }

lemma compatible (hc : IsColimit c) (h : ∀ j, Universal (unit (D.obj j)))
    {Y T : Scheme.{u}} (η : c.pt ⟶ U.obj Y) (f : c.pt ⟶ U.obj T)
    (p : ∀ j, A.obj (D.obj j) ⟶ Y) (q : ∀ j, A.obj (D.obj j) ⟶ T)
    (hp : ∀ j, unit (D.obj j) ≫ U.map (p j) = c.ι.app j ≫ η)
    (hq : ∀ j, unit (D.obj j) ≫ U.map (q j) = c.ι.app j ≫ f)
    (g : Y ⟶ T) : η ≫ U.map g = f ↔ ∀ j, p j ≫ g = q j := by
  constructor
  · intro hg j
    refine unit_unique (h j) ?_
    rw [U.map_comp, ← Category.assoc, hp, Category.assoc, hg, hq]
  · intro hg
    apply hc.hom_ext
    intro j
    change (c.ι.app j : D.obj j ⟶ c.pt) ≫ (η ≫ U.map g) = c.ι.app j ≫ f
    rw [← Category.assoc, ← hp, Category.assoc, ← U.map_comp, hg, hq]

lemma colimit_to_universal (hc : IsColimit c) (h : ∀ j, Universal (unit (D.obj j)))
    (d : Cocone (D ⋙ A)) (hd : IsColimit d) :
    ∃ η : c.pt ⟶ U.obj d.pt, Universal η ∧
      ∀ j, c.ι.app j ≫ η = unit (D.obj j) ≫ U.map (d.ι.app j) := by
  let η : c.pt ⟶ U.obj d.pt := hc.desc (comparison d)
  have he j : c.ι.app j ≫ η = unit (D.obj j) ≫ U.map (d.ι.app j) :=
    hc.fac (comparison d) j
  refine ⟨η, ?_, he⟩
  intro T f
  let s := reflectCocone h f
  obtain ⟨g, hg, hu⟩ := hd.existsUnique s
  have H (l : d.pt ⟶ T) : η ≫ U.map l = f ↔ ∀ j, d.ι.app j ≫ l = s.ι.app j :=
    compatible hc h η f (fun j => d.ι.app j) (reflectLegs h f)
      (fun j => (he j).symm) (reflectLegs_fac h f) l
  exact ⟨g, (H g).mpr hg, fun l hl => hu l ((H l).mp hl)⟩

lemma universal_to_colimit (hc : IsColimit c) (h : ∀ j, Universal (unit (D.obj j)))
    {Y : Scheme.{u}} (η : c.pt ⟶ U.obj Y) (hη : Universal η) :
    HasColimit (D ⋙ A) := by
  let d := reflectCocone h η
  refine HasColimit.mk ⟨d, IsColimit.ofExistsUnique ?_⟩
  intro s
  let f : c.pt ⟶ U.obj s.pt := hc.desc (comparison s)
  obtain ⟨g, hg, hu⟩ := hη s.pt f
  have H (l : Y ⟶ s.pt) : η ≫ U.map l = f ↔ ∀ j, d.ι.app j ≫ l = s.ι.app j :=
    compatible hc h η f (reflectLegs h η) (fun j => s.ι.app j)
      (reflectLegs_fac h η) (fun j => (hc.fac (comparison s) j).symm) l
  exact ⟨g, (H g).mp hg, fun l hl => hu l ((H l).mpr hl)⟩

lemma colimit_criterion (D : J ⥤ LocallyRingedSpace.{u})
    (c : Cocone D) (hc : IsColimit c) (hl : ∀ j, LocalSpace (D.obj j)) :
      (Schemifiable c.pt ↔ HasColimit (D ⋙ A)) ∧
      ∀ d : Cocone (D ⋙ A), IsColimit d →
        ∃ η : c.pt ⟶ U.obj d.pt, Universal η ∧
          ∀ j, c.ι.app j ≫ η = unit (D.obj j) ≫ U.map (d.ι.app j) := by
  have h j := unit_local (D.obj j) (hl j)
  refine ⟨⟨?_, ?_⟩, colimit_to_universal hc h⟩
  · rintro ⟨Y, η, hη⟩
    exact universal_to_colimit hc h η hη
  · intro H
    obtain ⟨η, hη, _⟩ := colimit_to_universal hc h _ (colimit.isColimit (D ⋙ A))
    exact ⟨_, η, hη⟩

end

end OMA.P_mo_242568

open OMA.P_mo_242568

theorem OMA.solution : type_of% @OMA.S_mo_242568.main := by
  exact ⟨limit_criterion, unit_local, colimit_criterion⟩
