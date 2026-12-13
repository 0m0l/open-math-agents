import OMAStatements.S_mo_68728

namespace W32LS
open OMA.S_mo_68728

universe u

theorem castEq_heq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (v : P x y) : HEq (castEq hx hy v) v := by
  subst hx; subst hy; rfl

theorem castEq_eq_iff {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (v : P x y) (w : P x' y') :
    castEq hx hy v = w ↔ HEq v w := by
  subst hx; subst hy; exact ⟨fun h => heq_of_eq h, fun h => eq_of_heq h⟩

section C2
variable (C : Strict2Cat.{u})

theorem vcomp_heq {a b : C.Obj} {f g h f' g' h' : C.Hom a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {β : C.TwoCell g h} {α : C.TwoCell f g} {β' : C.TwoCell g' h'} {α' : C.TwoCell f' g'}
    (hβ : HEq β β') (hα : HEq α α') : HEq (C.str.vcomp β α) (C.str.vcomp β' α') := by
  subst hf hg hh
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  rfl

theorem hcomp_heq {a b c : C.Obj} {g g' g₁ g₁' : C.Hom b c} {f f' f₁ f₁' : C.Hom a b}
    (hg : g = g₁) (hg' : g' = g₁') (hf : f = f₁) (hf' : f' = f₁')
    {β : C.TwoCell g g'} {α : C.TwoCell f f'} {β₁ : C.TwoCell g₁ g₁'} {α₁ : C.TwoCell f₁ f₁'}
    (hβ : HEq β β₁) (hα : HEq α α₁) : HEq (C.str.hcomp β α) (C.str.hcomp β₁ α₁) := by
  subst hg hg' hf hf'
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  rfl

theorem hcomp_assoc_heq {a b c d : C.Obj} {h h' : C.Hom c d} {g g' : C.Hom b c}
    {f f' : C.Hom a b} (γ : C.TwoCell h h') (β : C.TwoCell g g') (α : C.TwoCell f f') :
    HEq (C.str.hcomp (C.str.hcomp γ β) α) (C.str.hcomp γ (C.str.hcomp β α)) :=
  (castEq_eq_iff _ _ _ _).1 (C.str.hcomp_assoc γ β α)

theorem hcomp_id1_left_heq {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoCell f g) :
    HEq (C.str.hcomp (C.str.id2 (C.str.id1 b)) α) α :=
  (castEq_eq_iff _ _ _ _).1 (C.str.hcomp_id1_left α)

theorem hcomp_id1_right_heq {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoCell f g) :
    HEq (C.str.hcomp α (C.str.id2 (C.str.id1 a))) α :=
  (castEq_eq_iff _ _ _ _).1 (C.str.hcomp_id1_right α)

end C2

section Slice
variable {C : Strict2Cat.{u}} {c : C.Obj}

theorem sliceHom_ext {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    (h1 : u.map = v.map) (h2 : HEq u.cell v.cell) : u = v := by
  obtain ⟨m, cl⟩ := u
  obtain ⟨m', cl'⟩ := v
  simp only at h1
  subst h1
  obtain rfl := eq_of_heq h2
  rfl

theorem sliceTwo_ext {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y}
    {θ θ' : LaxSliceTwoCell C c u v} (h : θ.two = θ'.two) : θ = θ' := by
  obtain ⟨t, _⟩ := θ
  obtain ⟨t', _⟩ := θ'
  simp only at h
  subst h
  rfl

theorem sliceTwo_heq {X Y : LaxSliceObj C c} {u v u' v' : LaxSliceHom C c X Y}
    (hu : u = u') (hv : v = v')
    {θ : LaxSliceTwoCell C c u v} {θ' : LaxSliceTwoCell C c u' v'}
    (h : HEq θ.two θ'.two) : HEq θ θ' := by
  subst hu hv
  exact heq_of_eq (sliceTwo_ext (eq_of_heq h))

theorem slice_id1_comp1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceId1 C c Y) u = u := by
  apply sliceHom_ext (C.str.id1_comp1 u.map)
  dsimp only [laxSliceComp1, laxSliceId1]
  have h1 : HEq (castEq rfl (C.str.comp1_assoc Y.arrow (C.str.id1 Y.dom) u.map)
      (C.str.hcomp (castEq rfl (C.str.comp1_id1 Y.arrow).symm (C.str.id2 Y.arrow))
        (C.str.id2 u.map)))
      (C.str.id2 (C.str.comp1 Y.arrow u.map)) := by
    refine HEq.trans (castEq_heq _ _ _) ?_
    refine HEq.trans (hcomp_heq C rfl (C.str.comp1_id1 Y.arrow) rfl rfl
      (castEq_heq _ _ _) HEq.rfl) ?_
    exact heq_of_eq (C.str.hcomp_id2 _ _)
  refine HEq.trans (vcomp_heq C rfl rfl ?_ h1 HEq.rfl) ?_
  · rw [C.str.id1_comp1]
  · exact heq_of_eq (C.str.id2_vcomp _)

theorem slice_comp1_id1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c u (laxSliceId1 C c X) = u := by
  apply sliceHom_ext (C.str.comp1_id1 u.map)
  dsimp only [laxSliceComp1, laxSliceId1]
  refine HEq.trans (vcomp_heq C (β' := u.cell) rfl (C.str.comp1_id1 X.arrow) ?_ ?_
    (castEq_heq _ _ _)) ?_
  · rw [C.str.comp1_id1]
  · exact HEq.trans (castEq_heq _ _ _) (hcomp_id1_right_heq C u.cell)
  · exact heq_of_eq (C.str.vcomp_id2 _)

theorem slice_comp1_assoc {X Y Z W : LaxSliceObj C c} (w : LaxSliceHom C c Z W)
    (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u = laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  apply sliceHom_ext (C.str.comp1_assoc w.map v.map u.map)
  have hL : HEq (laxSliceComp1 C c (laxSliceComp1 C c w v) u).cell
      (C.str.vcomp (C.str.vcomp (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map))
        (C.str.id2 u.map)) (C.str.hcomp v.cell (C.str.id2 u.map))) u.cell) := by
    dsimp only [laxSliceComp1]
    refine vcomp_heq C rfl rfl (by simp only [C.str.comp1_assoc]) ?_ HEq.rfl
    refine HEq.trans (castEq_heq _ _ _) ?_
    refine HEq.trans (hcomp_heq C rfl (by simp only [C.str.comp1_assoc]) rfl rfl
      (vcomp_heq C rfl rfl (C.str.comp1_assoc _ _ _).symm (castEq_heq _ _ _) HEq.rfl)
      HEq.rfl) ?_
    apply heq_of_eq
    rw [← C.str.interchange, C.str.id2_vcomp]
  have hR : HEq (laxSliceComp1 C c w (laxSliceComp1 C c v u)).cell
      (C.str.vcomp (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map)) (C.str.id2 u.map))
        (C.str.vcomp (C.str.hcomp v.cell (C.str.id2 u.map)) u.cell)) := by
    dsimp only [laxSliceComp1]
    refine vcomp_heq C rfl (C.str.comp1_assoc _ _ _).symm (by simp only [C.str.comp1_assoc])
      ?_ ?_
    · refine HEq.trans (castEq_heq _ _ _) ?_
      rw [← C.str.hcomp_id2]
      exact (hcomp_assoc_heq C _ _ _).symm
    · exact vcomp_heq C rfl rfl (C.str.comp1_assoc _ _ _).symm (castEq_heq _ _ _) HEq.rfl
  refine HEq.trans hL (HEq.trans ?_ hR.symm)
  exact heq_of_eq (C.str.vcomp_assoc _ _ _)

/-- identity 2-cell in the slice -/
def sId2 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : LaxSliceTwoCell C c u u where
  two := C.str.id2 u.map
  coh := by rw [C.str.hcomp_id2, C.str.id2_vcomp]

def sVcomp {X Y : LaxSliceObj C c} {u v w : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v w) (α : LaxSliceTwoCell C c u v) :
    LaxSliceTwoCell C c u w where
  two := C.str.vcomp β.two α.two
  coh := by
    have h1 : C.str.hcomp (C.str.id2 Y.arrow) (C.str.vcomp β.two α.two) =
        C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) β.two)
          (C.str.hcomp (C.str.id2 Y.arrow) α.two) := by
      rw [← C.str.interchange, C.str.id2_vcomp]
    rw [h1, C.str.vcomp_assoc, α.coh, β.coh]

theorem slice_hcomp_coh {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z}
    {u u' : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v v') (α : LaxSliceTwoCell C c u u') :
    C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
      (laxSliceComp1 C c v u).cell = (laxSliceComp1 C c v' u').cell := by
  have e1 : C.str.hcomp v'.cell (C.str.id2 u'.map) =
      C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) (C.str.id2 u'.map))
        (C.str.hcomp v.cell (C.str.id2 u'.map)) := by
    rw [← β.coh, ← C.str.interchange, C.str.id2_vcomp]
  have e2 : C.str.vcomp (C.str.hcomp v.cell (C.str.id2 u'.map))
      (C.str.hcomp (C.str.id2 Y.arrow) α.two) =
      C.str.vcomp (C.str.hcomp (C.str.id2 (C.str.comp1 Z.arrow v.map)) α.two)
        (C.str.hcomp v.cell (C.str.id2 u.map)) := by
    rw [← C.str.interchange, ← C.str.interchange]
    simp only [C.str.vcomp_id2, C.str.id2_vcomp]
  have e3 : C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) (C.str.id2 u'.map))
      (C.str.hcomp (C.str.id2 (C.str.comp1 Z.arrow v.map)) α.two) =
      C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two := by
    rw [← C.str.interchange, C.str.vcomp_id2, C.str.id2_vcomp]
  have key : C.str.vcomp (C.str.hcomp v'.cell (C.str.id2 u'.map)) u'.cell =
      C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two)
        (C.str.vcomp (C.str.hcomp v.cell (C.str.id2 u.map)) u.cell) := by
    rw [e1, ← α.coh, C.str.vcomp_assoc, ← C.str.vcomp_assoc (C.str.hcomp v.cell _), e2,
      C.str.vcomp_assoc, ← C.str.vcomp_assoc _ (C.str.hcomp (C.str.id2 _) α.two), e3]
  apply eq_of_heq
  refine HEq.trans ?_ (HEq.trans (heq_of_eq key.symm) ?_)
  · refine vcomp_heq C rfl (C.str.comp1_assoc _ _ _).symm (C.str.comp1_assoc _ _ _).symm
      (hcomp_assoc_heq C _ _ _).symm ?_
    exact vcomp_heq C rfl rfl (C.str.comp1_assoc _ _ _).symm (castEq_heq _ _ _) HEq.rfl
  · exact vcomp_heq C rfl rfl (C.str.comp1_assoc _ _ _) (castEq_heq _ _ _).symm HEq.rfl

def sHcomp {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z}
    {u u' : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v v') (α : LaxSliceTwoCell C c u u') :
    LaxSliceTwoCell C c (laxSliceComp1 C c v u) (laxSliceComp1 C c v' u') where
  two := C.str.hcomp β.two α.two
  coh := slice_hcomp_coh β α

end Slice

def sliceStr (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c) where
  id1 := laxSliceId1 C c
  comp1 := laxSliceComp1 C c
  id1_comp1 := slice_id1_comp1
  comp1_id1 := slice_comp1_id1
  comp1_assoc := slice_comp1_assoc
  id2 := sId2
  vcomp := sVcomp
  id2_vcomp α := sliceTwo_ext (C.str.id2_vcomp α.two)
  vcomp_id2 α := sliceTwo_ext (C.str.vcomp_id2 α.two)
  vcomp_assoc γ β α := sliceTwo_ext (C.str.vcomp_assoc γ.two β.two α.two)
  hcomp := sHcomp
  hcomp_id2 g f := sliceTwo_ext (C.str.hcomp_id2 g.map f.map)
  interchange β₂ β₁ α₂ α₁ := sliceTwo_ext (C.str.interchange β₂.two β₁.two α₂.two α₁.two)
  hcomp_id1_left {_ b} {f g} α := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_id1_comp1 f) (slice_id1_comp1 g) (hcomp_id1_left_heq C α.two))
  hcomp_id1_right {a _} {f g} α := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_comp1_id1 f) (slice_comp1_id1 g) (hcomp_id1_right_heq C α.two))
  hcomp_assoc {_ _ _ _} {h h' g g' f f'} γ β α := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_comp1_assoc h g f) (slice_comp1_assoc h' g' f')
      (hcomp_assoc_heq C γ.two β.two α.two))

section Comma
variable {C : Strict2Cat.{u}} {c : C.Obj}

theorem castEq_inj {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') {v w : P x y} (h : castEq hx hy v = castEq hx hy w) : v = w := by
  subst hx; subst hy; exact h

theorem vcomp_castEq_src {a b : C.Obj} {f f' g h : C.Hom a b} (e : f = f')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.str.vcomp β (castEq e rfl α) = castEq e rfl (C.str.vcomp β α) := by
  subst e; rfl

theorem commaHom_ext {A B D : Strict2Cat.{u}} {F : Strict2Functor A D} {G : Strict2Functor B D}
    {X Y : LaxCommaObj F G} {w w' : LaxCommaHom F G X Y}
    (h1 : w.mapLeft = w'.mapLeft) (h2 : w.mapRight = w'.mapRight)
    (h3 : HEq w.cell w'.cell) : w = w' := by
  obtain ⟨l, r, cl⟩ := w
  obtain ⟨l', r', cl'⟩ := w'
  simp only at h1 h2
  subst h1 h2
  obtain rfl := eq_of_heq h3
  rfl

theorem commaTwo_ext {A B D : Strict2Cat.{u}} {F : Strict2Functor A D} {G : Strict2Functor B D}
    {X Y : LaxCommaObj F G} {w w' : LaxCommaHom F G X Y}
    {θ θ' : LaxCommaTwoCell F G w w'} (h1 : θ.twoLeft = θ'.twoLeft)
    (h2 : θ.twoRight = θ'.twoRight) : θ = θ' := by
  obtain ⟨l, r, _⟩ := θ
  obtain ⟨l', r', _⟩ := θ'
  simp only at h1 h2
  subst h1 h2
  rfl

theorem commaTwo_heq {A B D : Strict2Cat.{u}} {F : Strict2Functor A D} {G : Strict2Functor B D}
    {X Y : LaxCommaObj F G} {w v w' v' : LaxCommaHom F G X Y}
    (hw : w = w') (hv : v = v')
    {θ : LaxCommaTwoCell F G w v} {θ' : LaxCommaTwoCell F G w' v'}
    (h1 : HEq θ.twoLeft θ'.twoLeft) (h2 : HEq θ.twoRight θ'.twoRight) : HEq θ θ' := by
  subst hw hv
  exact heq_of_eq (commaTwo_ext (eq_of_heq h1) (eq_of_heq h2))

abbrev CO (C : Strict2Cat.{u}) (c : C.Obj) :=
  LaxCommaObj (id2Functor C) (const2Functor unit2Cat.{u} C c)

abbrev CH (C : Strict2Cat.{u}) (c : C.Obj) (X Y : CO C c) :=
  LaxCommaHom (id2Functor C) (const2Functor unit2Cat.{u} C c) X Y

abbrev CT (C : Strict2Cat.{u}) (c : C.Obj) {X Y : CO C c} (w w' : CH C c X Y) :=
  LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat.{u} C c) w w'

def Φ0 (X : LaxSliceObj C c) : CO C c := ⟨X.dom, PUnit.unit, X.arrow⟩

def Ψ0 (Z : CO C c) : LaxSliceObj C c := ⟨Z.left, Z.hom⟩

def Φ1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : CH C c (Φ0 X) (Φ0 Y) :=
  ⟨u.map, PUnit.unit, castEq (P := C.TwoCell) (C.str.id1_comp1 X.arrow).symm rfl u.cell⟩

def Ψ1 {Z Z' : CO C c} (w : CH C c Z Z') : LaxSliceHom C c (Ψ0 Z) (Ψ0 Z') :=
  ⟨w.mapLeft, castEq (P := C.TwoCell) (C.str.id1_comp1 Z.hom) rfl w.cell⟩

theorem Ψ1Φ1_cell {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) :
    (Ψ1 (Φ1 u)).cell = u.cell := by
  dsimp only [Ψ1, Φ1]
  exact eq_of_heq (HEq.trans (castEq_heq _ _ _) (castEq_heq _ _ _))

theorem Ψ1Φ1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : Ψ1 (Φ1 u) = u :=
  sliceHom_ext rfl (heq_of_eq (Ψ1Φ1_cell u))

theorem Ψ1Φ1' {Z Z' : CO C c} (s : LaxSliceHom C c (Ψ0 Z) (Ψ0 Z')) :
    @Ψ1 C c Z Z' (Φ1 s) = s := Ψ1Φ1 s

theorem Φ1Ψ1 {Z Z' : CO C c} (w : CH C c Z Z') : Φ1 (Ψ1 w) = w := by
  refine commaHom_ext rfl rfl ?_
  dsimp only [Ψ1, Φ1]
  exact HEq.trans (castEq_heq _ _ _) (castEq_heq _ _ _)

theorem vcomp_hcomp_id2 {a b c' : C.Obj} {g : C.Hom b c'} {f : C.Hom a b} {h : C.Hom a c'}
    (α : C.TwoCell (C.str.comp1 g f) h) :
    C.str.vcomp α (C.str.hcomp (C.str.id2 g) (C.str.id2 f)) = α := by
  rw [C.str.hcomp_id2, C.str.vcomp_id2]

theorem coh_iff {Z Z' : CO C c} (w w' : CH C c Z Z') (θ : C.TwoCell w.mapLeft w'.mapLeft) :
    (C.str.vcomp (C.str.hcomp (C.str.id2 Z'.hom) θ) w.cell =
      C.str.vcomp w'.cell (C.str.hcomp (C.str.id2 (C.str.id1 c)) (C.str.id2 Z.hom))) ↔
    (C.str.vcomp (C.str.hcomp (C.str.id2 (Ψ0 Z').arrow) θ) (Ψ1 w).cell = (Ψ1 w').cell) := by
  have e : C.str.vcomp w'.cell (C.str.hcomp (C.str.id2 (C.str.id1 c)) (C.str.id2 Z.hom)) =
      w'.cell := vcomp_hcomp_id2 w'.cell
  have hw : HEq (Ψ1 w).cell w.cell := by dsimp only [Ψ1]; exact castEq_heq _ _ _
  have hw' : HEq (Ψ1 w').cell w'.cell := by dsimp only [Ψ1]; exact castEq_heq _ _ _
  have hv : HEq (C.str.vcomp (C.str.hcomp (C.str.id2 (Ψ0 Z').arrow) θ) (Ψ1 w).cell)
      (C.str.vcomp (C.str.hcomp (C.str.id2 Z'.hom) θ) w.cell) :=
    vcomp_heq C (C.str.id1_comp1 Z.hom).symm rfl rfl HEq.rfl hw
  constructor
  · intro h
    exact eq_of_heq (HEq.trans hv (HEq.trans (heq_of_eq (h.trans e)) hw'.symm))
  · intro h
    exact (eq_of_heq (HEq.trans hv.symm (HEq.trans (heq_of_eq h) hw'))).trans e.symm

def Φ2 {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} (θ : LaxSliceTwoCell C c u v) :
    CT C c (Φ1 u) (Φ1 v) where
  twoLeft := θ.two
  twoRight := PUnit.unit
  coh := (coh_iff (Φ1 u) (Φ1 v) θ.two).2
    ((congrArg (C.str.vcomp _) (Ψ1Φ1_cell u)).trans (θ.coh.trans (Ψ1Φ1_cell v).symm))

def Ψ2 {Z Z' : CO C c} {w w' : CH C c Z Z'} (θ : CT C c w w') :
    LaxSliceTwoCell C c (Ψ1 w) (Ψ1 w') where
  two := θ.twoLeft
  coh := (coh_iff w w' θ.twoLeft).1 θ.coh

def Φ2' {Z Z' : CO C c} {w w' : CH C c Z Z'} (θ : LaxSliceTwoCell C c (Ψ1 w) (Ψ1 w')) :
    CT C c w w' where
  twoLeft := θ.two
  twoRight := PUnit.unit
  coh := (coh_iff w w' θ.two).2 θ.coh

def kComp1 {X Y Z : CO C c} (v : CH C c Y Z) (u : CH C c X Y) : CH C c X Z :=
  Φ1 (laxSliceComp1 C c (Ψ1 v) (Ψ1 u))

def kId1 (X : CO C c) : CH C c X X := Φ1 (laxSliceId1 C c (Ψ0 X))

theorem kId1_comp1 {X Y : CO C c} (w : CH C c X Y) : kComp1 (kId1 Y) w = w := by
  unfold kComp1 kId1
  rw [Ψ1Φ1', slice_id1_comp1, Φ1Ψ1]

theorem kComp1_id1 {X Y : CO C c} (w : CH C c X Y) : kComp1 w (kId1 X) = w := by
  unfold kComp1 kId1
  rw [Ψ1Φ1', slice_comp1_id1, Φ1Ψ1]

theorem kComp1_assoc {X Y Z W : CO C c} (h : CH C c Z W) (g : CH C c Y Z) (f : CH C c X Y) :
    kComp1 (kComp1 h g) f = kComp1 h (kComp1 g f) := by
  unfold kComp1
  rw [Ψ1Φ1', Ψ1Φ1', slice_comp1_assoc]

def kId2 {X Y : CO C c} (w : CH C c X Y) : CT C c w w := Φ2' (sId2 (Ψ1 w))

def kVcomp {X Y : CO C c} {u v w : CH C c X Y} (β : CT C c v w) (α : CT C c u v) : CT C c u w :=
  Φ2' (sVcomp (Ψ2 β) (Ψ2 α))

def kHcomp {X Y Z : CO C c} {v v' : CH C c Y Z} {u u' : CH C c X Y}
    (β : CT C c v v') (α : CT C c u u') : CT C c (kComp1 v u) (kComp1 v' u') where
  twoLeft := C.str.hcomp β.twoLeft α.twoLeft
  twoRight := PUnit.unit
  coh := by
    refine (coh_iff (kComp1 v u) (kComp1 v' u') _).2 ?_
    exact (congrArg (C.str.vcomp _) (Ψ1Φ1_cell (laxSliceComp1 C c (Ψ1 v) (Ψ1 u)))).trans
      ((sHcomp (Ψ2 β) (Ψ2 α)).coh.trans (Ψ1Φ1_cell (laxSliceComp1 C c (Ψ1 v') (Ψ1 u'))).symm)

def commaStr (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct (CO C c) (CH C c) (CT C c) where
  id1 := kId1
  comp1 := kComp1
  id1_comp1 := kId1_comp1
  comp1_id1 := kComp1_id1
  comp1_assoc := kComp1_assoc
  id2 := kId2
  vcomp := kVcomp
  id2_vcomp α := commaTwo_ext (C.str.id2_vcomp α.twoLeft) rfl
  vcomp_id2 α := commaTwo_ext (C.str.vcomp_id2 α.twoLeft) rfl
  vcomp_assoc γ β α := commaTwo_ext (C.str.vcomp_assoc γ.twoLeft β.twoLeft α.twoLeft) rfl
  hcomp := kHcomp
  hcomp_id2 g f := commaTwo_ext (C.str.hcomp_id2 g.mapLeft f.mapLeft) rfl
  interchange β₂ β₁ α₂ α₁ := commaTwo_ext
    (C.str.interchange β₂.twoLeft β₁.twoLeft α₂.twoLeft α₁.twoLeft) rfl
  hcomp_id1_left {_ _} {f g} α := (castEq_eq_iff _ _ _ _).2
    (commaTwo_heq (kId1_comp1 f) (kId1_comp1 g) (hcomp_id1_left_heq C α.twoLeft) HEq.rfl)
  hcomp_id1_right {_ _} {f g} α := (castEq_eq_iff _ _ _ _).2
    (commaTwo_heq (kComp1_id1 f) (kComp1_id1 g) (hcomp_id1_right_heq C α.twoLeft) HEq.rfl)
  hcomp_assoc {_ _ _ _} {h h' g g' f f'} γ β α := (castEq_eq_iff _ _ _ _).2
    (commaTwo_heq (kComp1_assoc h g f) (kComp1_assoc h' g' f')
      (hcomp_assoc_heq C γ.twoLeft β.twoLeft α.twoLeft) HEq.rfl)

end Comma

theorem functor_ext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (hObj : F.mapObj = G.mapObj)
    (hHom : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.mapHom f) (G.mapHom f))
    (hTwo : ∀ {a b : A.Obj} {f g : A.Hom a b} (θ : A.TwoCell f g),
      HEq (F.mapTwo θ) (G.mapTwo θ)) : F = G := by
  obtain ⟨o1, h1, _, _, t1, _, _, _⟩ := F
  obtain ⟨o2, h2, _, _, t2, _, _, _⟩ := G
  dsimp only at hObj hHom hTwo
  subst hObj
  have e1 : @h1 = @h2 := by
    funext a b f
    exact eq_of_heq (hHom f)
  subst e1
  have e2 : @t1 = @t2 := by
    funext a b f g θ
    exact eq_of_heq (hTwo θ)
  subst e2
  rfl

section Iso
variable (C : Strict2Cat.{u}) (c : C.Obj)

def S2 : Strict2Cat.{u} := ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, sliceStr C c⟩

def K2 : Strict2Cat.{u} := ⟨CO C c, CH C c, CT C c, commaStr C c⟩

theorem isoTo_map_comp1 {X Y Z : LaxSliceObj C c} (g : LaxSliceHom C c Y Z)
    (f : LaxSliceHom C c X Y) :
    Φ1 (laxSliceComp1 C c g f) = kComp1 (Φ1 g) (Φ1 f) := by
  unfold kComp1
  rw [Ψ1Φ1, Ψ1Φ1]
  rfl

def isoTo : Strict2Functor (S2 C c) (K2 C c) where
  mapObj := Φ0
  mapHom := Φ1
  map_id1 _ := rfl
  map_comp1 g f := isoTo_map_comp1 C c g f
  mapTwo := Φ2
  map_id2 _ := commaTwo_ext rfl rfl
  map_vcomp _ _ := commaTwo_ext rfl rfl
  map_hcomp {_ _ _ g g' f f'} _ _ := (castEq_eq_iff _ _ _ _).2
    (commaTwo_heq (isoTo_map_comp1 C c g f) (isoTo_map_comp1 C c g' f') HEq.rfl HEq.rfl)

def isoInv : Strict2Functor (K2 C c) (S2 C c) where
  mapObj := Ψ0
  mapHom := Ψ1
  map_id1 _ := Ψ1Φ1' _
  map_comp1 _ _ := Ψ1Φ1' _
  mapTwo := Ψ2
  map_id2 _ := sliceTwo_ext rfl
  map_vcomp _ _ := sliceTwo_ext rfl
  map_hcomp _ _ := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_heq (Ψ1Φ1' _) (Ψ1Φ1' _) HEq.rfl)

def theIso : Strict2Iso (S2 C c) (K2 C c) where
  toFun := isoTo C c
  invFun := isoInv C c
  left_inv := functor_ext rfl (fun f => heq_of_eq (Ψ1Φ1 f))
    (fun _ => sliceTwo_heq (Ψ1Φ1 _) (Ψ1Φ1 _) HEq.rfl)
  right_inv := functor_ext rfl (fun f => heq_of_eq (Φ1Ψ1 f))
    (fun _ => commaTwo_heq (Φ1Ψ1 _) (Φ1Ψ1 _) HEq.rfl HEq.rfl)

end Iso

section Univ
variable {C : Strict2Cat.{u}} {c : C.Obj} {X : Strict2Cat.{u}}

theorem sliceHom_cell_heq {A B : LaxSliceObj C c} {u v : LaxSliceHom C c A B} (h : u = v) :
    HEq u.cell v.cell := by subst h; rfl

theorem sliceTwo_two_heq {A B : LaxSliceObj C c} {u v u' v' : LaxSliceHom C c A B}
    (hu : u = u') (hv : v = v') {θ : LaxSliceTwoCell C c u v} {θ' : LaxSliceTwoCell C c u' v'}
    (h : HEq θ θ') : HEq θ.two θ'.two := by
  subst hu hv; obtain rfl := eq_of_heq h; rfl

def toConeF (K : Strict2Functor X (S2 C c)) : Strict2Functor X C where
  mapObj x := (K.mapObj x).dom
  mapHom h := (K.mapHom h).map
  map_id1 x := congrArg LaxSliceHom.map (K.map_id1 x)
  map_comp1 g f := congrArg LaxSliceHom.map (K.map_comp1 g f)
  mapTwo θ := (K.mapTwo θ).two
  map_id2 f := congrArg LaxSliceTwoCell.two (K.map_id2 f)
  map_vcomp β α := congrArg LaxSliceTwoCell.two (K.map_vcomp β α)
  map_hcomp β α := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_two_heq (K.map_comp1 _ _) (K.map_comp1 _ _)
      ((castEq_eq_iff _ _ _ _).1 (K.map_hcomp β α)))

theorem sId1_cell_heq (Y : LaxSliceObj C c) :
    HEq ((S2 C c).str.id1 Y).cell (C.str.id2 Y.arrow) := by
  show HEq (laxSliceId1 C c Y).cell _
  dsimp only [laxSliceId1]
  exact castEq_heq _ _ _

def toConeL (K : Strict2Functor X (S2 C c)) : LaxCone X C c (toConeF K) where
  leg x := (K.mapObj x).arrow
  cell h := (K.mapHom h).cell
  cell_id1 x := (castEq_eq_iff _ _ _ _).2
    (HEq.trans (sliceHom_cell_heq (K.map_id1 x)) (sId1_cell_heq _))
  cell_comp1 k h := (castEq_eq_iff _ _ _ _).2 (sliceHom_cell_heq (K.map_comp1 k h))
  cell_two θ := (K.mapTwo θ).coh

def toCone (K : Strict2Functor X (S2 C c)) : (F : Strict2Functor X C) × LaxCone X C c F :=
  ⟨toConeF K, toConeL K⟩

def mkSO (P : (F : Strict2Functor X C) × LaxCone X C c F) (x : X.Obj) : LaxSliceObj C c :=
  ⟨P.1.mapObj x, P.2.leg x⟩

def mkSH (P : (F : Strict2Functor X C) × LaxCone X C c F) {x y : X.Obj} (h : X.Hom x y) :
    LaxSliceHom C c (mkSO P x) (mkSO P y) :=
  ⟨P.1.mapHom h, P.2.cell h⟩

theorem ofCone_map_comp1 (P : (F : Strict2Functor X C) × LaxCone X C c F) {x y z : X.Obj}
    (k : X.Hom y z) (h : X.Hom x y) :
    mkSH P (X.str.comp1 k h) = laxSliceComp1 C c (mkSH P k) (mkSH P h) :=
  sliceHom_ext (P.1.map_comp1 k h) ((castEq_eq_iff _ _ _ _).1 (P.2.cell_comp1 k h))

theorem ofCone_map_id1 (P : (F : Strict2Functor X C) × LaxCone X C c F) (x : X.Obj) :
    mkSH P (X.str.id1 x) = laxSliceId1 C c (mkSO P x) := by
  refine sliceHom_ext (P.1.map_id1 x) ?_
  refine HEq.trans ((castEq_eq_iff _ _ _ _).1 (P.2.cell_id1 x)) ?_
  dsimp only [laxSliceId1]
  exact (castEq_heq _ _ _).symm

def mkST (P : (F : Strict2Functor X C) × LaxCone X C c F) {x y : X.Obj} {h h' : X.Hom x y}
    (θ : X.TwoCell h h') : LaxSliceTwoCell C c (mkSH P h) (mkSH P h') :=
  ⟨P.1.mapTwo θ, P.2.cell_two θ⟩

def ofCone (P : (F : Strict2Functor X C) × LaxCone X C c F) : Strict2Functor X (S2 C c) where
  mapObj := mkSO P
  mapHom := mkSH P
  map_id1 x := ofCone_map_id1 P x
  map_comp1 k h := ofCone_map_comp1 P k h
  mapTwo := mkST P
  map_id2 f := sliceTwo_ext (P.1.map_id2 f)
  map_vcomp β α := sliceTwo_ext (P.1.map_vcomp β α)
  map_hcomp {_ _ _ g g' f f'} β α := (castEq_eq_iff _ _ _ _).2
    (sliceTwo_heq (ofCone_map_comp1 P g f) (ofCone_map_comp1 P g' f')
      ((castEq_eq_iff _ _ _ _).1 (P.1.map_hcomp β α)))

theorem ofCone_toCone (K : Strict2Functor X (S2 C c)) : ofCone (toCone K) = K := rfl

theorem toCone_ofCone (P : (F : Strict2Functor X C) × LaxCone X C c F) :
    toCone (ofCone P) = P := rfl

end Univ

section Disc
variable {C : Strict2Cat.{u}} {c : C.Obj}

theorem locDisc (hd : IsLocallyDiscrete C) : IsLocallyDiscrete (S2 C c) := by
  refine ⟨fun {a b} {f g} θ => ?_, fun {a b f g} α β => sliceTwo_ext (hd.2 _ _)⟩
  have hm : f.map = g.map := hd.1 θ.two
  obtain ⟨fm, fc⟩ := f
  obtain ⟨gm, gc⟩ := g
  simp only at hm
  subst hm
  exact sliceHom_ext rfl (heq_of_eq (hd.2 _ _))

theorem discBij (hd : IsLocallyDiscrete C) (X Y : LaxSliceObj C c) :
    ∃ (toStrict : LaxSliceHom C c X Y → StrictSliceHom C c X Y)
      (ofStrict : StrictSliceHom C c X Y → LaxSliceHom C c X Y),
      (∀ u, ofStrict (toStrict u) = u) ∧
      (∀ s, toStrict (ofStrict s) = s) ∧
      (∀ u, (toStrict u).map = u.map) :=
  ⟨fun u => ⟨u.map, (hd.1 u.cell).symm⟩,
   fun s => ⟨s.map, castEq (P := C.TwoCell) rfl s.comm.symm (C.str.id2 X.arrow)⟩,
   fun u => sliceHom_ext rfl (heq_of_eq (hd.2 _ _)),
   fun _ => rfl, fun _ => rfl⟩

end Disc

theorem plift_eq {p : Prop} (x y : PLift p) : x = y := by cases x; cases y; rfl

def sepC : Strict2Cat.{0} where
  Obj := PUnit
  Hom _ _ := Nat × Nat
  TwoCell {_ _} f g := PLift (f.1 + f.2 = g.1 + g.2 ∧ f.2 ≤ g.2)
  str :=
    { id1 := fun _ => (0, 0)
      comp1 := fun g f => (g.1 + f.1, g.2 + f.2)
      id1_comp1 := fun f => by simp
      comp1_id1 := fun f => by simp
      comp1_assoc := fun h g f => by simp [Nat.add_assoc]
      id2 := fun _ => ⟨⟨rfl, Nat.le_refl _⟩⟩
      vcomp := fun β α => ⟨⟨α.down.1.trans β.down.1, Nat.le_trans α.down.2 β.down.2⟩⟩
      id2_vcomp := fun _ => plift_eq _ _
      vcomp_id2 := fun _ => plift_eq _ _
      vcomp_assoc := fun _ _ _ => plift_eq _ _
      hcomp := fun β α => ⟨⟨by have := β.down.1; have := α.down.1; omega,
        by have := β.down.2; have := α.down.2; omega⟩⟩
      hcomp_id2 := fun _ _ => plift_eq _ _
      interchange := fun _ _ _ _ => plift_eq _ _
      hcomp_id1_left := fun _ => plift_eq _ _
      hcomp_id1_right := fun _ => plift_eq _ _
      hcomp_assoc := fun _ _ _ => plift_eq _ _ }

theorem sep : ∃ (C : Strict2Cat.{0}) (c : C.Obj) (X Y : LaxSliceObj C c),
      Nonempty (LaxSliceHom C c X Y) ∧
      (StrictSliceHom C c X Y → False) ∧
      (OplaxSliceHom C c X Y → False) ∧
      Nonempty (OplaxSliceHom C c Y X) ∧
      (LaxSliceHom C c Y X → False) := by
  refine ⟨sepC, PUnit.unit, ⟨PUnit.unit, ((1 : Nat), (0 : Nat))⟩, ⟨PUnit.unit, ((0 : Nat), (1 : Nat))⟩,
    ⟨⟨((0 : Nat), (0 : Nat)), ⟨⟨by decide, by decide⟩⟩⟩⟩, fun s => ?_, fun s => ?_,
    ⟨⟨((0 : Nat), (0 : Nat)), ⟨⟨by decide, by decide⟩⟩⟩⟩, fun s => ?_⟩
  · have h := congrArg Prod.snd s.comm
    change 1 + s.map.2 = 0 at h
    omega
  · have h := s.cell.down.2
    change 1 + s.map.2 ≤ 0 at h
    omega
  · have h := s.cell.down
    change 0 + 1 = (1 + s.map.1) + (0 + s.map.2) ∧ 1 ≤ 0 + s.map.2 at h
    omega

end W32LS

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  refine ⟨fun C c => ⟨W32LS.sliceStr C c, ?_⟩, W32LS.sep⟩
  intro S2
  exact ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => HEq.rfl,
    ⟨W32LS.commaStr C c, ⟨W32LS.theIso C c⟩⟩,
    fun X => ⟨W32LS.toCone, W32LS.ofCone, W32LS.ofCone_toCone, W32LS.toCone_ofCone⟩,
    fun hd => ⟨W32LS.locDisc hd, W32LS.discBij hd⟩⟩
