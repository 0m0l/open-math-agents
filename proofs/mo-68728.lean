import OMAStatements.S_mo_68728

namespace LaxOverProof
open OMA.S_mo_68728

universe u

theorem recast_heq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (v : P x y) : HEq (recast hx hy v) v := by
  subst hx; subst hy; rfl

theorem recast_eq_iff {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (v : P x y) (w : P x' y') :
    recast hx hy v = w ↔ HEq v w := by
  subst hx; subst hy; exact ⟨fun h => heq_of_eq h, fun h => eq_of_heq h⟩

section C2
variable (C : TwoCat.{u})

theorem vcomp_heq {a b : C.Ob} {f g h f' g' h' : C.Mor a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {β : C.Cell g h} {α : C.Cell f g} {β' : C.Cell g' h'} {α' : C.Cell f' g'}
    (hβ : HEq β β') (hα : HEq α α') : HEq (C.ops.vert β α) (C.ops.vert β' α') := by
  subst hf hg hh
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  rfl

theorem hcomp_heq {a b c : C.Ob} {g g' g₁ g₁' : C.Mor b c} {f f' f₁ f₁' : C.Mor a b}
    (hg : g = g₁) (hg' : g' = g₁') (hf : f = f₁) (hf' : f' = f₁')
    {β : C.Cell g g'} {α : C.Cell f f'} {β₁ : C.Cell g₁ g₁'} {α₁ : C.Cell f₁ f₁'}
    (hβ : HEq β β₁) (hα : HEq α α₁) : HEq (C.ops.horiz β α) (C.ops.horiz β₁ α₁) := by
  subst hg hg' hf hf'
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hα
  rfl

theorem hcomp_assoc_heq {a b c d : C.Ob} {h h' : C.Mor c d} {g g' : C.Mor b c}
    {f f' : C.Mor a b} (γ : C.Cell h h') (β : C.Cell g g') (α : C.Cell f f') :
    HEq (C.ops.horiz (C.ops.horiz γ β) α) (C.ops.horiz γ (C.ops.horiz β α)) :=
  (recast_eq_iff _ _ _ _).1 (C.ops.horiz_assoc γ β α)

theorem hcomp_id1_left_heq {a b : C.Ob} {f g : C.Mor a b} (α : C.Cell f g) :
    HEq (C.ops.horiz (C.ops.idc (C.ops.idm b)) α) α :=
  (recast_eq_iff _ _ _ _).1 (C.ops.horiz_idm_left α)

theorem hcomp_id1_right_heq {a b : C.Ob} {f g : C.Mor a b} (α : C.Cell f g) :
    HEq (C.ops.horiz α (C.ops.idc (C.ops.idm a))) α :=
  (recast_eq_iff _ _ _ _).1 (C.ops.horiz_idm_right α)

end C2

section Slice
variable {C : TwoCat.{u}} {c : C.Ob}

theorem sliceHom_ext {X Y : LaxOb C c} {u v : LaxMor C c X Y}
    (h1 : u.base = v.base) (h2 : HEq u.fill v.fill) : u = v := by
  obtain ⟨m, cl⟩ := u
  obtain ⟨m', cl'⟩ := v
  simp only at h1
  subst h1
  obtain rfl := eq_of_heq h2
  rfl

theorem sliceTwo_ext {X Y : LaxOb C c} {u v : LaxMor C c X Y}
    {θ θ' : LaxCell C c u v} (h : θ.core = θ'.core) : θ = θ' := by
  obtain ⟨t, _⟩ := θ
  obtain ⟨t', _⟩ := θ'
  simp only at h
  subst h
  rfl

theorem sliceTwo_heq {X Y : LaxOb C c} {u v u' v' : LaxMor C c X Y}
    (hu : u = u') (hv : v = v')
    {θ : LaxCell C c u v} {θ' : LaxCell C c u' v'}
    (h : HEq θ.core θ'.core) : HEq θ θ' := by
  subst hu hv
  exact heq_of_eq (sliceTwo_ext (eq_of_heq h))

theorem slice_id1_comp1 {X Y : LaxOb C c} (u : LaxMor C c X Y) :
    laxCmp C c (laxIdm C c Y) u = u := by
  apply sliceHom_ext (C.ops.idm_cmp u.base)
  dsimp only [laxCmp, laxIdm]
  have h1 : HEq (recast rfl (C.ops.cmp_assoc Y.toBase (C.ops.idm Y.src) u.base)
      (C.ops.horiz (recast rfl (C.ops.cmp_idm Y.toBase).symm (C.ops.idc Y.toBase))
        (C.ops.idc u.base)))
      (C.ops.idc (C.ops.cmp Y.toBase u.base)) := by
    refine HEq.trans (recast_heq _ _ _) ?_
    refine HEq.trans (hcomp_heq C rfl (C.ops.cmp_idm Y.toBase) rfl rfl
      (recast_heq _ _ _) HEq.rfl) ?_
    exact heq_of_eq (C.ops.horiz_idc _ _)
  refine HEq.trans (vcomp_heq C rfl rfl ?_ h1 HEq.rfl) ?_
  · rw [C.ops.idm_cmp]
  · exact heq_of_eq (C.ops.idc_vert _)

theorem slice_comp1_id1 {X Y : LaxOb C c} (u : LaxMor C c X Y) :
    laxCmp C c u (laxIdm C c X) = u := by
  apply sliceHom_ext (C.ops.cmp_idm u.base)
  dsimp only [laxCmp, laxIdm]
  refine HEq.trans (vcomp_heq C (β' := u.fill) rfl (C.ops.cmp_idm X.toBase) ?_ ?_
    (recast_heq _ _ _)) ?_
  · rw [C.ops.cmp_idm]
  · exact HEq.trans (recast_heq _ _ _) (hcomp_id1_right_heq C u.fill)
  · exact heq_of_eq (C.ops.vert_idc _)

theorem slice_comp1_assoc {X Y Z W : LaxOb C c} (w : LaxMor C c Z W)
    (v : LaxMor C c Y Z) (u : LaxMor C c X Y) :
    laxCmp C c (laxCmp C c w v) u = laxCmp C c w (laxCmp C c v u) := by
  apply sliceHom_ext (C.ops.cmp_assoc w.base v.base u.base)
  have hL : HEq (laxCmp C c (laxCmp C c w v) u).fill
      (C.ops.vert (C.ops.vert (C.ops.horiz (C.ops.horiz w.fill (C.ops.idc v.base))
        (C.ops.idc u.base)) (C.ops.horiz v.fill (C.ops.idc u.base))) u.fill) := by
    dsimp only [laxCmp]
    refine vcomp_heq C rfl rfl (by simp only [C.ops.cmp_assoc]) ?_ HEq.rfl
    refine HEq.trans (recast_heq _ _ _) ?_
    refine HEq.trans (hcomp_heq C rfl (by simp only [C.ops.cmp_assoc]) rfl rfl
      (vcomp_heq C rfl rfl (C.ops.cmp_assoc _ _ _).symm (recast_heq _ _ _) HEq.rfl)
      HEq.rfl) ?_
    apply heq_of_eq
    rw [← C.ops.exchange, C.ops.idc_vert]
  have hR : HEq (laxCmp C c w (laxCmp C c v u)).fill
      (C.ops.vert (C.ops.horiz (C.ops.horiz w.fill (C.ops.idc v.base)) (C.ops.idc u.base))
        (C.ops.vert (C.ops.horiz v.fill (C.ops.idc u.base)) u.fill)) := by
    dsimp only [laxCmp]
    refine vcomp_heq C rfl (C.ops.cmp_assoc _ _ _).symm (by simp only [C.ops.cmp_assoc])
      ?_ ?_
    · refine HEq.trans (recast_heq _ _ _) ?_
      rw [← C.ops.horiz_idc]
      exact (hcomp_assoc_heq C _ _ _).symm
    · exact vcomp_heq C rfl rfl (C.ops.cmp_assoc _ _ _).symm (recast_heq _ _ _) HEq.rfl
  refine HEq.trans hL (HEq.trans ?_ hR.symm)
  exact heq_of_eq (C.ops.vert_assoc _ _ _)

/-- identity 2-fill in the slice -/
def sId2 {X Y : LaxOb C c} (u : LaxMor C c X Y) : LaxCell C c u u where
  core := C.ops.idc u.base
  compat := by rw [C.ops.horiz_idc, C.ops.idc_vert]

def sVcomp {X Y : LaxOb C c} {u v w : LaxMor C c X Y}
    (β : LaxCell C c v w) (α : LaxCell C c u v) :
    LaxCell C c u w where
  core := C.ops.vert β.core α.core
  compat := by
    have h1 : C.ops.horiz (C.ops.idc Y.toBase) (C.ops.vert β.core α.core) =
        C.ops.vert (C.ops.horiz (C.ops.idc Y.toBase) β.core)
          (C.ops.horiz (C.ops.idc Y.toBase) α.core) := by
      rw [← C.ops.exchange, C.ops.idc_vert]
    rw [h1, C.ops.vert_assoc, α.compat, β.compat]

theorem slice_hcomp_coh {X Y Z : LaxOb C c} {v v' : LaxMor C c Y Z}
    {u u' : LaxMor C c X Y}
    (β : LaxCell C c v v') (α : LaxCell C c u u') :
    C.ops.vert (C.ops.horiz (C.ops.idc Z.toBase) (C.ops.horiz β.core α.core))
      (laxCmp C c v u).fill = (laxCmp C c v' u').fill := by
  have e1 : C.ops.horiz v'.fill (C.ops.idc u'.base) =
      C.ops.vert (C.ops.horiz (C.ops.horiz (C.ops.idc Z.toBase) β.core) (C.ops.idc u'.base))
        (C.ops.horiz v.fill (C.ops.idc u'.base)) := by
    rw [← β.compat, ← C.ops.exchange, C.ops.idc_vert]
  have e2 : C.ops.vert (C.ops.horiz v.fill (C.ops.idc u'.base))
      (C.ops.horiz (C.ops.idc Y.toBase) α.core) =
      C.ops.vert (C.ops.horiz (C.ops.idc (C.ops.cmp Z.toBase v.base)) α.core)
        (C.ops.horiz v.fill (C.ops.idc u.base)) := by
    rw [← C.ops.exchange, ← C.ops.exchange]
    simp only [C.ops.vert_idc, C.ops.idc_vert]
  have e3 : C.ops.vert (C.ops.horiz (C.ops.horiz (C.ops.idc Z.toBase) β.core) (C.ops.idc u'.base))
      (C.ops.horiz (C.ops.idc (C.ops.cmp Z.toBase v.base)) α.core) =
      C.ops.horiz (C.ops.horiz (C.ops.idc Z.toBase) β.core) α.core := by
    rw [← C.ops.exchange, C.ops.vert_idc, C.ops.idc_vert]
  have key : C.ops.vert (C.ops.horiz v'.fill (C.ops.idc u'.base)) u'.fill =
      C.ops.vert (C.ops.horiz (C.ops.horiz (C.ops.idc Z.toBase) β.core) α.core)
        (C.ops.vert (C.ops.horiz v.fill (C.ops.idc u.base)) u.fill) := by
    rw [e1, ← α.compat, C.ops.vert_assoc, ← C.ops.vert_assoc (C.ops.horiz v.fill _), e2,
      C.ops.vert_assoc, ← C.ops.vert_assoc _ (C.ops.horiz (C.ops.idc _) α.core), e3]
  apply eq_of_heq
  refine HEq.trans ?_ (HEq.trans (heq_of_eq key.symm) ?_)
  · refine vcomp_heq C rfl (C.ops.cmp_assoc _ _ _).symm (C.ops.cmp_assoc _ _ _).symm
      (hcomp_assoc_heq C _ _ _).symm ?_
    exact vcomp_heq C rfl rfl (C.ops.cmp_assoc _ _ _).symm (recast_heq _ _ _) HEq.rfl
  · exact vcomp_heq C rfl rfl (C.ops.cmp_assoc _ _ _) (recast_heq _ _ _).symm HEq.rfl

def sHcomp {X Y Z : LaxOb C c} {v v' : LaxMor C c Y Z}
    {u u' : LaxMor C c X Y}
    (β : LaxCell C c v v') (α : LaxCell C c u u') :
    LaxCell C c (laxCmp C c v u) (laxCmp C c v' u') where
  core := C.ops.horiz β.core α.core
  compat := slice_hcomp_coh β α

end Slice

def sliceStr (C : TwoCat.{u}) (c : C.Ob) :
    TwoCatOps (LaxOb C c) (LaxMor C c) (LaxCell C c) where
  idm := laxIdm C c
  cmp := laxCmp C c
  idm_cmp := slice_id1_comp1
  cmp_idm := slice_comp1_id1
  cmp_assoc := slice_comp1_assoc
  idc := sId2
  vert := sVcomp
  idc_vert α := sliceTwo_ext (C.ops.idc_vert α.core)
  vert_idc α := sliceTwo_ext (C.ops.vert_idc α.core)
  vert_assoc γ β α := sliceTwo_ext (C.ops.vert_assoc γ.core β.core α.core)
  horiz := sHcomp
  horiz_idc g f := sliceTwo_ext (C.ops.horiz_idc g.base f.base)
  exchange β₂ β₁ α₂ α₁ := sliceTwo_ext (C.ops.exchange β₂.core β₁.core α₂.core α₁.core)
  horiz_idm_left {_ b} {f g} α := (recast_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_id1_comp1 f) (slice_id1_comp1 g) (hcomp_id1_left_heq C α.core))
  horiz_idm_right {a _} {f g} α := (recast_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_comp1_id1 f) (slice_comp1_id1 g) (hcomp_id1_right_heq C α.core))
  horiz_assoc {_ _ _ _} {h h' g g' f f'} γ β α := (recast_eq_iff _ _ _ _).2
    (sliceTwo_heq (slice_comp1_assoc h g f) (slice_comp1_assoc h' g' f')
      (hcomp_assoc_heq C γ.core β.core α.core))

section Comma
variable {C : TwoCat.{u}} {c : C.Ob}

theorem recast_inj {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') {v w : P x y} (h : recast hx hy v = recast hx hy w) : v = w := by
  subst hx; subst hy; exact h

theorem vert_recast_src {a b : C.Ob} {f f' g h : C.Mor a b} (e : f = f')
    (β : C.Cell g h) (α : C.Cell f g) :
    C.ops.vert β (recast e rfl α) = recast e rfl (C.ops.vert β α) := by
  subst e; rfl

theorem commaHom_ext {A B D : TwoCat.{u}} {F : TwoFun A D} {G : TwoFun B D}
    {X Y : CommaOb F G} {w w' : CommaMor F G X Y}
    (h1 : w.mapL = w'.mapL) (h2 : w.mapR = w'.mapR)
    (h3 : HEq w.fill w'.fill) : w = w' := by
  obtain ⟨l, r, cl⟩ := w
  obtain ⟨l', r', cl'⟩ := w'
  simp only at h1 h2
  subst h1 h2
  obtain rfl := eq_of_heq h3
  rfl

theorem commaTwo_ext {A B D : TwoCat.{u}} {F : TwoFun A D} {G : TwoFun B D}
    {X Y : CommaOb F G} {w w' : CommaMor F G X Y}
    {θ θ' : CommaCell F G w w'} (h1 : θ.coreL = θ'.coreL)
    (h2 : θ.coreR = θ'.coreR) : θ = θ' := by
  obtain ⟨l, r, _⟩ := θ
  obtain ⟨l', r', _⟩ := θ'
  simp only at h1 h2
  subst h1 h2
  rfl

theorem commaTwo_heq {A B D : TwoCat.{u}} {F : TwoFun A D} {G : TwoFun B D}
    {X Y : CommaOb F G} {w v w' v' : CommaMor F G X Y}
    (hw : w = w') (hv : v = v')
    {θ : CommaCell F G w v} {θ' : CommaCell F G w' v'}
    (h1 : HEq θ.coreL θ'.coreL) (h2 : HEq θ.coreR θ'.coreR) : HEq θ θ' := by
  subst hw hv
  exact heq_of_eq (commaTwo_ext (eq_of_heq h1) (eq_of_heq h2))

abbrev CO (C : TwoCat.{u}) (c : C.Ob) :=
  CommaOb (idFun C) (constFun pointCat.{u} C c)

abbrev CH (C : TwoCat.{u}) (c : C.Ob) (X Y : CO C c) :=
  CommaMor (idFun C) (constFun pointCat.{u} C c) X Y

abbrev CT (C : TwoCat.{u}) (c : C.Ob) {X Y : CO C c} (w w' : CH C c X Y) :=
  CommaCell (idFun C) (constFun pointCat.{u} C c) w w'

def Φ0 (X : LaxOb C c) : CO C c := ⟨X.src, PUnit.unit, X.toBase⟩

def Ψ0 (Z : CO C c) : LaxOb C c := ⟨Z.lft, Z.arr⟩

def Φ1 {X Y : LaxOb C c} (u : LaxMor C c X Y) : CH C c (Φ0 X) (Φ0 Y) :=
  ⟨u.base, PUnit.unit, recast (P := C.Cell) (C.ops.idm_cmp X.toBase).symm rfl u.fill⟩

def Ψ1 {Z Z' : CO C c} (w : CH C c Z Z') : LaxMor C c (Ψ0 Z) (Ψ0 Z') :=
  ⟨w.mapL, recast (P := C.Cell) (C.ops.idm_cmp Z.arr) rfl w.fill⟩

theorem Ψ1Φ1_cell {X Y : LaxOb C c} (u : LaxMor C c X Y) :
    (Ψ1 (Φ1 u)).fill = u.fill := by
  dsimp only [Ψ1, Φ1]
  exact eq_of_heq (HEq.trans (recast_heq _ _ _) (recast_heq _ _ _))

theorem Ψ1Φ1 {X Y : LaxOb C c} (u : LaxMor C c X Y) : Ψ1 (Φ1 u) = u :=
  sliceHom_ext rfl (heq_of_eq (Ψ1Φ1_cell u))

theorem Ψ1Φ1' {Z Z' : CO C c} (s : LaxMor C c (Ψ0 Z) (Ψ0 Z')) :
    @Ψ1 C c Z Z' (Φ1 s) = s := Ψ1Φ1 s

theorem Φ1Ψ1 {Z Z' : CO C c} (w : CH C c Z Z') : Φ1 (Ψ1 w) = w := by
  refine commaHom_ext rfl rfl ?_
  dsimp only [Ψ1, Φ1]
  exact HEq.trans (recast_heq _ _ _) (recast_heq _ _ _)

theorem vcomp_hcomp_id2 {a b c' : C.Ob} {g : C.Mor b c'} {f : C.Mor a b} {h : C.Mor a c'}
    (α : C.Cell (C.ops.cmp g f) h) :
    C.ops.vert α (C.ops.horiz (C.ops.idc g) (C.ops.idc f)) = α := by
  rw [C.ops.horiz_idc, C.ops.vert_idc]

theorem coh_iff {Z Z' : CO C c} (w w' : CH C c Z Z') (θ : C.Cell w.mapL w'.mapL) :
    (C.ops.vert (C.ops.horiz (C.ops.idc Z'.arr) θ) w.fill =
      C.ops.vert w'.fill (C.ops.horiz (C.ops.idc (C.ops.idm c)) (C.ops.idc Z.arr))) ↔
    (C.ops.vert (C.ops.horiz (C.ops.idc (Ψ0 Z').toBase) θ) (Ψ1 w).fill = (Ψ1 w').fill) := by
  have e : C.ops.vert w'.fill (C.ops.horiz (C.ops.idc (C.ops.idm c)) (C.ops.idc Z.arr)) =
      w'.fill := vcomp_hcomp_id2 w'.fill
  have hw : HEq (Ψ1 w).fill w.fill := by dsimp only [Ψ1]; exact recast_heq _ _ _
  have hw' : HEq (Ψ1 w').fill w'.fill := by dsimp only [Ψ1]; exact recast_heq _ _ _
  have hv : HEq (C.ops.vert (C.ops.horiz (C.ops.idc (Ψ0 Z').toBase) θ) (Ψ1 w).fill)
      (C.ops.vert (C.ops.horiz (C.ops.idc Z'.arr) θ) w.fill) :=
    vcomp_heq C (C.ops.idm_cmp Z.arr).symm rfl rfl HEq.rfl hw
  constructor
  · intro h
    exact eq_of_heq (HEq.trans hv (HEq.trans (heq_of_eq (h.trans e)) hw'.symm))
  · intro h
    exact (eq_of_heq (HEq.trans hv.symm (HEq.trans (heq_of_eq h) hw'))).trans e.symm

def Φ2 {X Y : LaxOb C c} {u v : LaxMor C c X Y} (θ : LaxCell C c u v) :
    CT C c (Φ1 u) (Φ1 v) where
  coreL := θ.core
  coreR := PUnit.unit
  compat := (coh_iff (Φ1 u) (Φ1 v) θ.core).2
    ((congrArg (C.ops.vert _) (Ψ1Φ1_cell u)).trans (θ.compat.trans (Ψ1Φ1_cell v).symm))

def Ψ2 {Z Z' : CO C c} {w w' : CH C c Z Z'} (θ : CT C c w w') :
    LaxCell C c (Ψ1 w) (Ψ1 w') where
  core := θ.coreL
  compat := (coh_iff w w' θ.coreL).1 θ.compat

def Φ2' {Z Z' : CO C c} {w w' : CH C c Z Z'} (θ : LaxCell C c (Ψ1 w) (Ψ1 w')) :
    CT C c w w' where
  coreL := θ.core
  coreR := PUnit.unit
  compat := (coh_iff w w' θ.core).2 θ.compat

def kComp1 {X Y Z : CO C c} (v : CH C c Y Z) (u : CH C c X Y) : CH C c X Z :=
  Φ1 (laxCmp C c (Ψ1 v) (Ψ1 u))

def kId1 (X : CO C c) : CH C c X X := Φ1 (laxIdm C c (Ψ0 X))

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
  coreL := C.ops.horiz β.coreL α.coreL
  coreR := PUnit.unit
  compat := by
    refine (coh_iff (kComp1 v u) (kComp1 v' u') _).2 ?_
    exact (congrArg (C.ops.vert _) (Ψ1Φ1_cell (laxCmp C c (Ψ1 v) (Ψ1 u)))).trans
      ((sHcomp (Ψ2 β) (Ψ2 α)).compat.trans (Ψ1Φ1_cell (laxCmp C c (Ψ1 v') (Ψ1 u'))).symm)

def commaStr (C : TwoCat.{u}) (c : C.Ob) :
    TwoCatOps (CO C c) (CH C c) (CT C c) where
  idm := kId1
  cmp := kComp1
  idm_cmp := kId1_comp1
  cmp_idm := kComp1_id1
  cmp_assoc := kComp1_assoc
  idc := kId2
  vert := kVcomp
  idc_vert α := commaTwo_ext (C.ops.idc_vert α.coreL) rfl
  vert_idc α := commaTwo_ext (C.ops.vert_idc α.coreL) rfl
  vert_assoc γ β α := commaTwo_ext (C.ops.vert_assoc γ.coreL β.coreL α.coreL) rfl
  horiz := kHcomp
  horiz_idc g f := commaTwo_ext (C.ops.horiz_idc g.mapL f.mapL) rfl
  exchange β₂ β₁ α₂ α₁ := commaTwo_ext
    (C.ops.exchange β₂.coreL β₁.coreL α₂.coreL α₁.coreL) rfl
  horiz_idm_left {_ _} {f g} α := (recast_eq_iff _ _ _ _).2
    (commaTwo_heq (kId1_comp1 f) (kId1_comp1 g) (hcomp_id1_left_heq C α.coreL) HEq.rfl)
  horiz_idm_right {_ _} {f g} α := (recast_eq_iff _ _ _ _).2
    (commaTwo_heq (kComp1_id1 f) (kComp1_id1 g) (hcomp_id1_right_heq C α.coreL) HEq.rfl)
  horiz_assoc {_ _ _ _} {h h' g g' f f'} γ β α := (recast_eq_iff _ _ _ _).2
    (commaTwo_heq (kComp1_assoc h g f) (kComp1_assoc h' g' f')
      (hcomp_assoc_heq C γ.coreL β.coreL α.coreL) HEq.rfl)

end Comma

theorem functor_ext {A B : TwoCat.{u}} {F G : TwoFun A B}
    (hObj : F.onOb = G.onOb)
    (hHom : ∀ {a b : A.Ob} (f : A.Mor a b), HEq (F.onMor f) (G.onMor f))
    (hTwo : ∀ {a b : A.Ob} {f g : A.Mor a b} (θ : A.Cell f g),
      HEq (F.onCell θ) (G.onCell θ)) : F = G := by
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
variable (C : TwoCat.{u}) (c : C.Ob)

def S2 : TwoCat.{u} := ⟨LaxOb C c, LaxMor C c, LaxCell C c, sliceStr C c⟩

def K2 : TwoCat.{u} := ⟨CO C c, CH C c, CT C c, commaStr C c⟩

theorem isoTo_map_comp1 {X Y Z : LaxOb C c} (g : LaxMor C c Y Z)
    (f : LaxMor C c X Y) :
    Φ1 (laxCmp C c g f) = kComp1 (Φ1 g) (Φ1 f) := by
  unfold kComp1
  rw [Ψ1Φ1, Ψ1Φ1]
  rfl

def isoTo : TwoFun (S2 C c) (K2 C c) where
  onOb := Φ0
  onMor := Φ1
  onMor_idm _ := rfl
  onMor_cmp g f := isoTo_map_comp1 C c g f
  onCell := Φ2
  onCell_idc _ := commaTwo_ext rfl rfl
  onCell_vert _ _ := commaTwo_ext rfl rfl
  onCell_horiz {_ _ _ g g' f f'} _ _ := (recast_eq_iff _ _ _ _).2
    (commaTwo_heq (isoTo_map_comp1 C c g f) (isoTo_map_comp1 C c g' f') HEq.rfl HEq.rfl)

def isoInv : TwoFun (K2 C c) (S2 C c) where
  onOb := Ψ0
  onMor := Ψ1
  onMor_idm _ := Ψ1Φ1' _
  onMor_cmp _ _ := Ψ1Φ1' _
  onCell := Ψ2
  onCell_idc _ := sliceTwo_ext rfl
  onCell_vert _ _ := sliceTwo_ext rfl
  onCell_horiz _ _ := (recast_eq_iff _ _ _ _).2
    (sliceTwo_heq (Ψ1Φ1' _) (Ψ1Φ1' _) HEq.rfl)

def theIso : TwoCatIso (S2 C c) (K2 C c) where
  fwd := isoTo C c
  bwd := isoInv C c
  bwd_fwd := functor_ext rfl (fun f => heq_of_eq (Ψ1Φ1 f))
    (fun _ => sliceTwo_heq (Ψ1Φ1 _) (Ψ1Φ1 _) HEq.rfl)
  fwd_bwd := functor_ext rfl (fun f => heq_of_eq (Φ1Ψ1 f))
    (fun _ => commaTwo_heq (Φ1Ψ1 _) (Φ1Ψ1 _) HEq.rfl HEq.rfl)

end Iso

section Univ
variable {C : TwoCat.{u}} {c : C.Ob} {X : TwoCat.{u}}

theorem sliceHom_cell_heq {A B : LaxOb C c} {u v : LaxMor C c A B} (h : u = v) :
    HEq u.fill v.fill := by subst h; rfl

theorem sliceTwo_two_heq {A B : LaxOb C c} {u v u' v' : LaxMor C c A B}
    (hu : u = u') (hv : v = v') {θ : LaxCell C c u v} {θ' : LaxCell C c u' v'}
    (h : HEq θ θ') : HEq θ.core θ'.core := by
  subst hu hv; obtain rfl := eq_of_heq h; rfl

def toConeF (K : TwoFun X (S2 C c)) : TwoFun X C where
  onOb x := (K.onOb x).src
  onMor h := (K.onMor h).base
  onMor_idm x := congrArg LaxMor.base (K.onMor_idm x)
  onMor_cmp g f := congrArg LaxMor.base (K.onMor_cmp g f)
  onCell θ := (K.onCell θ).core
  onCell_idc f := congrArg LaxCell.core (K.onCell_idc f)
  onCell_vert β α := congrArg LaxCell.core (K.onCell_vert β α)
  onCell_horiz β α := (recast_eq_iff _ _ _ _).2
    (sliceTwo_two_heq (K.onMor_cmp _ _) (K.onMor_cmp _ _)
      ((recast_eq_iff _ _ _ _).1 (K.onCell_horiz β α)))

theorem sId1_cell_heq (Y : LaxOb C c) :
    HEq ((S2 C c).ops.idm Y).fill (C.ops.idc Y.toBase) := by
  show HEq (laxIdm C c Y).fill _
  dsimp only [laxIdm]
  exact recast_heq _ _ _

def toConeL (K : TwoFun X (S2 C c)) : LaxConeTo X C c (toConeF K) where
  side x := (K.onOb x).toBase
  fill h := (K.onMor h).fill
  fill_idm x := (recast_eq_iff _ _ _ _).2
    (HEq.trans (sliceHom_cell_heq (K.onMor_idm x)) (sId1_cell_heq _))
  fill_cmp k h := (recast_eq_iff _ _ _ _).2 (sliceHom_cell_heq (K.onMor_cmp k h))
  fill_cell θ := (K.onCell θ).compat

def toCone (K : TwoFun X (S2 C c)) : (F : TwoFun X C) × LaxConeTo X C c F :=
  ⟨toConeF K, toConeL K⟩

def mkSO (P : (F : TwoFun X C) × LaxConeTo X C c F) (x : X.Ob) : LaxOb C c :=
  ⟨P.1.onOb x, P.2.side x⟩

def mkSH (P : (F : TwoFun X C) × LaxConeTo X C c F) {x y : X.Ob} (h : X.Mor x y) :
    LaxMor C c (mkSO P x) (mkSO P y) :=
  ⟨P.1.onMor h, P.2.fill h⟩

theorem ofCone_map_comp1 (P : (F : TwoFun X C) × LaxConeTo X C c F) {x y z : X.Ob}
    (k : X.Mor y z) (h : X.Mor x y) :
    mkSH P (X.ops.cmp k h) = laxCmp C c (mkSH P k) (mkSH P h) :=
  sliceHom_ext (P.1.onMor_cmp k h) ((recast_eq_iff _ _ _ _).1 (P.2.fill_cmp k h))

theorem ofCone_map_id1 (P : (F : TwoFun X C) × LaxConeTo X C c F) (x : X.Ob) :
    mkSH P (X.ops.idm x) = laxIdm C c (mkSO P x) := by
  refine sliceHom_ext (P.1.onMor_idm x) ?_
  refine HEq.trans ((recast_eq_iff _ _ _ _).1 (P.2.fill_idm x)) ?_
  dsimp only [laxIdm]
  exact (recast_heq _ _ _).symm

def mkST (P : (F : TwoFun X C) × LaxConeTo X C c F) {x y : X.Ob} {h h' : X.Mor x y}
    (θ : X.Cell h h') : LaxCell C c (mkSH P h) (mkSH P h') :=
  ⟨P.1.onCell θ, P.2.fill_cell θ⟩

def ofCone (P : (F : TwoFun X C) × LaxConeTo X C c F) : TwoFun X (S2 C c) where
  onOb := mkSO P
  onMor := mkSH P
  onMor_idm x := ofCone_map_id1 P x
  onMor_cmp k h := ofCone_map_comp1 P k h
  onCell := mkST P
  onCell_idc f := sliceTwo_ext (P.1.onCell_idc f)
  onCell_vert β α := sliceTwo_ext (P.1.onCell_vert β α)
  onCell_horiz {_ _ _ g g' f f'} β α := (recast_eq_iff _ _ _ _).2
    (sliceTwo_heq (ofCone_map_comp1 P g f) (ofCone_map_comp1 P g' f')
      ((recast_eq_iff _ _ _ _).1 (P.1.onCell_horiz β α)))

theorem ofCone_toCone (K : TwoFun X (S2 C c)) : ofCone (toCone K) = K := rfl

theorem toCone_ofCone (P : (F : TwoFun X C) × LaxConeTo X C c F) :
    toCone (ofCone P) = P := rfl

end Univ

section Disc
variable {C : TwoCat.{u}} {c : C.Ob}

theorem locDisc (hd : LocDiscrete C) : LocDiscrete (S2 C c) := by
  refine ⟨fun {a b} {f g} θ => ?_, fun {a b f g} α β => sliceTwo_ext (hd.2 _ _)⟩
  have hm : f.base = g.base := hd.1 θ.core
  obtain ⟨fm, fc⟩ := f
  obtain ⟨gm, gc⟩ := g
  simp only at hm
  subst hm
  exact sliceHom_ext rfl (heq_of_eq (hd.2 _ _))

theorem discBij (hd : LocDiscrete C) (X Y : LaxOb C c) :
    ∃ (toStrict : LaxMor C c X Y → CommTri C c X Y)
      (ofStrict : CommTri C c X Y → LaxMor C c X Y),
      (∀ u, ofStrict (toStrict u) = u) ∧
      (∀ s, toStrict (ofStrict s) = s) ∧
      (∀ u, (toStrict u).base = u.base) :=
  ⟨fun u => ⟨u.base, (hd.1 u.fill).symm⟩,
   fun s => ⟨s.base, recast (P := C.Cell) rfl s.tri.symm (C.ops.idc X.toBase)⟩,
   fun u => sliceHom_ext rfl (heq_of_eq (hd.2 _ _)),
   fun _ => rfl, fun _ => rfl⟩

end Disc

theorem plift_eq {p : Prop} (x y : PLift p) : x = y := by cases x; cases y; rfl

def sepC : TwoCat.{0} where
  Ob := PUnit
  Mor _ _ := Nat × Nat
  Cell {_ _} f g := PLift (f.1 + f.2 = g.1 + g.2 ∧ f.2 ≤ g.2)
  ops :=
    { idm := fun _ => (0, 0)
      cmp := fun g f => (g.1 + f.1, g.2 + f.2)
      idm_cmp := fun f => by simp
      cmp_idm := fun f => by simp
      cmp_assoc := fun h g f => by simp [Nat.add_assoc]
      idc := fun _ => ⟨⟨rfl, Nat.le_refl _⟩⟩
      vert := fun β α => ⟨⟨α.down.1.trans β.down.1, Nat.le_trans α.down.2 β.down.2⟩⟩
      idc_vert := fun _ => plift_eq _ _
      vert_idc := fun _ => plift_eq _ _
      vert_assoc := fun _ _ _ => plift_eq _ _
      horiz := fun β α => ⟨⟨by have := β.down.1; have := α.down.1; omega,
        by have := β.down.2; have := α.down.2; omega⟩⟩
      horiz_idc := fun _ _ => plift_eq _ _
      exchange := fun _ _ _ _ => plift_eq _ _
      horiz_idm_left := fun _ => plift_eq _ _
      horiz_idm_right := fun _ => plift_eq _ _
      horiz_assoc := fun _ _ _ => plift_eq _ _ }

theorem sep : ∃ (C : TwoCat.{0}) (c : C.Ob) (X Y : LaxOb C c),
      Nonempty (LaxMor C c X Y) ∧
      IsEmpty (CommTri C c X Y) ∧
      IsEmpty (OplaxMor C c X Y) ∧
      Nonempty (OplaxMor C c Y X) ∧
      IsEmpty (LaxMor C c Y X) := by
  refine ⟨sepC, PUnit.unit, ⟨PUnit.unit, ((1 : Nat), (0 : Nat))⟩, ⟨PUnit.unit, ((0 : Nat), (1 : Nat))⟩,
    ⟨⟨((0 : Nat), (0 : Nat)), ⟨⟨by decide, by decide⟩⟩⟩⟩, ⟨fun s => ?_⟩, ⟨fun s => ?_⟩,
    ⟨⟨((0 : Nat), (0 : Nat)), ⟨⟨by decide, by decide⟩⟩⟩⟩, ⟨fun s => ?_⟩⟩
  · have h := congrArg Prod.snd s.tri
    change 1 + s.base.2 = 0 at h
    omega
  · have h := s.fill.down.2
    change 1 + s.base.2 ≤ 0 at h
    omega
  · have h := s.fill.down
    change 0 + 1 = (1 + s.base.1) + (0 + s.base.2) ∧ 1 ≤ 0 + s.base.2 at h
    omega

theorem discEquiv {C : TwoCat.{u}} {c : C.Ob} (hd : LocDiscrete C) (X Y : LaxOb C c) :
    ∃ e : LaxMor C c X Y ≃ CommTri C c X Y, ∀ u, (e u).base = u.base := by
  obtain ⟨f, g, h1, h2, h3⟩ := discBij hd X Y
  exact ⟨⟨f, g, h1, h2⟩, h3⟩

end LaxOverProof

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  refine ⟨fun C c => ⟨LaxOverProof.sliceStr C c,
    ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => HEq.rfl⟩,
    ⟨LaxOverProof.commaStr C c, ⟨LaxOverProof.theIso C c⟩⟩,
    fun X => ⟨⟨LaxOverProof.toCone, LaxOverProof.ofCone, LaxOverProof.ofCone_toCone,
      LaxOverProof.toCone_ofCone⟩⟩,
    fun hd => ⟨LaxOverProof.locDisc hd, LaxOverProof.discEquiv hd⟩⟩, LaxOverProof.sep⟩

