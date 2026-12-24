import OMAStatements.S_mo_466899
import Mathlib
-- Credit: @pankajarm

namespace OMA.X150w5A

open OMA.S_mo_466899

instance instAddHom (A : PreAddCat) (X Y : A.Obj) : Add (A.Hom X Y) := ⟨A.add⟩
instance instZeroHom (A : PreAddCat) (X Y : A.Obj) : Zero (A.Hom X Y) := ⟨A.zero X Y⟩
instance instNegHom (A : PreAddCat) (X Y : A.Obj) : Neg (A.Hom X Y) := ⟨A.neg⟩

instance instGrpHom (A : PreAddCat) (X Y : A.Obj) : AddCommGroup (A.Hom X Y) :=
  { AddGroup.ofLeftAxioms (fun a b c => A.add_assoc a b c) (fun a => A.zero_add a)
      (fun a => by
        show A.add (A.neg a) a = A.zero X Y
        rw [A.add_comm]; exact A.add_neg a) with
    add_comm := fun a b => A.add_comm a b }

section basics
variable {A : PreAddCat}

def compL {X Y Z : A.Obj} (h : A.Hom Y Z) : A.Hom X Y →+ A.Hom X Z where
  toFun := A.comp h
  map_zero' := A.comp_zero h
  map_add' := A.comp_add h

def compR {X Y Z : A.Obj} (f : A.Hom X Y) : A.Hom Y Z →+ A.Hom X Z where
  toFun := fun g => A.comp g f
  map_zero' := A.zero_comp f
  map_add' := fun g g' => A.add_comp g g' f

theorem comp_add' {X Y Z : A.Obj} (h : A.Hom Y Z) (f g : A.Hom X Y) :
    A.comp h (f + g) = A.comp h f + A.comp h g := A.comp_add h f g
theorem add_comp' {X Y Z : A.Obj} (f g : A.Hom Y Z) (h : A.Hom X Y) :
    A.comp (f + g) h = A.comp f h + A.comp g h := A.add_comp f g h
theorem comp_zero' {X Y Z : A.Obj} (h : A.Hom Y Z) : A.comp h (0 : A.Hom X Y) = 0 :=
  A.comp_zero h
theorem zero_comp' {X Y Z : A.Obj} (f : A.Hom X Y) : A.comp (0 : A.Hom Y Z) f = 0 :=
  A.zero_comp f
theorem comp_neg' {X Y Z : A.Obj} (h : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp h (-f) = -A.comp h f := (compL h).map_neg f
theorem neg_comp' {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp (-g) f = -A.comp g f := (compR f).map_neg g

end basics

/-! ## Stable quotient -/

def I (A : PreAddCat) (P : A.Obj → Prop) (X Y : A.Obj) : AddSubgroup (A.Hom X Y) where
  carrier := {f | FactorIdeal A P f}
  add_mem' := fun ha hb => FactorIdeal.add ha hb
  zero_mem' := FactorIdeal.zero X Y
  neg_mem' := fun ha => FactorIdeal.neg ha

theorem FI_left {A : PreAddCat} {P : A.Obj → Prop} {X Y Z : A.Obj} (h : A.Hom Y Z)
    {f : A.Hom X Y} (hf : FactorIdeal A P f) : FactorIdeal A P (A.comp h f) := by
  induction hf with
  | zero => rw [A.comp_zero]; exact FactorIdeal.zero _ _
  | factor hp g k => rw [← A.comp_assoc]; exact FactorIdeal.factor hp _ _
  | add _ _ ih1 ih2 => rw [A.comp_add]; exact FactorIdeal.add ih1 ih2
  | neg _ ih => exact (show A.comp h (A.neg _) = A.neg (A.comp h _) from comp_neg' _ _) ▸
      FactorIdeal.neg ih

theorem FI_right {A : PreAddCat} {P : A.Obj → Prop} {X Y Z : A.Obj} (k : A.Hom X Y)
    {f : A.Hom Y Z} (hf : FactorIdeal A P f) : FactorIdeal A P (A.comp f k) := by
  induction hf with
  | zero => rw [A.zero_comp]; exact FactorIdeal.zero _ _
  | factor hp g h => rw [A.comp_assoc]; exact FactorIdeal.factor hp _ _
  | add _ _ ih1 ih2 => rw [A.add_comp]; exact FactorIdeal.add ih1 ih2
  | neg _ ih => exact (show A.comp (A.neg _) k = A.neg (A.comp _ k) from neg_comp' _ _) ▸
      FactorIdeal.neg ih

abbrev QH (A : PreAddCat) (P : A.Obj → Prop) (X Y : A.Obj) : Type := A.Hom X Y ⧸ I A P X Y

def qcomp {A : PreAddCat} {P : A.Obj → Prop} {X Y Z : A.Obj} :
    QH A P Y Z → QH A P X Y → QH A P X Z :=
  Quotient.map₂ (fun g f => A.comp g f) (by
    intro a₁ b₁ h₁ a₂ b₂ h₂
    have h₁' : -a₁ + b₁ ∈ I A P Y Z := QuotientAddGroup.leftRel_apply.mp h₁
    have h₂' : -a₂ + b₂ ∈ I A P X Y := QuotientAddGroup.leftRel_apply.mp h₂
    apply QuotientAddGroup.leftRel_apply.mpr
    have e : -(A.comp a₁ a₂) + A.comp b₁ b₂ =
        A.comp (-a₁ + b₁) a₂ + A.comp b₁ (-a₂ + b₂) := by
      rw [add_comp', comp_add', neg_comp', comp_neg']; abel
    rw [e]
    exact FactorIdeal.add (FI_right _ h₁') (FI_left _ h₂'))

theorem qcomp_mk {A : PreAddCat} {P : A.Obj → Prop} {X Y Z : A.Obj} (g : A.Hom Y Z)
    (f : A.Hom X Y) :
    qcomp (P := P) (QuotientAddGroup.mk g) (QuotientAddGroup.mk f) =
      QuotientAddGroup.mk (A.comp g f) := rfl

def stabCat (A : PreAddCat) (P : A.Obj → Prop) : PreAddCat where
  Obj := A.Obj
  Hom X Y := QH A P X Y
  id X := QuotientAddGroup.mk (A.id X)
  comp := qcomp
  id_comp := by
    intro X Y f
    induction f using QuotientAddGroup.induction_on with
    | H f => rw [qcomp_mk, A.id_comp]
  comp_id := by
    intro X Y f
    induction f using QuotientAddGroup.induction_on with
    | H f => rw [qcomp_mk, A.comp_id]
  comp_assoc := by
    intro W X Y Z h g f
    induction h using QuotientAddGroup.induction_on with
    | H h =>
    induction g using QuotientAddGroup.induction_on with
    | H g =>
    induction f using QuotientAddGroup.induction_on with
    | H f => rw [qcomp_mk, qcomp_mk, qcomp_mk, qcomp_mk, A.comp_assoc]
  zero X Y := 0
  add := fun f g => f + g
  neg := fun f => -f
  add_assoc := fun f g h => add_assoc f g h
  add_comm := fun f g => add_comm f g
  zero_add := fun f => zero_add f
  add_neg := fun f => add_neg_cancel f
  comp_zero := by
    intro X Y Z f
    induction f using QuotientAddGroup.induction_on with
    | H f =>
      rw [← QuotientAddGroup.mk_zero, qcomp_mk, comp_zero']; rfl
  zero_comp := by
    intro X Y Z f
    induction f using QuotientAddGroup.induction_on with
    | H f =>
      rw [← QuotientAddGroup.mk_zero, qcomp_mk, zero_comp']; rfl
  comp_add := by
    intro X Y Z h f g
    induction h using QuotientAddGroup.induction_on with
    | H h =>
    induction f using QuotientAddGroup.induction_on with
    | H f =>
    induction g using QuotientAddGroup.induction_on with
    | H g =>
      rw [← QuotientAddGroup.mk_add, qcomp_mk, qcomp_mk, qcomp_mk, comp_add',
        QuotientAddGroup.mk_add]
  add_comp := by
    intro X Y Z f g h
    induction h using QuotientAddGroup.induction_on with
    | H h =>
    induction f using QuotientAddGroup.induction_on with
    | H f =>
    induction g using QuotientAddGroup.induction_on with
    | H g =>
      rw [← QuotientAddGroup.mk_add, qcomp_mk, qcomp_mk, qcomp_mk, add_comp',
        QuotientAddGroup.mk_add]
  zeroObj := A.zeroObj
  zeroObj_hom_left := by
    intro X f
    induction f using QuotientAddGroup.induction_on with
    | H f =>
      show (QuotientAddGroup.mk f : QH A P _ _) = QuotientAddGroup.mk 0
      rw [A.zeroObj_hom_left X f]; rfl
  zeroObj_hom_right := by
    intro X f
    induction f using QuotientAddGroup.induction_on with
    | H f =>
      show (QuotientAddGroup.mk f : QH A P _ _) = QuotientAddGroup.mk 0
      rw [A.zeroObj_hom_right X f]; rfl

abbrev quotF (A : PreAddCat) (P : A.Obj → Prop) : AddFunctor A (stabCat A P) where
  obj := fun X => X
  map := fun f => (QuotientAddGroup.mk f : QH A P _ _)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_zero := fun _ _ => rfl

def Fhom {A B : PreAddCat} (F : AddFunctor A B) (X Y : A.Obj) :
    A.Hom X Y →+ B.Hom (F.obj X) (F.obj Y) where
  toFun := F.map
  map_zero' := F.map_zero X Y
  map_add' := F.map_add

theorem F_kill {A B : PreAddCat} {P : A.Obj → Prop} (F : AddFunctor A B)
    (hF : ∀ p, P p → F.map (A.id p) = B.zero (F.obj p) (F.obj p))
    {X Y : A.Obj} {f : A.Hom X Y} (hf : FactorIdeal A P f) : F.map f = 0 := by
  induction hf with
  | zero => exact F.map_zero X Y
  | factor hp g h =>
    rw [F.map_comp]
    have : F.map h = B.zero _ _ := by
      rw [← A.id_comp h, F.map_comp, hF _ hp, B.zero_comp]
    rw [this, B.comp_zero]; rfl
  | add _ _ ih1 ih2 =>
    rw [F.map_add]; show F.map _ + F.map _ = 0; rw [ih1, ih2, add_zero]
  | neg _ ih =>
    show (Fhom F _ _) (-_) = 0
    rw [map_neg]; show -(F.map _) = 0; rw [ih, neg_zero]

def liftMap {A B : PreAddCat} {P : A.Obj → Prop} (F : AddFunctor A B)
    (hF : ∀ p, P p → F.map (A.id p) = B.zero (F.obj p) (F.obj p)) {X Y : A.Obj}
    (q : QH A P X Y) : B.Hom (F.obj X) (F.obj Y) :=
  QuotientAddGroup.lift (I A P X Y) (Fhom F X Y) (fun _ hf => F_kill F hF hf) q

abbrev stabData (A : PreAddCat) (P : A.Obj → Prop) : StableQuotientData A P where
  cat := stabCat A P
  quot := quotF A P
  quot_full := by
    intro X Y h
    induction h using QuotientAddGroup.induction_on with
    | H f => exact ⟨f, rfl⟩
  quot_ker := by
    intro X Y f g
    show (QuotientAddGroup.mk f : QH A P _ _) = QuotientAddGroup.mk g ↔ _
    rw [QuotientAddGroup.eq]
    change -f + g ∈ I A P X Y ↔ f + -g ∈ I A P X Y
    rw [← neg_mem_iff (x := f + -g), neg_add, neg_neg]
  kills_P := by
    intro p hp
    show (QuotientAddGroup.mk (A.id p) : QH A P _ _) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    have := FactorIdeal.factor (A := A) (P := P) hp (A.id p) (A.id p)
    rwa [A.id_comp] at this
  univ := by
    intro B F hF
    refine ⟨{ obj := F.obj
              map := fun {X Y} q => liftMap F hF (X := X) (Y := Y) q
              map_id := fun X => F.map_id X
              map_comp := ?_
              map_add := ?_
              map_zero := ?_ }, fun _ => rfl, fun _ => HEq.rfl⟩
    · intro X Y Z g f
      induction g using QuotientAddGroup.induction_on with
      | H g =>
      induction f using QuotientAddGroup.induction_on with
      | H f => exact F.map_comp g f
    · intro X Y f g
      exact map_add _ f g
    · intro X Y
      exact map_zero _

/-! ## Freyd envelope -/

section freyd
variable {T : PreAddCat}

def frel (A B : FreydObj T) : Setoid (FreydPreHom T A B) where
  r := FreydRel T A B
  iseqv := {
    refl := fun α => ⟨0, by rw [comp_zero']; exact (add_neg_cancel _).symm⟩
    symm := by
      rintro α β ⟨s, hs⟩
      refine ⟨-s, ?_⟩
      rw [comp_neg']
      change T.comp B.mor s = α.fTgt + -β.fTgt at hs
      change _ = β.fTgt + -α.fTgt
      rw [hs]; abel
    trans := by
      rintro α β γ ⟨s, hs⟩ ⟨t, ht⟩
      refine ⟨s + t, ?_⟩
      change T.comp B.mor s = α.fTgt + -β.fTgt at hs
      change T.comp B.mor t = β.fTgt + -γ.fTgt at ht
      change _ = α.fTgt + -γ.fTgt
      rw [comp_add', hs, ht]; abel }

theorem mk_eq_of_tgt {A B : FreydObj T} {α β : FreydPreHom T A B} (h : α.fTgt = β.fTgt) :
    (Quotient.mk (frel A B) α) = Quotient.mk (frel A B) β :=
  Quotient.sound ⟨0, by
    rw [comp_zero', h]; exact (add_neg_cancel _).symm⟩

def pzero (A B : FreydObj T) : FreydPreHom T A B :=
  ⟨0, 0, by rw [comp_zero', zero_comp']⟩

def padd {A B : FreydObj T} (α β : FreydPreHom T A B) : FreydPreHom T A B :=
  ⟨α.fSrc + β.fSrc, α.fTgt + β.fTgt, by rw [comp_add', add_comp', α.comm, β.comm]⟩

def pneg {A B : FreydObj T} (α : FreydPreHom T A B) : FreydPreHom T A B :=
  ⟨-α.fSrc, -α.fTgt, by rw [comp_neg', neg_comp', α.comm]⟩

def pid (A : FreydObj T) : FreydPreHom T A A :=
  ⟨T.id _, T.id _, by rw [T.comp_id, T.id_comp]⟩

def pcomp {A B C : FreydObj T} (β : FreydPreHom T B C) (α : FreydPreHom T A B) :
    FreydPreHom T A C :=
  ⟨T.comp β.fSrc α.fSrc, T.comp β.fTgt α.fTgt, by
    rw [← T.comp_assoc, β.comm, T.comp_assoc, α.comm, T.comp_assoc]⟩

abbrev FH (A B : FreydObj T) : Type := Quotient (frel A B)

def fcomp {A B C : FreydObj T} : FH B C → FH A B → FH A C :=
  Quotient.map₂ pcomp (by
    rintro β β' ⟨t, ht⟩ α α' ⟨s, hs⟩
    change T.comp C.mor t = β.fTgt + -β'.fTgt at ht
    change T.comp B.mor s = α.fTgt + -α'.fTgt at hs
    refine ⟨T.comp β.fSrc s + T.comp t α'.fTgt, ?_⟩
    change _ = T.comp β.fTgt α.fTgt + -(T.comp β'.fTgt α'.fTgt)
    rw [comp_add', ← T.comp_assoc, β.comm, T.comp_assoc, hs, ← T.comp_assoc, ht,
      comp_add', add_comp', comp_neg', neg_comp']
    abel)

def fadd {A B : FreydObj T} : FH A B → FH A B → FH A B :=
  Quotient.map₂ padd (by
    rintro β β' ⟨t, ht⟩ α α' ⟨s, hs⟩
    change T.comp B.mor t = β.fTgt + -β'.fTgt at ht
    change T.comp B.mor s = α.fTgt + -α'.fTgt at hs
    refine ⟨t + s, ?_⟩
    change _ = (β.fTgt + α.fTgt) + -(β'.fTgt + α'.fTgt)
    rw [comp_add', ht, hs]; abel)

def fneg {A B : FreydObj T} : FH A B → FH A B :=
  Quotient.map pneg (by
    rintro α α' ⟨s, hs⟩
    change T.comp B.mor s = α.fTgt + -α'.fTgt at hs
    refine ⟨-s, ?_⟩
    change _ = -α.fTgt + - -α'.fTgt
    rw [comp_neg', hs]; abel)

def zF (T : PreAddCat) : FreydObj T := ⟨T.zeroObj, T.zeroObj, T.zero _ _⟩

variable (T) in
def freydCat : PreAddCat where
  Obj := FreydObj T
  Hom A B := FH A B
  id A := Quotient.mk _ (pid A)
  comp := fcomp
  id_comp := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (T.id_comp _)
  comp_id := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (T.comp_id _)
  comp_assoc := by
    intro W X Y Z h g f
    induction h using Quotient.inductionOn with
    | h h =>
    induction g using Quotient.inductionOn with
    | h g =>
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (T.comp_assoc _ _ _)
  zero X Y := Quotient.mk _ (pzero X Y)
  add := fadd
  neg := fneg
  add_assoc := by
    intro X Y f g h
    induction h using Quotient.inductionOn with
    | h h =>
    induction g using Quotient.inductionOn with
    | h g =>
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (add_assoc _ _ _)
  add_comm := by
    intro X Y f g
    induction g using Quotient.inductionOn with
    | h g =>
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (add_comm _ _)
  zero_add := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (zero_add _)
  add_neg := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (add_neg_cancel _)
  comp_zero := by
    intro X Y Z f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (comp_zero' _)
  zero_comp := by
    intro X Y Z f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (zero_comp' _)
  comp_add := by
    intro X Y Z h f g
    induction h using Quotient.inductionOn with
    | h h =>
    induction g using Quotient.inductionOn with
    | h g =>
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (comp_add' _ _ _)
  add_comp := by
    intro X Y Z f g h
    induction h using Quotient.inductionOn with
    | h h =>
    induction g using Quotient.inductionOn with
    | h g =>
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (add_comp' _ _ _)
  zeroObj := zF T
  zeroObj_hom_left := by
    intro X f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (T.zeroObj_hom_left _ _)
  zeroObj_hom_right := by
    intro X f
    induction f using Quotient.inductionOn with
    | h f => exact mk_eq_of_tgt (T.zeroObj_hom_right _ _)

abbrev eObj (X : T.Obj) : FreydObj T := ⟨T.zeroObj, X, T.zero _ _⟩

def eMap {X Y : T.Obj} (f : T.Hom X Y) : FreydPreHom T (eObj X) (eObj Y) :=
  ⟨T.zero _ _, f, by
    show T.comp (T.zero _ _) (T.zero _ _) = T.comp f (T.zero _ _)
    rw [T.zero_comp, T.comp_zero]⟩

variable (T) in
abbrev embedF : AddFunctor T (freydCat T) where
  obj := eObj
  map := fun f => Quotient.mk _ (eMap f)
  map_id := fun _ => mk_eq_of_tgt rfl
  map_comp := fun _ _ => mk_eq_of_tgt rfl
  map_add := fun _ _ => mk_eq_of_tgt rfl
  map_zero := fun _ _ => mk_eq_of_tgt rfl

def cproj (A : FreydObj T) : FreydPreHom T (eObj A.tgt) A :=
  ⟨T.zero _ _, T.id A.tgt, by
    show T.comp A.mor (T.zero _ _) = T.comp (T.id A.tgt) (T.zero _ _)
    rw [T.comp_zero, T.id_comp]⟩

variable (T) in
abbrev freydData : FreydEnvelopeData T where
  cat := freydCat T
  mkObj := fun A => A
  mkObj_surj := fun M => ⟨M, rfl⟩
  mkHom := fun α => Quotient.mk _ α
  mkHom_ker := fun α β => Quotient.eq
  embed := embedF T
  embed_full := by
    intro X Y h
    induction h using Quotient.inductionOn with
    | h a => exact ⟨a.fTgt, mk_eq_of_tgt rfl⟩
  embed_faithful := by
    intro X Y f g h
    obtain ⟨s, hs⟩ := Quotient.exact h
    change T.comp (T.zero _ _) s = f + -g at hs
    rw [T.zero_comp] at hs
    exact add_neg_eq_zero.mp hs.symm
  cokernel_proj := fun A => Quotient.mk _ (cproj A)
  cokernel_zero := by
    intro A
    refine Quotient.sound ⟨T.id A.src, ?_⟩
    show T.comp A.mor (T.id A.src) = T.comp (T.id A.tgt) A.mor + -0
    rw [T.comp_id, T.id_comp, neg_zero, add_zero]
  cokernel_univ := by
    intro A B ψ
    induction ψ using Quotient.inductionOn with
    | h ψ0 =>
    intro hψ
    obtain ⟨s, hs⟩ := Quotient.exact hψ
    change T.comp B.mor s = T.comp ψ0.fTgt A.mor + -0 at hs
    rw [neg_zero, add_zero] at hs
    refine ⟨Quotient.mk _ ⟨s, ψ0.fTgt, hs⟩, mk_eq_of_tgt (T.comp_id _), ?_⟩
    intro χ'
    induction χ' using Quotient.inductionOn with
    | h γ =>
    intro hγ
    obtain ⟨t, ht⟩ := Quotient.exact hγ
    change T.comp B.mor t = T.comp γ.fTgt (T.id _) + -ψ0.fTgt at ht
    rw [T.comp_id] at ht
    exact Quotient.sound ⟨t, ht⟩

end freyd

theorem split_id_zero (T : PreAddCat) (hT : IsSplitPreAdd T) (A : FreydObj T) :
    (stabData (freydData T).cat (fun A => ∃ X : T.Obj, A = (freydData T).embed.obj X)).cat.id A
      = (stabData (freydData T).cat
          (fun A => ∃ X : T.Obj, A = (freydData T).embed.obj X)).cat.zero A A := by
  obtain ⟨C, p, i, s, hpf, hpi, hsum⟩ := hT A.mor
  let g : FreydPreHom T (eObj C) A := ⟨T.zero _ _, i, by
    show T.comp A.mor (T.zero _ _) = T.comp i (T.zero _ _)
    rw [T.comp_zero, T.comp_zero]⟩
  let h : FreydPreHom T A (eObj C) := ⟨T.zero _ _, p, by
    show T.comp (T.zero _ _) (T.zero _ _) = T.comp p A.mor
    rw [T.zero_comp, hpf]⟩
  have e : (freydCat T).id A =
      (freydCat T).comp (Quotient.mk _ g) (Quotient.mk _ h) := by
    refine Quotient.sound ⟨s, ?_⟩
    show T.comp A.mor s = T.id A.tgt + -(T.comp i p)
    exact eq_add_neg_of_add_eq hsum
  refine ((stabData _ _).quot_ker ((freydCat T).id A) ((freydCat T).zero A A)).mpr ?_
  show FactorIdeal _ _ _
  rw [e]
  exact FactorIdeal.add (FactorIdeal.factor ⟨C, rfl⟩ _ _) (FactorIdeal.neg (FactorIdeal.zero _ _))

/-! ## A concrete split nontrivial category -/

abbrev BH (a b : Bool) : Type := {x : ZMod 2 // (a = true ∧ b = true) ∨ x = 0}

def bcat : PreAddCat where
  Obj := Bool
  Hom := BH
  id a := ⟨if a = true then 1 else 0, by cases a <;> simp⟩
  comp := fun {a b c} g f => ⟨g.1 * f.1, by
    rcases g with ⟨g, hg⟩
    rcases f with ⟨f, hf⟩
    rcases hg with ⟨_, h2⟩ | h2
    · rcases hf with ⟨h1, _⟩ | h1
      · exact Or.inl ⟨h1, h2⟩
      · right; simp [h1]
    · right; simp [h2]⟩
  id_comp := by
    rintro a b ⟨f, hf⟩
    apply Subtype.ext
    rcases hf with ⟨_, h⟩ | h
    · subst h; simp
    · simp [h]
  comp_id := by
    rintro a b ⟨f, hf⟩
    apply Subtype.ext
    rcases hf with ⟨h, _⟩ | h
    · subst h; simp
    · simp [h]
  comp_assoc := by
    intro W X Y Z h g f
    apply Subtype.ext
    exact mul_assoc _ _ _
  zero a b := ⟨0, Or.inr rfl⟩
  add := fun f g => ⟨f.1 + g.1, by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    rcases hf with h | h
    · exact Or.inl h
    · rcases hg with h' | h'
      · exact Or.inl h'
      · right; simp [h, h']⟩
  neg := fun f => ⟨-f.1, by
    rcases f with ⟨f, hf⟩
    rcases hf with h | h
    · exact Or.inl h
    · right; simp [h]⟩
  add_assoc := fun f g h => Subtype.ext (add_assoc _ _ _)
  add_comm := fun f g => Subtype.ext (add_comm _ _)
  zero_add := fun f => Subtype.ext (zero_add _)
  add_neg := fun f => Subtype.ext (add_neg_cancel _)
  comp_zero := fun f => Subtype.ext (mul_zero _)
  zero_comp := fun f => Subtype.ext (zero_mul _)
  comp_add := fun h f g => Subtype.ext (mul_add _ _ _)
  add_comp := fun f g h => Subtype.ext (add_mul _ _ _)
  zeroObj := false
  zeroObj_hom_left := by
    rintro X ⟨f, hf⟩
    apply Subtype.ext
    rcases hf with ⟨h, _⟩ | h
    · exact absurd h (by simp)
    · exact h
  zeroObj_hom_right := by
    rintro X ⟨f, hf⟩
    apply Subtype.ext
    rcases hf with ⟨_, h⟩ | h
    · exact absurd h (by simp)
    · exact h

theorem bcat_split : IsSplitPreAdd bcat := by
  intro (X : Bool) (Y : Bool) f
  by_cases hf : f.1 = 0
  · refine ⟨Y, bcat.id Y, bcat.id Y, bcat.zero Y X, ?_, ?_, ?_⟩
    · apply Subtype.ext
      show (if Y = true then (1 : ZMod 2) else 0) * f.1 = 0
      rw [hf, mul_zero]
    · apply Subtype.ext
      show (if Y = true then (1 : ZMod 2) else 0) * (if Y = true then 1 else 0) =
        (if Y = true then 1 else 0)
      cases Y <;> simp
    · apply Subtype.ext
      show f.1 * 0 + (if Y = true then (1 : ZMod 2) else 0) * (if Y = true then 1 else 0) =
        (if Y = true then 1 else 0)
      cases Y <;> simp
  · have hXY : X = true ∧ Y = true := by
      rcases f.2 with h | h
      · exact h
      · exact absurd h hf
    have hf1 : f.1 = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hf
    obtain ⟨rfl, rfl⟩ := hXY
    refine ⟨false, bcat.zero true false, bcat.zero false true, bcat.id true, ?_, ?_, ?_⟩
    · exact Subtype.ext (zero_mul _)
    · exact Subtype.ext (mul_zero _)
    · apply Subtype.ext
      show f.1 * (if true = true then (1 : ZMod 2) else 0) + 0 * 0 =
        (if true = true then 1 else 0)
      rw [hf1]; simp

theorem bcat_nontrivial : IsNonTrivial bcat := by
  refine ⟨true, fun h => ?_⟩
  have := congrArg Subtype.val h
  revert this
  show (if true = true then (1 : ZMod 2) else 0) ≠ 0
  decide

theorem solution' : type_of% @OMA.S_mo_466899.main := by
  refine ⟨fun A P => ⟨stabData A P⟩, fun T => ?_, ⟨bcat, bcat_split, bcat_nontrivial⟩⟩
  refine ⟨freydData T, stabData _ _, ?_, ?_, ?_⟩
  · intro X
    rw [(freydData T).embed.map_id, (stabData _ _).quot.map_id]
    exact (stabData _ _).kills_P _ ⟨X, rfl⟩
  · intro hT A
    exact split_id_zero T hT A
  · intro hT hN ⟨η, hη⟩
    obtain ⟨X, hX⟩ := hN
    apply hX
    apply hη
    rw [η.map_id, η.map_zero]
    exact split_id_zero T hT (η.obj X)

end OMA.X150w5A

theorem OMA.solution : type_of% @OMA.S_mo_466899.main := OMA.X150w5A.solution'
