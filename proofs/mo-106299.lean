import OMAStatements.S_mo_106299
import Mathlib.Data.Int.Init

open OMA.S_mo_106299

namespace OMA.P_mo_106299

def idHom (A : AbGroup) : AbHom A A := ⟨id, fun _ _ => rfl⟩

def isoRefl (A : AbGroup) : AbIso A A := ⟨idHom A, idHom A, fun _ => rfl, fun _ => rfl⟩

def isoComp {A B C : AbGroup} (f : AbIso A B) (g : AbIso B C) : AbIso A C where
  toHom := ⟨g.toHom.toFun ∘ f.toHom.toFun, fun x y => by
    simp only [Function.comp_apply, f.toHom.map_add, g.toHom.map_add]⟩
  invHom := ⟨f.invHom.toFun ∘ g.invHom.toFun, fun x y => by
    simp only [Function.comp_apply, g.invHom.map_add, f.invHom.map_add]⟩
  left_inv x := by simp only [Function.comp_apply, g.left_inv, f.left_inv]
  right_inv x := by simp only [Function.comp_apply, f.right_inv, g.right_inv]

theorem mapZero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h' := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h'
  exact h'.symm

theorem zeroOfIso {A B : AbGroup} (f : AbIso A B) (h : IsZeroAb B) : IsZeroAb A := by
  intro x
  have e : f.toHom.toFun x = f.toHom.toFun A.zero :=
    (h _).trans (h _).symm
  simpa only [f.left_inv] using congrArg f.invHom.toFun e

theorem zeroInv {E : FrobModule} (h : IsZeroAb E.base) : IsZeroAb (FrobInvariants E) :=
  fun x => Subtype.ext (h x.val)

theorem zeroCoinv {H : FrobModule} (h : IsZeroAb H.base) : IsZeroAb (FrobCoinvariants H) :=
  fun x => Quotient.inductionOn x (fun a => congrArg (Quotient.mk (FrobCoinvSetoid H)) (h a))

theorem zeroMixed {H E : FrobModule} {M : AbGroup}
    (f : MixedExtSequence H E M) (h : IsZeroAb H.base) (e : IsZeroAb E.base) : IsZeroAb M := by
  intro y
  obtain ⟨x, rfl⟩ := (f.exact_mid y).mp (zeroInv e _)
  rw [zeroCoinv h x, mapZero]

def reduceExt {S : ClosedSpace} (P : PerverseSupportSystem S) (Y W : S.Closed)
    (h : SubClosed S Y S.top) (i : SubClosed S W S.top)
    (j : SubClosed S (S.inter Y W) Y) (l : SubClosed S (S.inter Y W) W)
    (A : (P.cat Y).Obj) (B : (P.cat W).Obj) (k : Int) :
    AbIso (Ext (P.cat S.top) k (P.push h A) (P.push i B))
      (Ext (P.cat (S.inter Y W)) k (P.pullStar j A) (P.pullShriek l B)) :=
  isoComp (P.pushShiftIso i k _ _) <|
    isoComp (P.adjPushShriek h _ _) <|
    isoComp (P.baseChangeIso Y W h i j l _ _) <|
    isoComp (P.adjStarPush j _ _) <|
    ⟨(P.pullShriekShiftIso l k _ _).invHom, (P.pullShriekShiftIso l k _ _).toHom,
      (P.pullShriekShiftIso l k _ _).right_inv, (P.pullShriekShiftIso l k _ _).left_inv⟩

theorem orthoExt (C : TStructureCat) (A B : C.Obj) (a : InLe C (-1) A)
    (b : InGe C 1 B) (k : Int) (hk : k ≤ 1) : IsZeroAb (Ext C k A B) := by
  have down (n : Nat) : InGe C (1 - (n : Int)) B := by
    induction n with
    | zero => simpa using b
    | succ n ih =>
      apply C.ge0_mono
      apply (C.ge0_shift_add _ _ _).mpr
      rw [show (1 : Int) - ((n + 1 : Nat) : Int) + 1 = 1 - (n : Int) by omega]
      exact ih
  have bk : InGe C k B := by
    rw [show k = 1 - ((1 - k).toNat : Int) by omega]
    exact down (1 - k).toNat
  apply zeroOfIso (C.shiftHomIso (-1) _ _)
  apply C.ortho _ _ a
  apply (C.ge0_shift_add _ _ _).mpr
  apply (C.ge0_shift_add _ _ _).mpr
  change C.ge0 (C.shift (k + (-1 + 1)) B)
  simpa [InGe] using bk

def trivialGroup : AbGroup :=
  ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

def intGroup : AbGroup :=
  ⟨Int, 0, (· + ·), Neg.neg, Int.add_assoc, Int.add_comm, Int.zero_add, Int.add_left_neg⟩

def identFrob (A : AbGroup) : FrobModule := ⟨A, idHom A⟩

def seqInv (H E : FrobModule) (h : IsZeroAb H.base) :
    MixedExtSequence H E (FrobInvariants E) where
  iota := ⟨fun _ => _, fun _ _ => ((FrobInvariants E).zero_add _).symm⟩
  pi := idHom _
  exact_mid y := ⟨fun hy => ⟨(FrobCoinvariants H).zero, hy.symm⟩, fun ⟨_, hy⟩ => hy.symm⟩
  iota_inj x _ := zeroCoinv h x
  pi_surj z := ⟨z, rfl⟩

def seqCoinv (H E : FrobModule) (h : IsZeroAb E.base) :
    MixedExtSequence H E (FrobCoinvariants H) where
  iota := idHom _
  pi := ⟨fun _ => _, fun _ _ => ((FrobInvariants E).zero_add _).symm⟩
  exact_mid y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  iota_inj _ hx := hx
  pi_surj z := ⟨(FrobCoinvariants H).zero, (zeroInv h z).symm⟩

def gradedShift (k : Int) (A : Nat × Int) : Nat × Int := (A.1, A.2 + k)

def gradedHom (Y : CrossClosed) (A B : Nat × Int) : AbGroup :=
  if Y ≠ .empty ∧ A.1 ≤ 1 ∧ B.1 = 2 ∧ B.2 = A.2 + (A.1 : Int) + 1
    then intGroup else trivialGroup

def gradedCat (Y : CrossClosed) : TStructureCat where
  Obj := Nat × Int
  Hom := gradedHom Y
  shift := gradedShift
  shiftHomIso k A B := by
    have e : B.2 + k = A.2 + k + (A.1 : Int) + 1 ↔ B.2 = A.2 + (A.1 : Int) + 1 := by omega
    simpa only [gradedHom, gradedShift, e] using isoRefl (gradedHom Y A B)
  shiftAddIso a b A B := by
    have e : gradedShift b (gradedShift a B) = gradedShift (a + b) B := by
      simp [gradedShift, Int.add_assoc]
    rw [e]
    exact isoRefl _
  shiftZeroRight A B := by
    have e : gradedShift 0 B = B := by cases B <;> simp [gradedShift]
    rw [e]
    exact isoRefl _
  le0 A := A.1 ≤ 1 → -(A.1 : Int) ≤ A.2
  ge0 B := B.1 = 2 → B.2 ≤ 1
  le0_shift_add a b A := by simp [gradedShift, Int.add_assoc]
  ge0_shift_add a b A := by simp [gradedShift, Int.add_assoc]
  ortho A B ha hb := by
    unfold gradedHom
    split
    · rename_i h
      have h₁ := ha h.2.1
      have h₂ := hb h.2.2.1
      have h₃ := h.2.2.2
      change B.2 + 1 ≤ 1 at h₂
      omega
    · intro x
      cases x
      rfl
  le0_mono A h ha := by change -(A.1 : Int) ≤ A.2 + 1; have := h ha; omega
  ge0_mono A h ha := by have hh := h ha; change A.2 + 1 ≤ 1 at hh; omega

def inactive (Z : CrossClosed) (A : Nat × Int) : Nat × Int :=
  if Z = .empty then (3, 0) else A

def crossSystem : PerverseSupportSystem CrossSpace where
  cat := gradedCat
  push := fun {Z} {_} _ => inactive Z
  pullStar := fun {Z} {_} _ => inactive Z
  pullShriek := fun {Z} {_} _ => inactive Z
  adjStarPush := by
    intro Z Y h A B
    cases Z <;> cases Y <;> first
      | exact isoRefl _
      | exact False.elim (h CrossPt.p trivial)
      | (simp [gradedCat, gradedHom, inactive]; exact isoRefl _)
  adjPushShriek := by
    intro Z Y h A B
    cases Z <;> cases Y <;> first
      | exact isoRefl _
      | exact False.elim (h CrossPt.p trivial)
      | (simp [gradedCat, gradedHom, inactive]; exact isoRefl _)
  pushShiftIso := by
    intro Z Y h k A B
    cases Z <;> first
      | exact isoRefl _
      | (simp [gradedCat, gradedHom, gradedShift, inactive]; exact isoRefl _)
  pullShriekShiftIso := by intro Z Y h k A B; cases Z <;> exact isoRefl _
  baseChangeIso := by
    intro Y Z h i j l A B
    cases Y <;> cases Z <;> first
      | exact isoRefl _
      | (simp [gradedCat, gradedHom, inactive, CrossSpace, crossInter]; exact isoRefl _)

theorem concreteIE (Y : CrossClosed) (n : Nat) (hn : n ≠ 0 ∨ Y = .pt) :
    IsIntermediateExtension crossSystem Y (n, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · change (n ≤ 1 → -(n : Int) ≤ 0)
    omega
  · exact fun _ => (by decide : (0 : Int) ≤ 1)
  · intro Z h hp
    by_cases he : Z = .empty
    · subst Z
      exact ⟨fun h => False.elim ((by decide : ¬ 3 ≤ 1) h),
        fun h => False.elim ((by decide : ¬ 3 = 2) h)⟩
    have hn0 : n ≠ 0 := hn.resolve_right (fun hy => by
      subst Y
      apply hp.2
      intro x hx
      cases Z <;> cases x <;> simp_all [CrossSpace, crossMem])
    change (gradedCat Z).le0 (gradedShift (-1) (inactive Z (n, 0))) ∧
      (gradedCat Z).ge0 (gradedShift 1 (inactive Z (n, 0)))
    have hin : inactive Z (n, 0) = (n, 0) := if_neg he
    rw [hin]
    change (n ≤ 1 → -(n : Int) ≤ -1) ∧ (n = 2 → (1 : Int) ≤ 1)
    constructor <;> omega

theorem trivialZero : IsZeroAb trivialGroup := fun x => by cases x; rfl

theorem integerNonzero : ¬ IsZeroAb intGroup := by
  intro h
  have e := h (1 : Int)
  change (1 : Int) = 0 at e
  omega

theorem concrete :
    ∃ (P : PerverseSupportSystem CrossSpace)
      (h1 : SubClosed CrossSpace .curve1 .all)
      (h2 : SubClosed CrossSpace .curve2 .all)
      (h0 : SubClosed CrossSpace .pt .all)
      (F1 : (P.cat .curve1).Obj) (F2 : (P.cat .curve2).Obj) (F0 : (P.cat .pt).Obj)
      (H12 E12 : FrobModule) (Emix12 : AbGroup)
      (H02 E02 : FrobModule) (Emix02 : AbGroup),
      IsIntermediateExtension P .curve1 F1 ∧
      IsIntermediateExtension P .curve2 F2 ∧
      IsIntermediateExtension P .pt F0 ∧
      ¬ SubClosed CrossSpace .curve1 .curve2 ∧
      ¬ SubClosed CrossSpace .curve2 .curve1 ∧
      H12.base = (P.cat .all).Hom (P.push h1 F1) (P.push h2 F2) ∧
      E12.base = Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H12 E12 Emix12) ∧
      IsZeroAb ((P.cat .all).Hom (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb (Ext (P.cat .all) 1 (P.push h1 F1) (P.push h2 F2)) ∧
      IsZeroAb Emix12 ∧
      ¬ IsZeroAb (Ext (P.cat .all) 2 (P.push h1 F1) (P.push h2 F2)) ∧
      H02.base = (P.cat .all).Hom (P.push h0 F0) (P.push h2 F2) ∧
      E02.base = Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2) ∧
      Nonempty (MixedExtSequence H02 E02 Emix02) ∧
      ¬ IsZeroAb (Ext (P.cat .all) 1 (P.push h0 F0) (P.push h2 F2)) ∧
      ¬ IsZeroAb Emix02 := by
  let T := identFrob trivialGroup
  let I := identFrob intGroup
  refine ⟨crossSystem, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    (1, 0), (2, 0), (0, 0), T, T, FrobInvariants T, T, I, FrobInvariants I,
    concreteIE _ _ (Or.inl (by decide)), concreteIE _ _ (Or.inl (by decide)),
    concreteIE _ _ (Or.inr rfl), fun h => h CrossPt.u1 trivial, fun h => h CrossPt.u2 trivial,
    rfl, rfl, ⟨seqInv T T trivialZero⟩, trivialZero, trivialZero, zeroInv trivialZero,
    integerNonzero, rfl, rfl, ⟨seqInv T I trivialZero⟩, integerNonzero, ?_⟩
  intro h
  have e := congrArg Subtype.val (h ⟨(1 : Int), rfl⟩)
  change (1 : Int) = 0 at e
  omega

end OMA.P_mo_106299

open OMA.P_mo_106299

theorem OMA.solution : type_of% @OMA.S_mo_106299.main := by
  refine ⟨?_, concrete, ?_⟩
  · intro S P Y W h i j l A B
    have red := reduceExt P Y W h i j l A B
    have vanish (ha : IsIntermediateExtension P Y A) (hb : IsIntermediateExtension P W B)
        (hy : ¬ SubClosed S Y W) (hw : ¬ SubClosed S W Y) :
        ∀ k : Int, k ≤ 1 → IsZeroAb (Ext (P.cat S.top) k (P.push h A) (P.push i B)) := by
      have hj : ProperSubClosed S (S.inter Y W) Y := ⟨j, fun e => hy (fun x hx => l x (e x hx))⟩
      have hl : ProperSubClosed S (S.inter Y W) W := ⟨l, fun e => hw (fun x hx => j x (e x hx))⟩
      intro k hk
      exact zeroOfIso (red k) (orthoExt _ _ _ (ha.2.2 _ j hj).1 (hb.2.2 _ l hl).2 k hk)
    have homZero (f : ∀ k : Int, k ≤ 1 → IsZeroAb (Ext (P.cat S.top) k (P.push h A) (P.push i B))) :
        IsZeroAb ((P.cat S.top).Hom (P.push h A) (P.push i B)) :=
      zeroOfIso ⟨((P.cat S.top).shiftZeroRight _ _).invHom, ((P.cat S.top).shiftZeroRight _ _).toHom,
        ((P.cat S.top).shiftZeroRight _ _).right_inv, ((P.cat S.top).shiftZeroRight _ _).left_inv⟩ (f 0 (by decide))
    have mixed (ha : IsIntermediateExtension P Y A) (hb : IsIntermediateExtension P W B)
        (hy : ¬ SubClosed S Y W) (hw : ¬ SubClosed S W Y) :
        ∀ (H E : FrobModule) (M : AbGroup),
          H.base = (P.cat S.top).Hom (P.push h A) (P.push i B) →
          E.base = Ext (P.cat S.top) 1 (P.push h A) (P.push i B) →
          MixedExtSequence H E M → IsZeroAb M := by
      intro H E M eh ee f
      exact zeroMixed f (eh.symm ▸ homZero (vanish ha hb hy hw)) (ee.symm ▸ vanish ha hb hy hw 1 (by decide))
    refine ⟨fun k => ⟨red k⟩, ?_, ?_⟩
    · intro ha hb hy hw
      have f := vanish ha hb hy hw
      exact ⟨f, homZero f, f 1 (by decide), mixed ha hb hy hw⟩
    · intro ha hb dy dw H E M eh ee f hn
      rcases dy with hy | hy
      · exact Or.inl hy
      rcases dw with hw | hw
      · exact Or.inr hw
      exact False.elim (hn (mixed ha hb hy hw H E M eh ee f))
  · let I := identFrob intGroup
    let T := identFrob trivialGroup
    refine ⟨I, T, FrobCoinvariants I, ⟨seqCoinv I T trivialZero⟩, trivialZero, integerNonzero, ?_⟩
    intro h
    have e : Quotient.mk (FrobCoinvSetoid I) (1 : Int) =
        Quotient.mk (FrobCoinvSetoid I) (0 : Int) := h _
    have hr := Quotient.exact e
    change ∃ w : Int, (1 : Int) + -0 = w + -w at hr
    obtain ⟨w, hw⟩ := hr
    omega
