import Mathlib.Init

/-!
An intrinsic construction for the question on abstract constructible spaces.
The input is a lattice of basic opens. The associated Boolean algebra
consists of finite unions of locally closed pieces. Its elements form a
clopen basis, not necessarily the whole family of opens. The generated
topology below takes arbitrary unions. The idempotence assertion concerns
the Boolean basis. In the rational affine plane the image of (x,y) ↦ (x,xy)
gives a non-locally-closed example. A saturated closed curve distinguishes
the quotient topology from the subspace topology on that image. The
polynomial comparison concerns integral polynomial functions on rational
points only and makes no identification with a quotient sheaf.
-/

namespace OMA.S_mo_18780

abbrev BSet (X : Type) := X → Bool

def bEq {X : Type} (A B : BSet X) : Prop :=
  ∀ x : X, A x = B x

def bEmpty {X : Type} : BSet X := fun _ => false

def bUniv {X : Type} : BSet X := fun _ => true

def bCompl {X : Type} (A : BSet X) : BSet X := fun x => !(A x)

def bUnion {X : Type} (A B : BSet X) : BSet X := fun x => A x || B x

def bInter {X : Type} (A B : BSet X) : BSet X := fun x => A x && B x

def bFinUnion {X : Type} : List (BSet X) → BSet X
  | [] => bEmpty
  | A :: As => bUnion A (bFinUnion As)

def bPreimage {X Y : Type} (f : X → Y) (S : BSet Y) : BSet X := fun x => S (f x)

def PairwiseDisjoint {X : Type} : List (BSet X) → Prop
  | [] => True
  | A :: As => (∀ B ∈ As, ∀ x : X, ¬ (A x = true ∧ B x = true)) ∧ PairwiseDisjoint As

structure DecTopSpace (X : Type) where
  isOpen : BSet X → Prop
  open_ext : ∀ A B : BSet X, bEq A B → isOpen A → isOpen B
  open_empty : isOpen bEmpty
  open_univ : isOpen bUniv
  open_union : ∀ A B : BSet X, isOpen A → isOpen B → isOpen (bUnion A B)
  open_inter : ∀ A B : BSet X, isOpen A → isOpen B → isOpen (bInter A B)

def IsClosed {X : Type} (T : DecTopSpace X) (C : BSet X) : Prop :=
  T.isOpen (bCompl C)

def IsLocallyClosed {X : Type} (T : DecTopSpace X) (L : BSet X) : Prop :=
  ∃ U C : BSet X, T.isOpen U ∧ IsClosed T C ∧ bEq L (bInter U C)

def IsConstructible {X : Type} (T : DecTopSpace X) (S : BSet X) : Prop :=
  ∃ Ls : List (BSet X), (∀ L ∈ Ls, IsLocallyClosed T L) ∧ bEq S (bFinUnion Ls)

def HasDisjointStratification {X : Type} (T : DecTopSpace X) (S : BSet X) : Prop :=
  ∃ Ls : List (BSet X),
    (∀ L ∈ Ls, IsLocallyClosed T L) ∧ PairwiseDisjoint Ls ∧ bEq S (bFinUnion Ls)

structure BoolSubalg (X : Type) where
  mem : BSet X → Prop
  ext : ∀ A B : BSet X, bEq A B → mem A → mem B
  mem_empty : mem bEmpty
  mem_compl : ∀ A : BSet X, mem A → mem (bCompl A)
  mem_union : ∀ A B : BSet X, mem A → mem B → mem (bUnion A B)
  mem_inter : ∀ A B : BSet X, mem A → mem B → mem (bInter A B)

structure ContMap {X Y : Type} (T1 : DecTopSpace X) (T2 : DecTopSpace Y) where
  toFun : X → Y
  continuous : ∀ U : BSet Y, T2.isOpen U → T1.isOpen (bPreimage toFun U)

def IsClopen {X : Type} (T : DecTopSpace X) (S : BSet X) : Prop :=
  T.isOpen S ∧ IsClosed T S

def Pillar1ConstructibleBooleanAlgebra : Prop :=
  ∀ (X : Type) (T : DecTopSpace X),
    (∀ U : BSet X, T.isOpen U → IsConstructible T U) ∧
    (∀ C : BSet X, IsClosed T C → IsConstructible T C) ∧
    (∀ L : BSet X, IsLocallyClosed T L → IsConstructible T L) ∧
    IsConstructible T bEmpty ∧
    (∀ A B : BSet X, IsConstructible T A → IsConstructible T B →
      IsConstructible T (bUnion A B)) ∧
    (∀ A B : BSet X, IsConstructible T A → IsConstructible T B →
      IsConstructible T (bInter A B)) ∧
    (∀ A : BSet X, IsConstructible T A → IsConstructible T (bCompl A)) ∧
    (∀ S : BSet X, IsConstructible T S → HasDisjointStratification T S) ∧
    (∀ (B : BoolSubalg X), (∀ U : BSet X, T.isOpen U → B.mem U) →
      ∀ S : BSet X, IsConstructible T S → B.mem S)

def Pillar2AbstractConstructibleSpaceFunctoriality : Prop :=
  (∀ (X : Type) (T : DecTopSpace X),
    ∃ Tcon : DecTopSpace X,
      (∀ S : BSet X, Tcon.isOpen S ↔ IsConstructible T S) ∧
      (∀ U : BSet X, T.isOpen U → Tcon.isOpen U) ∧
      (∀ S : BSet X, IsConstructible T S → IsClopen Tcon S) ∧
      (∀ S : BSet X, IsConstructible Tcon S ↔ IsConstructible T S)) ∧
  (∀ (X Y : Type) (T1 : DecTopSpace X) (T2 : DecTopSpace Y)
     (f : ContMap T1 T2) (S : BSet Y),
    IsConstructible T2 S → IsConstructible T1 (bPreimage f.toFun S))

def ratDen (d : Nat) : Int := Int.ofNat (d + 1)

abbrev RatRaw := Int × Nat

def ratRel (p q : RatRaw) : Prop :=
  p.1 * ratDen q.2 = q.1 * ratDen p.2

def RatQ : Type := Quot ratRel

def rOfInt (k : Int) : RatQ := Quot.mk ratRel (k, 0)

def rZero : RatQ := rOfInt 0

def ratAddRaw (p q : RatRaw) : RatRaw :=
  (p.1 * ratDen q.2 + q.1 * ratDen p.2, (p.2 + 1) * (q.2 + 1) - 1)

def ratMulRaw (p q : RatRaw) : RatRaw :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

def rAdd (x y : RatQ) : RatQ :=
  have ratDen_mul_sub : ∀ (a b : Nat), 0 < a → 0 < b →
      ratDen (a * b - 1) = Int.ofNat a * Int.ofNat b := fun a b ha hb => by
    unfold ratDen
    have h1 : a * b - 1 + 1 = a * b := Nat.sub_add_cancel (Nat.mul_pos ha hb)
    rw [h1]; rfl
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk ratRel (ratAddRaw p q))
      (fun q₁ q₂ hq => Quot.sound (by
        dsimp only [ratRel, ratAddRaw] at hq ⊢
        rw [ratDen_mul_sub (p.2 + 1) (q₁.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (p.2 + 1) (q₂.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have h1 : (p.1 * ratDen q₁.2 + q₁.1 * ratDen p.2) * (ratDen p.2 * ratDen q₂.2) =
            p.1 * ratDen p.2 * (ratDen q₁.2 * ratDen q₂.2) +
            (q₁.1 * ratDen q₂.2) * (ratDen p.2 * ratDen p.2) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
        have h2 : (p.1 * ratDen q₂.2 + q₂.1 * ratDen p.2) * (ratDen p.2 * ratDen q₁.2) =
            p.1 * ratDen p.2 * (ratDen q₁.2 * ratDen q₂.2) +
            (q₂.1 * ratDen q₁.2) * (ratDen p.2 * ratDen p.2) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
        change (p.1 * ratDen q₁.2 + q₁.1 * ratDen p.2) * (ratDen p.2 * ratDen q₂.2) =
               (p.1 * ratDen q₂.2 + q₂.1 * ratDen p.2) * (ratDen p.2 * ratDen q₁.2)
        rw [h1, h2, hq])) y)
    (fun p₁ p₂ hp => by
      induction y using Quot.ind with
      | _ q =>
        apply Quot.sound
        dsimp only [ratRel, ratAddRaw] at hp ⊢
        rw [ratDen_mul_sub (p₁.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (p₂.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have h1 : (p₁.1 * ratDen q.2 + q.1 * ratDen p₁.2) * (ratDen p₂.2 * ratDen q.2) =
            (p₁.1 * ratDen p₂.2) * (ratDen q.2 * ratDen q.2) +
            q.1 * ratDen q.2 * (ratDen p₁.2 * ratDen p₂.2) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
        have h2 : (p₂.1 * ratDen q.2 + q.1 * ratDen p₂.2) * (ratDen p₁.2 * ratDen q.2) =
            (p₂.1 * ratDen p₁.2) * (ratDen q.2 * ratDen q.2) +
            q.1 * ratDen q.2 * (ratDen p₁.2 * ratDen p₂.2) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
        change (p₁.1 * ratDen q.2 + q.1 * ratDen p₁.2) * (ratDen p₂.2 * ratDen q.2) =
               (p₂.1 * ratDen q.2 + q.1 * ratDen p₂.2) * (ratDen p₁.2 * ratDen q.2)
        rw [h1, h2, hp])
    x

def rMul (x y : RatQ) : RatQ :=
  have ratDen_mul_sub : ∀ (a b : Nat), 0 < a → 0 < b →
      ratDen (a * b - 1) = Int.ofNat a * Int.ofNat b := fun a b ha hb => by
    unfold ratDen
    have h1 : a * b - 1 + 1 = a * b := Nat.sub_add_cancel (Nat.mul_pos ha hb)
    rw [h1]; rfl
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk ratRel (ratMulRaw p q))
      (fun q₁ q₂ hq => Quot.sound (by
        dsimp only [ratRel, ratMulRaw] at hq ⊢
        rw [ratDen_mul_sub (p.2 + 1) (q₁.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (p.2 + 1) (q₂.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have h1 : p.1 * q₁.1 * (ratDen p.2 * ratDen q₂.2) =
            (p.1 * ratDen p.2) * (q₁.1 * ratDen q₂.2) := by ac_rfl
        have h2 : p.1 * q₂.1 * (ratDen p.2 * ratDen q₁.2) =
            (p.1 * ratDen p.2) * (q₂.1 * ratDen q₁.2) := by ac_rfl
        change p.1 * q₁.1 * (ratDen p.2 * ratDen q₂.2) = p.1 * q₂.1 * (ratDen p.2 * ratDen q₁.2)
        rw [h1, h2, hq])) y)
    (fun p₁ p₂ hp => by
      induction y using Quot.ind with
      | _ q =>
        apply Quot.sound
        dsimp only [ratRel, ratMulRaw] at hp ⊢
        rw [ratDen_mul_sub (p₁.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _),
            ratDen_mul_sub (p₂.2 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        have h1 : p₁.1 * q.1 * (ratDen p₂.2 * ratDen q.2) =
            (p₁.1 * ratDen p₂.2) * (q.1 * ratDen q.2) := by ac_rfl
        have h2 : p₂.1 * q.1 * (ratDen p₁.2 * ratDen q.2) =
            (p₂.1 * ratDen p₁.2) * (q.1 * ratDen q.2) := by ac_rfl
        change p₁.1 * q.1 * (ratDen p₂.2 * ratDen q.2) = p₂.1 * q.1 * (ratDen p₁.2 * ratDen q.2)
        rw [h1, h2, hp])
    x

def rEqBool (x y : RatQ) : Bool :=
  have ratDen_pos : ∀ d : Nat, (0 : Int) < ratDen d := fun d => by
    unfold ratDen; exact Int.ofNat_lt.mpr (Nat.succ_pos d)
  Quot.lift
    (fun p => Quot.lift (fun q => decide (p.1 * ratDen q.2 = q.1 * ratDen p.2))
      (fun q₁ q₂ h => by
        dsimp only [ratRel] at h
        have hiff : p.1 * ratDen q₁.2 = q₁.1 * ratDen p.2 ↔
                    p.1 * ratDen q₂.2 = q₂.1 * ratDen p.2 := by
          constructor <;> intro heq
          · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (ratDen_pos q₁.2))
            calc p.1 * ratDen q₂.2 * ratDen q₁.2
                = (p.1 * ratDen q₁.2) * ratDen q₂.2 := by ac_rfl
              _ = (q₁.1 * ratDen p.2) * ratDen q₂.2 := by rw [heq]
              _ = (q₁.1 * ratDen q₂.2) * ratDen p.2 := by ac_rfl
              _ = (q₂.1 * ratDen q₁.2) * ratDen p.2 := by rw [h]
              _ = q₂.1 * ratDen p.2 * ratDen q₁.2 := by ac_rfl
          · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (ratDen_pos q₂.2))
            calc p.1 * ratDen q₁.2 * ratDen q₂.2
                = (p.1 * ratDen q₂.2) * ratDen q₁.2 := by ac_rfl
              _ = (q₂.1 * ratDen p.2) * ratDen q₁.2 := by rw [heq]
              _ = (q₂.1 * ratDen q₁.2) * ratDen p.2 := by ac_rfl
              _ = (q₁.1 * ratDen q₂.2) * ratDen p.2 := by rw [h]
              _ = q₁.1 * ratDen p.2 * ratDen q₂.2 := by ac_rfl
        cases h1 : decide (p.1 * ratDen q₁.2 = q₁.1 * ratDen p.2) <;>
        cases h2 : decide (p.1 * ratDen q₂.2 = q₂.1 * ratDen p.2)
        · rfl
        · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
        · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
        · rfl) y)
    (fun p₁ p₂ h => by
      induction y using Quot.ind with
      | _ q =>
        dsimp only [ratRel] at h ⊢
        have hiff : p₁.1 * ratDen q.2 = q.1 * ratDen p₁.2 ↔
                    p₂.1 * ratDen q.2 = q.1 * ratDen p₂.2 := by
          constructor <;> intro heq
          · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (ratDen_pos p₁.2))
            calc p₂.1 * ratDen q.2 * ratDen p₁.2
                = (p₂.1 * ratDen p₁.2) * ratDen q.2 := by ac_rfl
              _ = (p₁.1 * ratDen p₂.2) * ratDen q.2 := by rw [h]
              _ = (p₁.1 * ratDen q.2) * ratDen p₂.2 := by ac_rfl
              _ = (q.1 * ratDen p₁.2) * ratDen p₂.2 := by rw [heq]
              _ = q.1 * ratDen p₂.2 * ratDen p₁.2 := by ac_rfl
          · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (ratDen_pos p₂.2))
            calc p₁.1 * ratDen q.2 * ratDen p₂.2
                = (p₁.1 * ratDen p₂.2) * ratDen q.2 := by ac_rfl
              _ = (p₂.1 * ratDen p₁.2) * ratDen q.2 := by rw [h]
              _ = (p₂.1 * ratDen q.2) * ratDen p₁.2 := by ac_rfl
              _ = (q.1 * ratDen p₂.2) * ratDen p₁.2 := by rw [heq]
              _ = q.1 * ratDen p₁.2 * ratDen p₂.2 := by ac_rfl
        cases h1 : decide (p₁.1 * ratDen q.2 = q.1 * ratDen p₁.2) <;>
        cases h2 : decide (p₂.1 * ratDen q.2 = q.1 * ratDen p₂.2)
        · rfl
        · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
        · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
        · rfl)
    x

abbrev Poly1 := List Int

def evalPoly1 : Poly1 → RatQ → RatQ
  | [], _ => rZero
  | c :: cs, z => rAdd (rOfInt c) (rMul z (evalPoly1 cs z))

abbrev Poly2 := List Poly1

def evalPoly2 : Poly2 → RatQ × RatQ → RatQ
  | [], _ => rZero
  | p :: ps, (x, z) => rAdd (evalPoly1 p z) (rMul x (evalPoly2 ps (x, z)))

abbrev Aff2 := RatQ × RatQ

def zarZeroSet (ps : List Poly2) : BSet Aff2 :=
  fun pt => ps.all (fun P => rEqBool (evalPoly2 P pt) rZero)

def IsZarClosed (Z : BSet Aff2) : Prop :=
  ∃ ps : List Poly2, bEq Z (zarZeroSet ps)

def IsZarOpen (U : BSet Aff2) : Prop :=
  IsZarClosed (bCompl U)

def blowupMap (pt : Aff2) : Aff2 :=
  (pt.1, rMul pt.1 pt.2)

def blowupImage : BSet Aff2 :=
  fun pt => !(rEqBool pt.1 rZero) || rEqBool pt.2 rZero

def testCurvePoly : Poly2 :=
  [[1], [0, 0, 1]]

def testCurve : BSet Aff2 :=
  zarZeroSet [testCurvePoly]

def testCurveImage : BSet Aff2 :=
  fun pt => !(rEqBool pt.1 rZero) && rEqBool (rAdd pt.1 (rMul pt.2 pt.2)) rZero

def Pillar3ChevalleyNonLocallyClosedImage : Prop :=
  ∃ Tzar : DecTopSpace Aff2,
    (∀ U : BSet Aff2, Tzar.isOpen U ↔ IsZarOpen U) ∧
    (∀ pt : Aff2, blowupImage pt = true ↔ ∃ q : Aff2, blowupMap q = pt) ∧
    IsConstructible Tzar blowupImage ∧
    HasDisjointStratification Tzar blowupImage ∧
    (∀ P : Poly2, (∀ pt : Aff2, blowupImage pt = true → evalPoly2 P pt = rZero) →
      ∀ pt : Aff2, evalPoly2 P pt = rZero) ∧
    ¬ IsLocallyClosed Tzar blowupImage

def Pillar4ZariskiClosureVsRingedQuotient : Prop :=
  (∀ P Q : Poly2,
    (∀ pt : Aff2, evalPoly2 P (blowupMap pt) = evalPoly2 Q (blowupMap pt)) →
    ∀ pt : Aff2, evalPoly2 P pt = evalPoly2 Q pt) ∧
  (¬ ∃ P : Poly2, ∀ pt : Aff2, evalPoly2 P (blowupMap pt) = pt.2) ∧
  IsZarClosed testCurve ∧
  (∀ p q : Aff2, blowupMap p = blowupMap q → testCurve p = testCurve q) ∧
  (∀ pt : Aff2, testCurveImage pt = true ↔ ∃ q : Aff2, testCurve q = true ∧ blowupMap q = pt) ∧
  (∀ pt : Aff2, testCurveImage pt = true → blowupImage pt = true) ∧
  (∀ C : BSet Aff2, IsZarClosed C →
    (∀ pt : Aff2, testCurveImage pt = true → C pt = true) →
    C (rZero, rZero) = true ∧ blowupImage (rZero, rZero) = true ∧
    testCurveImage (rZero, rZero) = false)

/-- An open is a union of constructible neighbourhoods. -/
def PatchOpen {X : Type} (T : DecTopSpace X) (U : X → Prop) : Prop :=
  ∀ x, U x → ∃ B : BSet X, IsConstructible T B ∧ B x = true ∧ ∀ y, B y = true → U y

def PatchLaws : Prop :=
  (∀ (X : Type) (T : DecTopSpace X),
    PatchOpen T (fun _ => True) ∧
    PatchOpen T (fun _ => False) ∧
    (∀ U V, PatchOpen T U → PatchOpen T V → PatchOpen T (fun x => U x ∧ V x)) ∧
    (∀ A : (X → Prop) → Prop, (∀ U, A U → PatchOpen T U) →
      PatchOpen T (fun x => ∃ U, A U ∧ U x)) ∧
    (∀ B, IsConstructible T B →
      PatchOpen T (fun x => B x = true) ∧ PatchOpen T (fun x => B x ≠ true))) ∧
  (∀ (X Y : Type) (T : DecTopSpace X) (S : DecTopSpace Y)
    (f : ContMap T S) (V : Y → Prop), PatchOpen S V → PatchOpen T (fun x => V (f.toFun x)))

theorem main :
    PatchLaws ∧ Pillar1ConstructibleBooleanAlgebra ∧
    Pillar2AbstractConstructibleSpaceFunctoriality ∧
    Pillar3ChevalleyNonLocallyClosedImage ∧
    Pillar4ZariskiClosureVsRingedQuotient := by
  sorry

end OMA.S_mo_18780
