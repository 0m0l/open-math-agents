import Mathlib.Logic.Basic

namespace OMA.S_mo_370699

/-!
# Classifying Spaces of Amalgamated Monoids (MO 370699)

Let `A ↪ X` be a pointed cofibration (pointed injection with decidable image), `M` a monoid,
and `f : A → M` a based map. Let `J : PtSet → MonData` be the James construction (left adjoint
to the forgetful functor `MonData → PtSet`), and let `M' = J(X) ⨿_{J(A)} M` be the pushout
in monoids attaching `J(X)` to `M` along `J(A)`.

We formalize from first principles (with zero `Classical.choice`):
1. **James Construction & Adjunction**: `james X` is left adjoint to `MonData → PtSet`.
2. **Amalgamated Monoid Normal Form & Pushout**: For any cofibration `c : PtCofib A X` and
   based map `f : A → M`, the alternating-word monoid `amalgMon M (cofibCompl c)` is the exact
   pushout `J(X) ⨿_{J(A)} M` in `MonData`.
3. **Group Completion & Seifert-van Kampen**: Every monoid admits a universal group completion,
   and `π₁(BM') ≅ GrpComp(M')` is the exact pushout `GrpComp(J(X)) ⨿_{GrpComp(J(A))} GrpComp(M)`
   in groups.
4. **James Suspension Equivalence**: For every pointed set `X`, the normalized bar complex
   `B_*(J(X))` is chain homotopy equivalent to the suspension complex `C_*(Σ X)`.
5. **Classifying Space Homotopy Pushout Equivalence**:
   For every cofibration `c : PtCofib A X`, monoid `M`, and based map `f : A → M`, letting
   `M' = amalgMon M (cofibCompl c)`:
   - The normalized bar complex `B_*(M')` is chain homotopy equivalent to the split complex
     `B_*(M) ⊕ C̃_*(Σ(X/A))`;
   - The homotopy pushout (mapping cone) complex `HoPushout(B_*(J(X)) ← B_*(J(A)) → B_*(M))`
     formed along the exact induced bar-complex maps `B_*(J(i))` and `B_*(f̃)` is chain homotopy
     equivalent to `B_*(M')`.
-/

/-! ## Section 1: Pointed Sets, Monoids, Groups, and Cofibrations -/

structure PtSet where
  carrier : Type
  pt : carrier
  decEq : DecidableEq carrier

structure PtMap (X Y : PtSet) where
  toFun : X.carrier → Y.carrier
  map_pt : toFun X.pt = Y.pt

structure MonData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  decEq : DecidableEq carrier

def monToPt (M : MonData) : PtSet where
  carrier := M.carrier
  pt := M.one
  decEq := M.decEq

structure MonHom (M N : MonData) where
  toFun : M.carrier → N.carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

def monHomComp {M N P : MonData} (g : MonHom N P) (f : MonHom M N) : MonHom M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

/-- A pointed cofibration `i : A ↪ X` with decidable image complement. -/
structure PtCofib (A X : PtSet) where
  map : PtMap A X
  inj : Function.Injective map.toFun
  matchA : X.carrier → Option A.carrier
  matchA_some : ∀ x a, matchA x = some a ↔ map.toFun a = x

/-- The complement `X \ i(A)` of a pointed cofibration. -/
def cofibCompl {A X : PtSet} (c : PtCofib A X) : Type :=
  { x : X.carrier // c.matchA x = none }

def cofibComplDecEq {A X : PtSet} (c : PtCofib A X) : DecidableEq (cofibCompl c) :=
  fun u v =>
    match X.decEq u.1 v.1 with
    | isTrue h => isTrue (Subtype.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))

structure GrpData where
  toMon : MonData
  inv : toMon.carrier → toMon.carrier
  inv_mul : ∀ a, toMon.mul (inv a) a = toMon.one
  mul_inv : ∀ a, toMon.mul a (inv a) = toMon.one

structure GrpHom (G H : GrpData) where
  toMonHom : MonHom G.toMon H.toMon

def grpHomComp {G H K : GrpData} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K :=
  ⟨monHomComp g.toMonHom f.toMonHom⟩

/-! ## Section 2: James Construction and Amalgamated Monoid -/

/-- Non-basepoint elements of a pointed set. -/
def NonPt (X : PtSet) : Type :=
  { x : X.carrier // x ≠ X.pt }

def nonPtDecEq (X : PtSet) : DecidableEq (NonPt X) :=
  fun u v =>
    match X.decEq u.1 v.1 with
    | isTrue h => isTrue (Subtype.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))

/-- The James construction `J(X)`: reduced free monoid on a pointed set `X`. -/
def james (X : PtSet) : MonData where
  carrier := List (NonPt X)
  one := []
  mul := List.append
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc
  decEq := @instDecidableEqList (NonPt X) (nonPtDecEq X)

/-- Unit of the James adjunction `η_X : X → J(X)`. -/
def jamesEta (X : PtSet) : PtMap X (monToPt (james X)) where
  toFun := fun x =>
    match X.decEq x X.pt with
    | isTrue _ => []
    | isFalse h => [⟨x, h⟩]
  map_pt := by
    split
    · rfl
    · rename_i h _; exact absurd rfl h

/-- Adjoint lift `PtMap X M → MonHom (J X) M`. -/
def jamesLiftList {X : PtSet} {M : MonData} (f : PtMap X (monToPt M)) :
    List (NonPt X) → M.carrier
  | [] => M.one
  | x :: xs => M.mul (f.toFun x.1) (jamesLiftList f xs)

def jamesLift {X : PtSet} {M : MonData} (f : PtMap X (monToPt M)) : MonHom (james X) M where
  toFun := jamesLiftList f
  map_one := rfl
  map_mul := fun (a b : List (NonPt X)) => by
    induction a with
    | nil => exact (M.one_mul _).symm
    | cons x xs ih =>
        change jamesLiftList f (xs ++ b) = M.mul (jamesLiftList f xs) (jamesLiftList f b) at ih
        show M.mul (f.toFun x.1) (jamesLiftList f (xs ++ b)) =
          M.mul (M.mul (f.toFun x.1) (jamesLiftList f xs)) (jamesLiftList f b)
        rw [ih]; exact (M.mul_assoc _ _ _).symm

/-- Functorial action `J(g) : J(A) → J(X)` for a pointed map `g : A → X`. -/
def jamesMap {A X : PtSet} (g : PtMap A X) : MonHom (james A) (james X) :=
  jamesLift {
    toFun := fun a => (jamesEta X).toFun (g.toFun a)
    map_pt := by rw [g.map_pt]; exact (jamesEta X).map_pt
  }

/-- Alternating-word carrier `M × List (Y × M)` for the amalgamated monoid `M * J(Y)`. -/
def appendLast {M : MonData} {Y : Type} : List (Y × M.carrier) → M.carrier → List (Y × M.carrier)
  | [], _ => []
  | [(y, m)], n => [(y, M.mul m n)]
  | p :: q :: rest, n => p :: appendLast (q :: rest) n

def amalgMul {M : MonData} {Y : Type} :
    (M.carrier × List (Y × M.carrier)) → (M.carrier × List (Y × M.carrier)) →
    (M.carrier × List (Y × M.carrier))
  | (m₀, []), (n₀, ts) => (M.mul m₀ n₀, ts)
  | (m₀, p :: ps), (n₀, ts) => (m₀, appendLast (p :: ps) n₀ ++ ts)

def amalgMon (M : MonData) (Y : Type) (decY : DecidableEq Y) : MonData where
  carrier := M.carrier × List (Y × M.carrier)
  one := (M.one, [])
  mul := amalgMul (M := M)
  one_mul := fun ⟨_, _⟩ => by simp [amalgMul, M.one_mul]
  mul_one := fun ⟨_, l⟩ => by
    have hOne : ∀ (l : List (Y × M.carrier)), appendLast (M := M) l M.one = l := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
          cases ps with
          | nil => rcases p with ⟨y, m⟩; simp [appendLast, M.mul_one]
          | cons q qs => simp only [appendLast]; rw [ih]
    cases l with
    | nil => simp [amalgMul, M.mul_one]
    | cons _ _ => simp [amalgMul, hOne]
  mul_assoc := fun ⟨_, al⟩ ⟨b₀, bl⟩ ⟨c₀, _⟩ => by
    have hAssoc : ∀ (l : List (Y × M.carrier)),
        appendLast (M := M) (appendLast (M := M) l b₀) c₀ =
        appendLast (M := M) l (M.mul b₀ c₀) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
          cases ps with
          | nil => rcases p with ⟨y, m⟩; simp [appendLast, M.mul_assoc]
          | cons q qs =>
              simp only [appendLast]
              cases hne : appendLast (M := M) (q :: qs) b₀ with
              | nil => cases qs <;> simp [appendLast] at hne
              | cons _ _ => simp only [appendLast, ← hne]; rw [ih]
    have hApp : ∀ (l₁ l₂ : List (Y × M.carrier)), l₂ ≠ [] →
        appendLast (M := M) (l₁ ++ l₂) c₀ = l₁ ++ appendLast (M := M) l₂ c₀ := by
      intro l₁ l₂ hne
      induction l₁ with
      | nil => rfl
      | cons p ps ih =>
          cases ps with
          | nil => cases l₂ with | nil => exact absurd rfl hne | cons _ _ => rfl
          | cons r rs =>
              show p :: appendLast (M := M) ((r :: rs) ++ l₂) c₀ =
                p :: ((r :: rs) ++ appendLast (M := M) l₂ c₀)
              rw [ih]
    cases al with
    | nil =>
        cases bl with
        | nil => simp [amalgMul, M.mul_assoc]
        | cons _ _ => simp [amalgMul]
    | cons p ps =>
        cases bl with
        | nil =>
            simp only [amalgMul, List.append_nil]
            cases hne : appendLast (M := M) (p :: ps) b₀ with
            | nil => cases ps <;> simp [appendLast] at hne
            | cons _ _ =>
                simp only [← hne, hAssoc]
        | cons q qs =>
            simp only [amalgMul]
            have hne : q :: qs ≠ [] := List.cons_ne_nil _ _
            cases h1 : appendLast (M := M) (p :: ps) b₀ with
            | nil => cases ps <;> simp [appendLast] at h1
            | cons r rs =>
                have h2 : (r :: rs) ++ (q :: qs) = r :: (rs ++ (q :: qs)) := rfl
                rw [h2]
                dsimp only
                rw [← h2, hApp (r :: rs) (q :: qs) hne, List.append_assoc]
  decEq :=
    letI : DecidableEq M.carrier := M.decEq
    letI : DecidableEq Y := decY
    inferInstance

/-- Canonical monoid inclusion `M ↪ M * J(Y)`. -/
def amalgInM (M : MonData) (Y : Type) (decY : DecidableEq Y) : MonHom M (amalgMon M Y decY) where
  toFun := fun m => (m, [])
  map_one := rfl
  map_mul := fun _ _ => rfl

/-- Canonical monoid map `J(X) → M * J(X \ i(A))` extending `f : A → M`. -/
def amalgInX {A X : PtSet} (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M)) :
    MonHom (james X) (amalgMon M (cofibCompl c) (cofibComplDecEq c)) :=
  jamesLift {
    toFun := fun x =>
      match h : c.matchA x with
      | some a => (f.toFun a, [])
      | none => (M.one, [(⟨x, h⟩, M.one)])
    map_pt := by
      have hpt : c.matchA X.pt = some A.pt := (c.matchA_some X.pt A.pt).mpr c.map.map_pt
      have hf : f.toFun A.pt = M.one := f.map_pt
      split
      · rename_i a ha
        rw [hpt] at ha
        cases ha
        exact congrArg (fun m => (m, ([] : List (cofibCompl c × M.carrier)))) hf
      · rename_i hnone
        rw [hpt] at hnone
        cases hnone
  }

/-! ## Section 3: Universal Properties of Pushouts and Group Completion -/

/-- Pushout universal property in `MonData`. -/
def IsMonPushout {M₀ M₁ M₂ P : MonData}
    (i₁ : MonHom M₀ M₁) (i₂ : MonHom M₀ M₂)
    (j₁ : MonHom M₁ P) (j₂ : MonHom M₂ P) : Prop :=
  monHomComp j₁ i₁ = monHomComp j₂ i₂ ∧
  ∀ (N : MonData) (f₁ : MonHom M₁ N) (f₂ : MonHom M₂ N),
    monHomComp f₁ i₁ = monHomComp f₂ i₂ →
    ∃ (Φ : MonHom P N),
      (monHomComp Φ j₁ = f₁ ∧ monHomComp Φ j₂ = f₂) ∧
      ∀ (Ψ : MonHom P N), monHomComp Ψ j₁ = f₁ ∧ monHomComp Ψ j₂ = f₂ → Ψ = Φ

/-- Universal property of a group completion `M → G`. -/
def IsGrpCompletion (M : MonData) (G : GrpData) (η : MonHom M G.toMon) : Prop :=
  ∀ (H : GrpData) (φ : MonHom M H.toMon),
    ∃ (ψ : GrpHom G H),
      monHomComp ψ.toMonHom η = φ ∧
      ∀ (ψ' : GrpHom G H), monHomComp ψ'.toMonHom η = φ → ψ' = ψ

/-- Pushout universal property in `GrpData`. -/
def IsGrpPushout {G₀ G₁ G₂ P : GrpData}
    (i₁ : GrpHom G₀ G₁) (i₂ : GrpHom G₀ G₂)
    (j₁ : GrpHom G₁ P) (j₂ : GrpHom G₂ P) : Prop :=
  grpHomComp j₁ i₁ = grpHomComp j₂ i₂ ∧
  ∀ (H : GrpData) (f₁ : GrpHom G₁ H) (f₂ : GrpHom G₂ H),
    grpHomComp f₁ i₁ = grpHomComp f₂ i₂ →
    ∃ (Φ : GrpHom P H),
      (grpHomComp Φ j₁ = f₁ ∧ grpHomComp Φ j₂ = f₂) ∧
      ∀ (Ψ : GrpHom P H), grpHomComp Ψ j₁ = f₁ ∧ grpHomComp Ψ j₂ = f₂ → Ψ = Φ

/-! ## Section 4: Constructive Free Abelian Groups and Chain Complexes -/

/-- Coefficient of `a` in a formal `ℤ`-linear combination list. -/
def listCoeff {α : Type} (dec : DecidableEq α) : List (Int × α) → α → Int
  | [], _ => 0
  | (c, x) :: xs, a => (match dec x a with | isTrue _ => c | isFalse _ => 0) + listCoeff dec xs a

/-- Free abelian group `ℤ[α]` as formal `ℤ`-linear combinations modulo coefficient equality. -/
def FreeAb (α : Type) (dec : DecidableEq α) : Type :=
  Quot (fun l₁ l₂ : List (Int × α) => ∀ a : α, listCoeff dec l₁ a = listCoeff dec l₂ a)

def freeAbZero {α : Type} {dec : DecidableEq α} : FreeAb α dec :=
  Quot.mk _ []

def freeAbOf {α : Type} {dec : DecidableEq α} (a : α) : FreeAb α dec :=
  Quot.mk _ [(1, a)]

def freeAbCoeff {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) (a : α) : Int :=
  Quot.lift (fun l => listCoeff dec l a) (fun _ _ h => h a) u

def freeAbAdd {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) : FreeAb α dec :=
  have hApp : ∀ (l₁ l₂ : List (Int × α)) (a : α),
      listCoeff dec (l₁ ++ l₂) a = listCoeff dec l₁ a + listCoeff dec l₂ a := by
    intro l₁ l₂ a
    induction l₁ with
    | nil => simp [listCoeff]
    | cons p ps ih =>
        rcases p with ⟨c, x⟩
        simp only [List.cons_append, listCoeff, ih, Int.add_assoc]
  Quot.lift
    (fun l₁ =>
      Quot.lift (fun l₂ => Quot.mk _ (l₁ ++ l₂))
        (fun _ _ h => Quot.sound (fun a => by rw [hApp, hApp, h a])) v)
    (fun _ _ h => by
      induction v using Quot.ind with
      | _ l₂ => exact Quot.sound (fun a => by rw [hApp, hApp, h a]))
    u

def freeAbSmul {α : Type} {dec : DecidableEq α} (k : Int) (u : FreeAb α dec) : FreeAb α dec :=
  have hSmul : ∀ (l : List (Int × α)) (a : α),
      listCoeff dec (l.map (fun p => (k * p.1, p.2))) a = k * listCoeff dec l a := by
    intro l a
    induction l with
    | nil => simp [listCoeff]
    | cons p ps ih =>
        rcases p with ⟨c, x⟩
        simp only [List.map_cons, listCoeff, ih, Int.mul_add]
        cases dec x a <;> simp
  Quot.lift (fun l => Quot.mk _ (l.map (fun p => (k * p.1, p.2))))
    (fun _ _ h => Quot.sound (fun a => by rw [hSmul, hSmul, h a])) u

def freeAbNeg {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) : FreeAb α dec :=
  freeAbSmul (-1) u

def freeAbSub {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) : FreeAb α dec :=
  freeAbAdd u (freeAbNeg v)

/-- Chain complex of free abelian groups (non-negatively graded). -/
structure FreeChainCx where
  basis : Nat → Type
  decBasis : ∀ n, DecidableEq (basis n)
  d : ∀ n, FreeAb (basis (n + 1)) (decBasis (n + 1)) → FreeAb (basis n) (decBasis n)
  d_add : ∀ n u v, d n (freeAbAdd u v) = freeAbAdd (d n u) (d n v)
  d_smul : ∀ n k u, d n (freeAbSmul k u) = freeAbSmul k (d n u)
  d_sq : ∀ n u, d n (d (n + 1) u) = freeAbZero

/-- Chain map between free chain complexes. -/
structure ChainMap (C D : FreeChainCx) where
  f : ∀ n, FreeAb (C.basis n) (C.decBasis n) → FreeAb (D.basis n) (D.decBasis n)
  f_add : ∀ n u v, f n (freeAbAdd u v) = freeAbAdd (f n u) (f n v)
  f_smul : ∀ n k u, f n (freeAbSmul k u) = freeAbSmul k (f n u)
  comm : ∀ n u, D.d n (f (n + 1) u) = f n (C.d n u)

/-- Chain homotopy `d h + h d = F - G`. -/
structure ChainHomotopy {C D : FreeChainCx} (F G : ChainMap C D) where
  h : ∀ n, FreeAb (C.basis n) (C.decBasis n) → FreeAb (D.basis (n + 1)) (D.decBasis (n + 1))
  h_add : ∀ n u v, h n (freeAbAdd u v) = freeAbAdd (h n u) (h n v)
  h_smul : ∀ n k u, h n (freeAbSmul k u) = freeAbSmul k (h n u)
  hom_zero : ∀ u, D.d 0 (h 0 u) = freeAbSub (F.f 0 u) (G.f 0 u)
  hom_succ : ∀ n u,
    freeAbAdd (D.d (n + 1) (h (n + 1) u)) (h n (C.d n u)) =
    freeAbSub (F.f (n + 1) u) (G.f (n + 1) u)

def chainMapId (C : FreeChainCx) : ChainMap C C where
  f := fun _ u => u
  f_add := fun _ _ _ => rfl
  f_smul := fun _ _ _ => rfl
  comm := fun _ _ => rfl

def chainMapComp {C D E : FreeChainCx} (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f := fun n u => g.f n (f.f n u)
  f_add := fun n u v => by rw [f.f_add, g.f_add]
  f_smul := fun n k u => by rw [f.f_smul, g.f_smul]
  comm := fun n u => by rw [g.comm, f.comm]

/-- Chain homotopy equivalence between two free chain complexes. -/
def ChainHomotopyEquiv (C D : FreeChainCx) : Prop :=
  ∃ (F : ChainMap C D) (G : ChainMap D C),
    Nonempty (ChainHomotopy (chainMapComp G F) (chainMapId C)) ∧
    Nonempty (ChainHomotopy (chainMapComp F G) (chainMapId D))

/-! ## Section 5: Normalized Bar Complex, Suspension Complex, Split Complex, and Homotopy Pushout -/

/-- Non-degenerate `n`-tuples of elements of `M \ {1}` (basis of the normalized bar complex). -/
def BarTuple (M : MonData) (n : Nat) : Type :=
  Fin n → { m : M.carrier // m ≠ M.one }

def barTupleDecEq (M : MonData) (n : Nat) : DecidableEq (BarTuple M n) :=
  fun s t =>
    letI : DecidableEq { m : M.carrier // m ≠ M.one } := fun u v =>
      match M.decEq u.1 v.1 with
      | isTrue h => isTrue (Subtype.ext h)
      | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))
    let rec go : ∀ k : Nat, k ≤ n → Decidable (∀ i : Fin n, i.val < k → s i = t i)
      | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
      | k + 1, hk =>
          match go k (Nat.le_of_succ_le hk) with
          | isFalse hne => isFalse (fun hall => hne (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
          | isTrue hprev =>
              match inferInstanceAs (Decidable (s ⟨k, hk⟩ = t ⟨k, hk⟩)) with
              | isTrue heq =>
                  isTrue (fun i hi =>
                    if hlt : i.val < k then hprev i hlt
                    else by
                      have hi' : i.val = k :=
                        Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt)
                      have hk' : i = ⟨k, hk⟩ := Fin.ext hi'
                      subst hk'; exact heq)
              | isFalse hne => isFalse (fun hall => hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))
    match go n (Nat.le_refl n) with
    | isTrue hall => isTrue (funext (fun i => hall i i.isLt))
    | isFalse hne => isFalse (fun heq => hne (fun i _ => congrFun heq i))

/-- Face maps on `BarTuple M (n + 1)`. -/
def barFaceDrop0 {M : MonData} {n : Nat} (t : BarTuple M (n + 1)) : BarTuple M n :=
  fun i => t i.succ

def barFaceDropLast {M : MonData} {n : Nat} (t : BarTuple M (n + 1)) : BarTuple M n :=
  fun i => t i.castSucc

def barFaceMul {M : MonData} {n : Nat} (i : Fin n) (t : BarTuple M (n + 1)) :
    Option (BarTuple M n) :=
  let prod := M.mul (t i.castSucc).1 (t i.succ).1
  match M.decEq prod M.one with
  | isTrue _ => none
  | isFalse hne =>
      some (fun j : Fin n =>
        if j.val < i.val then t j.castSucc
        else if j.val = i.val then ⟨prod, hne⟩
        else t j.succ)

/-- Functorial action of a monoid homomorphism `φ : M → N` on a normalized bar tuple. -/
def barMapTuple {M N : MonData} (φ : MonHom M N) {n : Nat} (t : BarTuple M n) :
    Option (BarTuple N n) :=
  let rec check : ∀ k : Nat, k ≤ n → Decidable (∀ i : Fin n, i.val < k → φ.toFun (t i).1 ≠ N.one)
    | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
    | k + 1, hk =>
        match check k (Nat.le_of_succ_le hk) with
        | isFalse hno => isFalse (fun hall => hno (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
        | isTrue hprev =>
            match N.decEq (φ.toFun (t ⟨k, hk⟩).1) N.one with
            | isTrue heq => isFalse (fun hall => hall ⟨k, hk⟩ (Nat.lt_succ_self k) heq)
            | isFalse hne =>
                isTrue (fun i hi =>
                  if hlt : i.val < k then hprev i hlt
                  else by
                    have hi' : i.val = k :=
                      Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt)
                    have hk' : i = ⟨k, hk⟩ := Fin.ext hi'
                    subst hk'; exact hne)
  match check n (Nat.le_refl n) with
  | isFalse _ => none
  | isTrue hall => some (fun i => ⟨φ.toFun (t i).1, hall i i.isLt⟩)

/-- Sign `(-1)^k : Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Sum over `i : Fin n` in `FreeAb`. -/
def sumFinFreeAb {α : Type} {dec : DecidableEq α} :
    ∀ (n : Nat), (Fin n → FreeAb α dec) → FreeAb α dec
  | 0, _ => freeAbZero
  | n + 1, f => freeAbAdd (sumFinFreeAb n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Bar differential on a single normalized basis tuple `t ∈ BarTuple M (n + 1)`. -/
def barDiffBasis (M : MonData) (n : Nat) (t : BarTuple M (n + 1)) :
    FreeAb (BarTuple M n) (barTupleDecEq M n) :=
  let d0 := freeAbOf (dec := barTupleDecEq M n) (barFaceDrop0 t)
  let dmid := sumFinFreeAb n (fun i : Fin n =>
    match barFaceMul i t with
    | none => freeAbZero
    | some t' => freeAbSmul (altSign (i.val + 1)) (freeAbOf (dec := barTupleDecEq M n) t'))
  let dlast := freeAbSmul (altSign (n + 1)) (freeAbOf (dec := barTupleDecEq M n) (barFaceDropLast t))
  freeAbAdd (freeAbAdd d0 dmid) dlast

/-- Basis of the suspension complex `C_*(Σ X)` (degree 0: `Unit`, degree 1: `NonPt X`, degree ≥ 2: `Empty`). -/
def SuspBasis (X : PtSet) : Nat → Type
  | 0 => Unit
  | 1 => NonPt X
  | _ + 2 => Empty

def suspBasisDecEq (X : PtSet) : ∀ n, DecidableEq (SuspBasis X n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | 1 => nonPtDecEq X
  | _ + 2 => inferInstanceAs (DecidableEq Empty)

/-- The suspension chain complex `C_*(Σ X)` (all differentials zero). -/
def suspCx (X : PtSet) : FreeChainCx where
  basis := SuspBasis X
  decBasis := suspBasisDecEq X
  d := fun _ _ => freeAbZero
  d_add := fun _ _ _ => Quot.sound (fun _ => by simp [listCoeff])
  d_smul := fun _ _ _ => Quot.sound (fun _ => by simp [listCoeff])
  d_sq := fun _ _ => rfl

/-- Basis of `B_*(M) ⊕ C̃_*(Σ(Y_+))`: degree 0 is `BarTuple M 0`, degree 1 is `BarTuple M 1 ⊕ Y`, degree ≥ 2 is `BarTuple M n`. -/
def SplitBasis (M : MonData) (Y : Type) : Nat → Type
  | 0 => BarTuple M 0
  | 1 => Sum (BarTuple M 1) Y
  | n + 2 => BarTuple M (n + 2)

/-- Basis of the homotopy pushout (mapping cone) complex of a span `C ← A → D`. -/
def ConeBasis (A C D : FreeChainCx) : Nat → Type
  | 0 => Sum (C.basis 0) (D.basis 0)
  | n + 1 => Sum (A.basis n) (Sum (C.basis (n + 1)) (D.basis (n + 1)))

/-- Predicate asserting that `C` is the normalized bar complex `B_*(M)` of `M`. -/
def IsBarComplex (M : MonData) (C : FreeChainCx) : Prop :=
  ∃ (hB : ∀ n, C.basis n = BarTuple M n),
    ∀ (n : Nat) (t : BarTuple M (n + 1)),
      freeAbCoeff (C.d n (freeAbOf (dec := C.decBasis (n + 1)) ((hB (n + 1)).symm ▸ t))) =
      fun s => freeAbCoeff (barDiffBasis M n t) (hB n ▸ s)

/-- Predicate asserting that `F : C → D` is the canonical bar-complex map `B_*(φ)` induced by `φ : M → N`. -/
def IsBarMap {M N : MonData} (φ : MonHom M N) (C D : FreeChainCx) (F : ChainMap C D) : Prop :=
  ∃ (hC : ∀ n, C.basis n = BarTuple M n) (hD : ∀ n, D.basis n = BarTuple N n),
    ∀ (n : Nat) (t : BarTuple M n),
      freeAbCoeff (F.f n (freeAbOf (dec := C.decBasis n) ((hC n).symm ▸ t))) =
      fun s => match barMapTuple φ t with
        | none => 0
        | some t' => freeAbCoeff (freeAbOf (dec := barTupleDecEq N n) t') (hD n ▸ s)

/-- Predicate asserting that `C` is the split complex `B_*(M) ⊕ C̃_*(Σ(Y_+))`. -/
def IsSplitComplex (M : MonData) (Y : Type) (C : FreeChainCx) : Prop :=
  ∃ (hB : ∀ n, C.basis n = SplitBasis M Y n),
    (∀ (t : BarTuple M 1),
      freeAbCoeff (C.d 0 (freeAbOf (dec := C.decBasis 1) ((hB 1).symm ▸ Sum.inl t))) =
      fun s => freeAbCoeff (barDiffBasis M 0 t) (cast (hB 0) s)) ∧
    (∀ (y : Y),
      C.d 0 (freeAbOf (dec := C.decBasis 1) ((hB 1).symm ▸ Sum.inr y)) = freeAbZero) ∧
    (∀ (t : BarTuple M 2),
      freeAbCoeff (C.d 1 (freeAbOf (dec := C.decBasis 2) ((hB 2).symm ▸ t))) =
      fun s => match cast (hB 1) s with
        | Sum.inl t' => freeAbCoeff (barDiffBasis M 1 t) t'
        | Sum.inr _ => 0) ∧
    (∀ (n : Nat) (t : BarTuple M (n + 3)),
      freeAbCoeff (C.d (n + 2) (freeAbOf (dec := C.decBasis (n + 3)) ((hB (n + 3)).symm ▸ t))) =
      fun s => freeAbCoeff (barDiffBasis M (n + 2) t) (cast (hB (n + 2)) s))

/-- Predicate asserting that `P` is the homotopy pushout (mapping cone) complex of a span `C ← A → D`. -/
def IsHoPushoutCx {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D)
    (P : FreeChainCx) : Prop :=
  ∃ (hB : ∀ n, P.basis n = ConeBasis A C D n),
    (∀ (a : A.basis 0),
      freeAbCoeff (P.d 0 (freeAbOf (dec := P.decBasis 1) ((hB 1).symm ▸ Sum.inl a))) =
      fun s => match cast (hB 0) s with
        | Sum.inl c => freeAbCoeff (fC.f 0 (freeAbOf (dec := A.decBasis 0) a)) c
        | Sum.inr d => -(freeAbCoeff (fD.f 0 (freeAbOf (dec := A.decBasis 0) a)) d)) ∧
    (∀ (n : Nat) (a : A.basis (n + 1)),
      freeAbCoeff (P.d (n + 1) (freeAbOf (dec := P.decBasis (n + 2)) ((hB (n + 2)).symm ▸ Sum.inl a))) =
      fun s => match cast (hB (n + 1)) s with
        | Sum.inl a' => -(freeAbCoeff (A.d n (freeAbOf (dec := A.decBasis (n + 1)) a)) a')
        | Sum.inr (Sum.inl c) => freeAbCoeff (fC.f (n + 1) (freeAbOf (dec := A.decBasis (n + 1)) a)) c
        | Sum.inr (Sum.inr d) => -(freeAbCoeff (fD.f (n + 1) (freeAbOf (dec := A.decBasis (n + 1)) a)) d)) ∧
    (∀ (c : C.basis 1),
      freeAbCoeff (P.d 0 (freeAbOf (dec := P.decBasis 1) ((hB 1).symm ▸ Sum.inr (Sum.inl c)))) =
      fun s => match cast (hB 0) s with
        | Sum.inl c' => freeAbCoeff (C.d 0 (freeAbOf (dec := C.decBasis 1) c)) c'
        | Sum.inr _ => 0) ∧
    (∀ (d : D.basis 1),
      freeAbCoeff (P.d 0 (freeAbOf (dec := P.decBasis 1) ((hB 1).symm ▸ Sum.inr (Sum.inr d)))) =
      fun s => match cast (hB 0) s with
        | Sum.inl _ => 0
        | Sum.inr d' => freeAbCoeff (D.d 0 (freeAbOf (dec := D.decBasis 1) d)) d') ∧
    (∀ (n : Nat) (c : C.basis (n + 2)),
      freeAbCoeff (P.d (n + 1) (freeAbOf (dec := P.decBasis (n + 2)) ((hB (n + 2)).symm ▸ Sum.inr (Sum.inl c)))) =
      fun s => match cast (hB (n + 1)) s with
        | Sum.inr (Sum.inl c') => freeAbCoeff (C.d (n + 1) (freeAbOf (dec := C.decBasis (n + 2)) c)) c'
        | _ => 0) ∧
    (∀ (n : Nat) (d : D.basis (n + 2)),
      freeAbCoeff (P.d (n + 1) (freeAbOf (dec := P.decBasis (n + 2)) ((hB (n + 2)).symm ▸ Sum.inr (Sum.inr d)))) =
      fun s => match cast (hB (n + 1)) s with
        | Sum.inr (Sum.inr d') => freeAbCoeff (D.d (n + 1) (freeAbOf (dec := D.decBasis (n + 2)) d)) d'
        | _ => 0)

/-! ## Section 6: Main Theorem -/

/-- **Main Theorem (MO 370699 — Classifying Spaces of Amalgamated Monoids)**:
1. **James Adjunction**: For every pointed set `X` and monoid `M`, `jamesLift` gives a bijection
   `PtMap X (monToPt M) ≃ MonHom (james X) M`.
2. **Amalgamated Monoid Pushout**: For every cofibration `c : PtCofib A X`, monoid `M`, and
   pointed map `f : A → M`, the alternating-word monoid `M' = amalgMon M (cofibCompl c)` is the
   exact pushout of `J(X) ← J(A) → M` in `MonData`.
3. **Seifert-van Kampen for `π₁(BM')`**: Under universal group completion `GrpComp`, the group
   completion of `M'` is the exact pushout of `GrpComp(J(X)) ← GrpComp(J(A)) → GrpComp(M)` in `GrpData`.
4. **James Suspension Equivalence (`B(JX) ≃ ΣX`)**: For every pointed set `X`, the normalized
   bar complex `B_*(J(X))` is chain homotopy equivalent to the suspension complex `C_*(ΣX)`.
5. **Classifying Space Homotopy Pushout Equivalence (`BM' ≃ hocolim(B(JX) ← B(JA) → BM)`)**:
   For every cofibration `c : PtCofib A X`, monoid `M`, and pointed map `f : A → M`, letting
   `M' = amalgMon M (cofibCompl c)`:
   - The normalized bar complex `B_*(M')` is chain homotopy equivalent to the split complex
     `B_*(M) ⊕ C̃_*(Σ(X/A))`;
   - The homotopy pushout (mapping cone) complex of the induced classifying space span
     `B_*(J(X)) ← B_*(J(A)) → B_*(M)` (along the exact functorial bar maps `B_*(J(i))` and
     `B_*(f̃)`) is chain homotopy equivalent to `B_*(M')`. -/
theorem main :
    -- Part 1: James construction adjunction
    (∀ (X : PtSet) (M : MonData),
      (∀ (f : PtMap X (monToPt M)) (x : X.carrier),
        (jamesLift f).toFun ((jamesEta X).toFun x) = f.toFun x) ∧
      (∀ (φ : MonHom (james X) M),
        jamesLift ⟨fun x => φ.toFun ((jamesEta X).toFun x),
          by change φ.toFun ((jamesEta X).toFun X.pt) = M.one; rw [(jamesEta X).map_pt]; exact φ.map_one⟩ = φ)) ∧
    -- Part 2: Exact pushout in MonData via alternating normal forms
    (∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M)),
      IsMonPushout (jamesMap c.map) (jamesLift f)
        (amalgInX c M f) (amalgInM M (cofibCompl c) (cofibComplDecEq c))) ∧
    -- Part 3: Seifert-van Kampen pushout for group completions π₁(BM')
    (∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M))
       (GA GX GM GM' : GrpData)
       (ηA : MonHom (james A) GA.toMon) (ηX : MonHom (james X) GX.toMon)
       (ηM : MonHom M GM.toMon) (ηM' : MonHom (amalgMon M (cofibCompl c) (cofibComplDecEq c)) GM'.toMon),
      IsGrpCompletion (james A) GA ηA →
      IsGrpCompletion (james X) GX ηX →
      IsGrpCompletion M GM ηM →
      IsGrpCompletion (amalgMon M (cofibCompl c) (cofibComplDecEq c)) GM' ηM' →
      ∃ (i₁ : GrpHom GA GX) (i₂ : GrpHom GA GM) (j₁ : GrpHom GX GM') (j₂ : GrpHom GM GM'),
        monHomComp i₁.toMonHom ηA = monHomComp ηX (jamesMap c.map) ∧
        monHomComp i₂.toMonHom ηA = monHomComp ηM (jamesLift f) ∧
        monHomComp j₁.toMonHom ηX = monHomComp ηM' (amalgInX c M f) ∧
        monHomComp j₂.toMonHom ηM = monHomComp ηM' (amalgInM M (cofibCompl c) (cofibComplDecEq c)) ∧
        IsGrpPushout i₁ i₂ j₁ j₂) ∧
    -- Part 4: James suspension equivalence B_*(J(X)) ≃ C_*(Σ X)
    (∀ (X : PtSet),
      ∃ (BJX : FreeChainCx),
        IsBarComplex (james X) BJX ∧
        ChainHomotopyEquiv BJX (suspCx X)) ∧
    -- Part 5: Classifying space splitting and homotopy pushout equivalence
    (∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M)),
      let M' := amalgMon M (cofibCompl c) (cofibComplDecEq c)
      ∃ (BJA BJX BM BM' SplitC HoP : FreeChainCx)
        (fX : ChainMap BJA BJX) (fM : ChainMap BJA BM),
        IsBarComplex (james A) BJA ∧
        IsBarComplex (james X) BJX ∧
        IsBarComplex M BM ∧
        IsBarComplex M' BM' ∧
        IsBarMap (jamesMap c.map) BJA BJX fX ∧
        IsBarMap (jamesLift f) BJA BM fM ∧
        IsSplitComplex M (cofibCompl c) SplitC ∧
        IsHoPushoutCx fX fM HoP ∧
        ChainHomotopyEquiv BM' SplitC ∧
        ChainHomotopyEquiv BM' HoP) := by
  sorry

end OMA.S_mo_370699
