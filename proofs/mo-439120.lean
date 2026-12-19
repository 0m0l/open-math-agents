import OMAStatements.S_mo_439120
import Mathlib

-- Problem: mo-439120
-- Upstream: https://mathoverflow.net/questions/439120
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P439120
open OMA.S_mo_439120

theorem g_add_zero {A : Type} (G : AbGroup A) (a : A) : G.add a G.zero = a := by
  rw [G.add_comm]; exact G.zero_add a

theorem g_add_neg {A : Type} (G : AbGroup A) (a : A) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg a

theorem g_add4 {A : Type} (G : AbGroup A) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc a c]

theorem g_neg_unique {A : Type} (G : AbGroup A) (x y : A) (h : G.add x y = G.zero) :
    x = G.neg y := by
  have h2 : G.add (G.add x y) (G.neg y) = G.add G.zero (G.neg y) := by rw [h]
  rw [G.add_assoc, g_add_neg, g_add_zero, G.zero_add] at h2
  exact h2

theorem g_neg_add {A : Type} (G : AbGroup A) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply Eq.symm
  apply g_neg_unique
  rw [g_add4, G.add_left_neg, G.add_left_neg, G.zero_add]

theorem g_neg_neg {A : Type} (G : AbGroup A) (a : A) : G.neg (G.neg a) = a :=
  (g_neg_unique G a (G.neg a) (g_add_neg G a)).symm

theorem g_neg_zero {A : Type} (G : AbGroup A) : G.neg G.zero = G.zero :=
  (g_neg_unique G G.zero G.zero (G.zero_add _)).symm

theorem natSmul_add {A : Type} (G : AbGroup A) (n : Nat) (a b : A) :
    natSmul G n (G.add a b) = G.add (natSmul G n a) (natSmul G n b) := by
  induction n with
  | zero => exact (G.zero_add G.zero).symm
  | succ n ih =>
    show G.add (G.add a b) (natSmul G n (G.add a b)) =
      G.add (G.add a (natSmul G n a)) (G.add b (natSmul G n b))
    rw [ih, g_add4]

theorem zSmul_add {A : Type} (G : AbGroup A) (z : Int) (a b : A) :
    zSmul G z (G.add a b) = G.add (zSmul G z a) (zSmul G z b) := by
  cases z with
  | ofNat n => exact natSmul_add G n a b
  | negSucc n =>
    show G.neg (natSmul G (n+1) (G.add a b)) =
      G.add (G.neg (natSmul G (n+1) a)) (G.neg (natSmul G (n+1) b))
    rw [natSmul_add, g_neg_add]

theorem natSmul_zero {A : Type} (G : AbGroup A) (n : Nat) : natSmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show G.add G.zero (natSmul G n G.zero) = G.zero
    rw [ih, G.zero_add]

theorem zSmul_zero {A : Type} (G : AbGroup A) (z : Int) : zSmul G z G.zero = G.zero := by
  cases z with
  | ofNat n => exact natSmul_zero G n
  | negSucc n =>
    show G.neg (natSmul G (n+1) G.zero) = G.zero
    rw [natSmul_zero, g_neg_zero]

theorem op_add {F A : Type} (G : AbGroup A) (l : List F) (f : F → Int) (a b : F → A) :
    listSum G (l.map (fun x => zSmul G (f x) (G.add (a x) (b x)))) =
      G.add (listSum G (l.map (fun x => zSmul G (f x) (a x))))
        (listSum G (l.map (fun x => zSmul G (f x) (b x)))) := by
  induction l with
  | nil => exact (G.zero_add G.zero).symm
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [ih, zSmul_add, g_add4]

theorem op_zero {F A : Type} (G : AbGroup A) (l : List F) (f : F → Int) :
    listSum G (l.map (fun x => zSmul G (f x) G.zero)) = G.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [ih, zSmul_zero, G.zero_add]

def Zg {F A : Type} (G : AbGroup A) (D : F → Int) (k : Int) (l : List F) (M : F → F → Int)
    (c : F → A) : Prop :=
  (∀ x, D x ≠ k → c x = G.zero) ∧ ∀ y, listSum G (l.map (fun x => zSmul G (M x y) (c x))) = G.zero

structure Closed {F A : Type} (G : AbGroup A) (Z : (F → A) → Prop) : Prop where
  zero : Z (fun _ => G.zero)
  add : ∀ a b, Z a → Z b → Z (fun x => G.add (a x) (b x))
  neg : ∀ a, Z a → Z (fun x => G.neg (a x))

theorem Zg_closed {F A : Type} (G : AbGroup A) (D : F → Int) (k : Int) (l : List F)
    (M : F → F → Int) : Closed G (Zg G D k l M) where
  zero := ⟨fun _ _ => rfl, fun y => op_zero G l (fun x => M x y)⟩
  add := fun a b ha hb => by
    refine ⟨fun x hx => ?_, fun y => ?_⟩
    · show G.add (a x) (b x) = G.zero
      rw [ha.1 x hx, hb.1 x hx, G.zero_add]
    · show listSum G (l.map (fun x => zSmul G (M x y) (G.add (a x) (b x)))) = G.zero
      rw [op_add G l (fun x => M x y) a b, ha.2 y, hb.2 y, G.zero_add]
  neg := fun a ha => by
    refine ⟨fun x hx => ?_, fun y => ?_⟩
    · show G.neg (a x) = G.zero
      rw [ha.1 x hx, g_neg_zero]
    · show listSum G (l.map (fun x => zSmul G (M x y) (G.neg (a x)))) = G.zero
      have h1 : listSum G (l.map (fun x => zSmul G (M x y) (G.add (G.neg (a x)) (a x)))) =
          G.add (listSum G (l.map (fun x => zSmul G (M x y) (G.neg (a x)))))
            (listSum G (l.map (fun x => zSmul G (M x y) (a x)))) :=
        op_add G l (fun x => M x y) (fun x => G.neg (a x)) a
      have h2 : (fun x => zSmul G (M x y) (G.add (G.neg (a x)) (a x))) =
          (fun x => zSmul G (M x y) G.zero) := funext fun x => by rw [G.add_left_neg]
      rw [h2, op_zero, ha.2 y, g_add_zero] at h1
      exact h1.symm

def QR {F A : Type} (G : AbGroup A) (Z B : (F → A) → Prop) (c₁ c₂ : {c : F → A // Z c}) : Prop :=
  B (fun x => G.add (c₁.1 x) (G.neg (c₂.1 x)))

theorem B_congr {F A : Type} (B : (F → A) → Prop) (f g : F → A) (h : B f)
    (e : ∀ x, g x = f x) : B g := by
  have : g = f := funext e
  rw [this]; exact h

theorem key1 {A : Type} (G : AbGroup A) (a a' b : A) :
    G.add (G.add a b) (G.neg (G.add a' b)) = G.add a (G.neg a') := by
  rw [g_neg_add, g_add4, g_add_neg, g_add_zero]

theorem key2 {A : Type} (G : AbGroup A) (a a' b : A) :
    G.add (G.add b a) (G.neg (G.add b a')) = G.add a (G.neg a') := by
  rw [G.add_comm b a, G.add_comm b a', key1]

theorem key3 {A : Type} (G : AbGroup A) (a a' : A) :
    G.add (G.neg a') (G.neg (G.neg a)) = G.add a (G.neg a') := by
  rw [g_neg_neg, G.add_comm]

def szero {F A : Type} (G : AbGroup A) (Z : (F → A) → Prop) (hZ : Closed G Z) :
    {c : F → A // Z c} := ⟨fun _ => G.zero, hZ.zero⟩

def sadd {F A : Type} (G : AbGroup A) (Z : (F → A) → Prop) (hZ : Closed G Z)
    (a b : {c : F → A // Z c}) : {c : F → A // Z c} :=
  ⟨fun x => G.add (a.1 x) (b.1 x), hZ.add _ _ a.2 b.2⟩

def sneg {F A : Type} (G : AbGroup A) (Z : (F → A) → Prop) (hZ : Closed G Z)
    (a : {c : F → A // Z c}) : {c : F → A // Z c} :=
  ⟨fun x => G.neg (a.1 x), hZ.neg _ a.2⟩

def qadd {F A : Type} (G : AbGroup A) (Z B : (F → A) → Prop) (hZ : Closed G Z) :
    Quot (QR G Z B) → Quot (QR G Z B) → Quot (QR G Z B) :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk (QR G Z B) (sadd G Z hZ a b))
      (fun b b' h => Quot.sound (B_congr B _ _ h (fun x => key2 G (b.1 x) (b'.1 x) (a.1 x)))))
    (fun a a' h => by
      funext q
      induction q using Quot.ind with
      | mk b =>
      show Quot.mk _ (sadd G Z hZ a b) = Quot.mk _ (sadd G Z hZ a' b)
      exact Quot.sound (B_congr B _ _ h (fun x => key1 G (a.1 x) (a'.1 x) (b.1 x))))

def qneg {F A : Type} (G : AbGroup A) (Z B : (F → A) → Prop) (hZ : Closed G Z) :
    Quot (QR G Z B) → Quot (QR G Z B) :=
  Quot.lift (fun a => Quot.mk (QR G Z B) (sneg G Z hZ a))
    (fun a a' h => by
      apply Eq.symm
      apply Quot.sound
      exact B_congr B _ _ h (fun x => key3 G (a.1 x) (a'.1 x)))

def QG {F A : Type} (G : AbGroup A) (Z B : (F → A) → Prop) (hZ : Closed G Z) :
    AbGroup (Quot (QR G Z B)) where
  zero := Quot.mk _ (szero G Z hZ)
  add := qadd G Z B hZ
  neg := qneg G Z B hZ
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | mk a =>
    induction b using Quot.ind with | mk b =>
    induction c using Quot.ind with | mk c =>
    show Quot.mk _ (sadd G Z hZ (sadd G Z hZ a b) c) = Quot.mk _ (sadd G Z hZ a (sadd G Z hZ b c))
    exact congrArg _ (Subtype.ext (funext fun x => G.add_assoc _ _ _))
  add_comm := by
    intro a b
    induction a using Quot.ind with | mk a =>
    induction b using Quot.ind with | mk b =>
    show Quot.mk _ (sadd G Z hZ a b) = Quot.mk _ (sadd G Z hZ b a)
    exact congrArg _ (Subtype.ext (funext fun x => G.add_comm _ _))
  zero_add := by
    intro a
    induction a using Quot.ind with | mk a =>
    show Quot.mk _ (sadd G Z hZ (szero G Z hZ) a) = Quot.mk _ a
    exact congrArg _ (Subtype.ext (funext fun x => G.zero_add _))
  add_left_neg := by
    intro a
    induction a using Quot.ind with | mk a =>
    show Quot.mk _ (sadd G Z hZ (sneg G Z hZ a) a) = Quot.mk _ (szero G Z hZ)
    exact congrArg _ (Subtype.ext (funext fun x => G.add_left_neg _))

theorem QG_canon {F A : Type} (G : AbGroup A) (Z B : (F → A) → Prop) (hZ : Closed G Z) :
    (∀ z : {c : F → A // Z c}, (∀ x, z.1 x = G.zero) → (QG G Z B hZ).zero = Quot.mk _ z) ∧
    (∀ a b s : {c : F → A // Z c}, (∀ x, s.1 x = G.add (a.1 x) (b.1 x)) →
      (QG G Z B hZ).add (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ s) :=
  ⟨fun z hz => congrArg (Quot.mk _) (Subtype.ext (funext fun x => (hz x).symm)),
   fun a b s hs => congrArg (Quot.mk _) (Subtype.ext (funext fun x => (hs x).symm))⟩

theorem QG_iso {F A : Type} (G : AbGroup A) (Z1 B1 Z2 B2 : (F → A) → Prop)
    (h1 : Closed G Z1) (h2 : Closed G Z2) (hZ : ∀ c, Z1 c ↔ Z2 c) (hB : ∀ c, B1 c ↔ B2 c) :
    Nonempty (AbGroupIso (QG G Z1 B1 h1) (QG G Z2 B2 h2)) :=
  ⟨{ toHom := { toFun := Quot.lift (fun z => Quot.mk _ ⟨z.1, (hZ z.1).1 z.2⟩)
                  (fun a b h => Quot.sound ((hB _).1 h))
                map_add := by
                  intro x y
                  induction x using Quot.ind with | mk a =>
                  induction y using Quot.ind with | mk b =>
                  rfl }
     invHom := { toFun := Quot.lift (fun z => Quot.mk _ ⟨z.1, (hZ z.1).2 z.2⟩)
                  (fun a b h => Quot.sound ((hB _).2 h))
                 map_add := by
                  intro x y
                  induction x using Quot.ind with | mk a =>
                  induction y using Quot.ind with | mk b =>
                  rfl }
     left_inv := by
       intro x
       induction x using Quot.ind with | mk a =>
       rfl
     right_inv := by
       intro x
       induction x using Quot.ind with | mk a =>
       rfl }⟩

def isoComp {A B C : Type} {G : AbGroup A} {H : AbGroup B} {K : AbGroup C}
    (f : AbGroupIso G H) (g : AbGroupIso H K) : AbGroupIso G K where
  toHom := ⟨fun x => g.toHom.toFun (f.toHom.toFun x),
    fun x y => (congrArg g.toHom.toFun (f.toHom.map_add x y)).trans (g.toHom.map_add _ _)⟩
  invHom := ⟨fun z => f.invHom.toFun (g.invHom.toFun z),
    fun x y => (congrArg f.invHom.toFun (g.invHom.map_add x y)).trans (f.invHom.map_add _ _)⟩
  left_inv := fun x => (congrArg f.invHom.toFun (g.left_inv (f.toHom.toFun x))).trans (f.left_inv x)
  right_inv := fun z => (congrArg g.toHom.toFun (f.right_inv (g.invHom.toFun z))).trans (g.right_inv z)

theorem cyc_closed {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    Closed G (IsCycle P G k) :=
  Zg_closed G (fun x => (P.dim x : Int)) k P.faces (fun x y => P.inc x y)

theorem cocyc_closed {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    Closed G (IsCocycle P G k) :=
  Zg_closed G (fun x => (P.dim x : Int)) k P.faces (fun y x => P.inc x y)

def HG {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    AbGroup (Homology P G k) :=
  QG G (IsCycle P G k) (IsBoundary P G k) (cyc_closed P G k)

def CG {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    AbGroup (Cohomology P G k) :=
  QG G (IsCocycle P G k) (IsCoboundary P G k) (cocyc_closed P G k)

theorem HG_canon {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    IsCanonicalHomologyGroup P G k (HG P G k) :=
  QG_canon G (IsCycle P G k) (IsBoundary P G k) (cyc_closed P G k)

theorem CG_canon {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int) :
    IsCanonicalCohomologyGroup P G k (CG P G k) :=
  QG_canon G (IsCocycle P G k) (IsCoboundary P G k) (cocyc_closed P G k)

theorem ddim {n : Nat} (P : PolytopalComplex n) (x : P.Face) :
    (((dualComplex P).dim x : Nat) : Int) = (n : Int) - (P.dim x : Int) := by
  have h := P.dim_le x
  show ((n - P.dim x : Nat) : Int) = _
  omega

theorem dimiff {n : Nat} (P : PolytopalComplex n) (k j : Int) (hj : j = (n : Int) - k)
    (x : P.Face) : ((P.dim x : Int) = k ↔ (((dualComplex P).dim x : Nat) : Int) = j) := by
  rw [ddim]
  constructor <;> intro h <;> omega

theorem chain_tr {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) (c : P.Face → A) :
    IsChain P G k c ↔ IsChain (dualComplex P) G j c :=
  ⟨fun hc x hx => hc x (fun e => hx ((dimiff P k j hj x).1 e)),
   fun hc x hx => hc x (fun e => hx ((dimiff P k j hj x).2 e))⟩

theorem cyc_iff {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) (c : P.Face → A) :
    IsCycle P G k c ↔ IsCocycle (dualComplex P) G j c :=
  ⟨fun h => ⟨(chain_tr P G k j hj c).1 h.1, h.2⟩, fun h => ⟨(chain_tr P G k j hj c).2 h.1, h.2⟩⟩

theorem bd_iff {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) (c : P.Face → A) :
    IsBoundary P G k c ↔ IsCoboundary (dualComplex P) G j c :=
  ⟨fun ⟨h1, b, hb, he⟩ => ⟨(chain_tr P G k j hj c).1 h1, b,
      (chain_tr P G (k + 1) (j - 1) (by omega) b).1 hb, he⟩,
   fun ⟨h1, b, hb, he⟩ => ⟨(chain_tr P G k j hj c).2 h1, b,
      (chain_tr P G (k + 1) (j - 1) (by omega) b).2 hb, he⟩⟩

theorem cocyc_iff {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) (c : P.Face → A) :
    IsCocycle P G k c ↔ IsCycle (dualComplex P) G j c :=
  ⟨fun h => ⟨(chain_tr P G k j hj c).1 h.1, h.2⟩, fun h => ⟨(chain_tr P G k j hj c).2 h.1, h.2⟩⟩

theorem cobd_iff {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) (c : P.Face → A) :
    IsCoboundary P G k c ↔ IsBoundary (dualComplex P) G j c :=
  ⟨fun ⟨h1, b, hb, he⟩ => ⟨(chain_tr P G k j hj c).1 h1, b,
      (chain_tr P G (k - 1) (j + 1) (by omega) b).1 hb, he⟩,
   fun ⟨h1, b, hb, he⟩ => ⟨(chain_tr P G k j hj c).2 h1, b,
      (chain_tr P G (k - 1) (j + 1) (by omega) b).2 hb, he⟩⟩

theorem iso1 {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) : Nonempty (AbGroupIso (HG P G k) (CG (dualComplex P) G j)) :=
  QG_iso G (IsCycle P G k) (IsBoundary P G k) (IsCocycle (dualComplex P) G j)
    (IsCoboundary (dualComplex P) G j) (cyc_closed P G k) (cocyc_closed (dualComplex P) G j)
    (cyc_iff P G k j hj) (bd_iff P G k j hj)

theorem iso2 {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) : Nonempty (AbGroupIso (CG P G k) (HG (dualComplex P) G j)) :=
  QG_iso G (IsCocycle P G k) (IsCoboundary P G k) (IsCycle (dualComplex P) G j)
    (IsBoundary (dualComplex P) G j) (cocyc_closed P G k) (cyc_closed (dualComplex P) G j)
    (cocyc_iff P G k j hj) (cobd_iff P G k j hj)

theorem iso1' {n : Nat} (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k j : Int)
    (hj : j = (n : Int) - k) : Nonempty (AbGroupIso (CG (dualComplex P) G j) (HG P G k)) :=
  QG_iso G (IsCocycle (dualComplex P) G j) (IsCoboundary (dualComplex P) G j)
    (IsCycle P G k) (IsBoundary P G k) (cocyc_closed (dualComplex P) G j) (cyc_closed P G k)
    (fun c => (cyc_iff P G k j hj c).symm) (fun c => (bd_iff P G k j hj c).symm)

/- chains -/
def SC {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => R x y ∧ SC R (y :: rest)

theorem SC_congr {α : Type} (R R' : α → α → Prop) (h : ∀ a b, R a b ↔ R' a b) :
    ∀ l : List α, SC R l ↔ SC R' l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | x :: y :: rest => by
    simp only [SC]
    rw [h x y, SC_congr R R' h (y :: rest)]

theorem SC_snoc {α : Type} (R : α → α → Prop) (y x : α) :
    ∀ m : List α, SC R (m ++ [y] ++ [x]) ↔ SC R (m ++ [y]) ∧ R y x
  | [] => by simp [SC]
  | [a] => by simp [SC, and_assoc]
  | a :: b :: m => by
    have ih := SC_snoc R y x (b :: m)
    simp only [List.cons_append, SC] at ih ⊢
    rw [ih, and_assoc]

theorem SC_rev {α : Type} (R : α → α → Prop) :
    ∀ (l : List α) (x : α), SC R (x :: l) ↔ SC (fun a b => R b a) (l.reverse ++ [x])
  | [], x => by simp [SC]
  | y :: t, x => by
    rw [List.reverse_cons, SC_snoc]
    simp only [SC]
    rw [SC_rev R t y]
    exact and_comm

theorem isc_SC {n : Nat} (P : PolytopalComplex n) :
    ∀ l : List P.Face, IsStrictChain P l ↔ SC (fun x y => P.le x y ∧ x ≠ y) l
  | [] => by simp [IsStrictChain, SC]
  | [_] => by simp [IsStrictChain, SC]
  | x :: y :: rest => by
    simp only [IsStrictChain, SC]
    rw [isc_SC P (y :: rest), and_assoc]

theorem part2a {n : Nat} (P : PolytopalComplex n) (l : List P.Face) :
    IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse := by
  cases l with
  | nil => simp [IsStrictChain]
  | cons x t =>
    rw [isc_SC P (x :: t), isc_SC (dualComplex P) ((x :: t).reverse), SC_rev, List.reverse_cons]
    apply SC_congr
    intro a b
    show (P.le b a ∧ b ≠ a) ↔ (P.le b a ∧ a ≠ b)
    exact ⟨fun h => ⟨h.1, fun e => h.2 e.symm⟩, fun h => ⟨h.1, fun e => h.2 e.symm⟩⟩

theorem part2b {n : Nat} (P : PolytopalComplex n) (σ : P.Face) (l : List P.Face) :
    IsDualCellChain P σ l ↔ IsClosedFaceChain (dualComplex P) σ l.reverse :=
  ⟨fun ⟨h1, h2⟩ => ⟨(part2a P l).1 h1, (List.getLast?_reverse (l := l)).trans h2⟩,
   fun ⟨h1, h2⟩ => ⟨(part2a P l).2 h1, (List.getLast?_reverse (l := l)).symm.trans h2⟩⟩

theorem zadd (a b : Int) : zAbGroup.add a b = a + b := rfl
theorem zneg (a : Int) : zAbGroup.neg a = -a := rfl
theorem zzero : zAbGroup.zero = 0 := rfl

theorem part3a {n : Nat} (P : PolytopalComplex n) (k : Nat) (hk : k ≤ n) :
    faceCount (dualComplex P) k = faceCount P (n - k) := by
  show (P.faces.filter (fun x => decide (n - P.dim x = k))).length =
    (P.faces.filter (fun x => decide (P.dim x = n - k))).length
  congr 1
  apply List.filter_congr
  intro x _
  have := P.dim_le x
  simp only [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem euler_aux {n : Nat} (P : PolytopalComplex n) (l : List P.Face) :
    listSum zAbGroup (l.map (fun x => if (n - P.dim x) % 2 = 0 then (1:Int) else -1)) =
      (if n % 2 = 0 then (1:Int) else -1) *
        listSum zAbGroup (l.map (fun x => if P.dim x % 2 = 0 then (1:Int) else -1)) := by
  induction l with
  | nil => show (0:Int) = _ * 0; rw [Int.mul_zero]
  | cons a t ih =>
    simp only [List.map_cons, listSum, zadd]
    rw [ih, Int.mul_add]
    congr 1
    have := P.dim_le a
    split <;> split <;> split <;> omega

theorem part3b {n : Nat} (P : PolytopalComplex n) :
    eulerChar (dualComplex P) = (if n % 2 = 0 then 1 else -1) * eulerChar P :=
  euler_aux P P.faces

/- integer sums -/
def sm {F : Type} : List F → (F → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sm xs f

theorem natSmul_z (n : Nat) (m : Int) : natSmul zAbGroup n m = (n : Int) * m := by
  induction n with
  | zero => show (0:Int) = ((0:Nat):Int) * m; simp
  | succ n ih =>
    show m + natSmul zAbGroup n m = ((Nat.succ n : Nat) : Int) * m
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem zSmul_z (z m : Int) : zSmul zAbGroup z m = z * m := by
  cases z with
  | ofNat n => exact natSmul_z n m
  | negSucc n =>
    show -(natSmul zAbGroup (Nat.succ n) m) = Int.negSucc n * m
    rw [natSmul_z, Int.negSucc_eq, Int.neg_mul, Int.natCast_succ]

theorem ls_sm {F : Type} (l : List F) (f : F → Int) (c : F → Int) :
    listSum zAbGroup (l.map (fun x => zSmul zAbGroup (f x) (c x))) = sm l (fun x => f x * c x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, listSum, sm]
    rw [ih, zSmul_z]
    rfl

theorem sm_add {F : Type} (l : List F) (f g : F → Int) :
    sm l (fun x => f x + g x) = sm l f + sm l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sm]
    rw [ih]
    omega

theorem sm_mul {F : Type} (l : List F) (f g : F → Int) (m : Int) :
    sm l (fun x => f x * (m * g x)) = m * sm l (fun x => f x * g x) := by
  induction l with
  | nil => show (0:Int) = m * 0; rw [Int.mul_zero]
  | cons a t ih =>
    simp only [sm]
    rw [ih, Int.mul_add, Int.mul_left_comm]

/- the cube -/
def cL : List (Fin 26) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]

def cdim (x : Fin 26) : Nat := if x.val < 8 then 0 else if x.val < 20 then 1 else 2

def cmask (x : Fin 26) : Nat :=
  [1,2,4,8,16,32,64,128,3,12,48,192,5,10,80,160,17,34,68,136,15,240,51,204,85,170].getD x.val 0

def cleB (y x : Fin 26) : Bool := Nat.land (cmask y) (cmask x) == cmask y

def cinc (x y : Fin 26) : Int :=
  if x = 8 then (if y = 1 then 1 else if y = 0 then -1 else 0) else
  if x = 9 then (if y = 3 then 1 else if y = 2 then -1 else 0) else
  if x = 10 then (if y = 5 then 1 else if y = 4 then -1 else 0) else
  if x = 11 then (if y = 7 then 1 else if y = 6 then -1 else 0) else
  if x = 12 then (if y = 2 then 1 else if y = 0 then -1 else 0) else
  if x = 13 then (if y = 3 then 1 else if y = 1 then -1 else 0) else
  if x = 14 then (if y = 6 then 1 else if y = 4 then -1 else 0) else
  if x = 15 then (if y = 7 then 1 else if y = 5 then -1 else 0) else
  if x = 16 then (if y = 4 then 1 else if y = 0 then -1 else 0) else
  if x = 17 then (if y = 5 then 1 else if y = 1 then -1 else 0) else
  if x = 18 then (if y = 6 then 1 else if y = 2 then -1 else 0) else
  if x = 19 then (if y = 7 then 1 else if y = 3 then -1 else 0) else
  if x = 20 then (if y = 8 ∨ y = 13 then 1 else if y = 9 ∨ y = 12 then -1 else 0) else
  if x = 21 then (if y = 10 ∨ y = 15 then 1 else if y = 11 ∨ y = 14 then -1 else 0) else
  if x = 22 then (if y = 8 ∨ y = 17 then 1 else if y = 10 ∨ y = 16 then -1 else 0) else
  if x = 23 then (if y = 9 ∨ y = 19 then 1 else if y = 11 ∨ y = 18 then -1 else 0) else
  if x = 24 then (if y = 12 ∨ y = 18 then 1 else if y = 14 ∨ y = 16 then -1 else 0) else
  if x = 25 then (if y = 13 ∨ y = 19 then 1 else if y = 15 ∨ y = 17 then -1 else 0) else 0

def w1 (x y : Fin 26) : Fin 26 :=
  (cL.find? (fun z => decide (cdim z = cdim y + 1) && cleB y z && cleB z x)).getD 0

def w2 (x y : Fin 26) : Fin 26 :=
  (cL.reverse.find? (fun z => decide (cdim z = cdim y + 1) && cleB y z && cleB z x)).getD 0

theorem c_nodup : cL.Nodup := by decide
theorem c_complete : ∀ x : Fin 26, x ∈ cL := by decide
theorem cdim_le : ∀ x : Fin 26, cdim x ≤ 2 := by decide
theorem c_refl : ∀ x : Fin 26, cleB x x = true := by decide
theorem c_antisymm : ∀ x y : Fin 26, cleB x y = true → cleB y x = true → x = y := by decide
theorem c_trans : ∀ x y z : Fin 26, cleB x y = true → cleB y z = true → cleB x z = true := by
  decide +kernel
theorem c_ledim : ∀ x y : Fin 26, cleB x y = true → cdim x ≤ cdim y := by decide
theorem c_supp : ∀ x y : Fin 26, cinc x y ≠ 0 → cdim x = cdim y + 1 ∧ cleB y x = true := by
  decide +kernel
theorem c_unit : ∀ x y : Fin 26, cdim x = cdim y + 1 → cleB y x = true →
    cinc x y = 1 ∨ cinc x y = -1 := by decide +kernel
theorem c_sq : ∀ x y : Fin 26, listSum zAbGroup (cL.map (fun z => cinc x z * cinc z y)) = 0 := by
  decide +kernel
theorem c_wit : ∀ x y : Fin 26, cdim x = cdim y + 2 → cleB y x = true →
    w1 x y ≠ w2 x y ∧ ∀ z : Fin 26,
      ((cdim z = cdim y + 1 ∧ cleB y z = true ∧ cleB z x = true) ↔ (z = w1 x y ∨ z = w2 x y)) := by
  decide +kernel

abbrev Q : PolytopalComplex 2 where
  Face := Fin 26
  faces := cL
  faces_nodup := c_nodup
  faces_complete := c_complete
  dim := cdim
  dim_le := cdim_le
  le := fun y x => cleB y x = true
  le_refl := c_refl
  le_antisymm := c_antisymm
  le_trans := c_trans
  le_dim := c_ledim
  inc := cinc
  inc_support := c_supp
  inc_unit := c_unit
  inc_sq_zero := c_sq
  diamond := fun x y h1 h2 => ⟨w1 x y, w2 x y, (c_wit x y h1 h2).1, (c_wit x y h1 h2).2⟩

theorem bdQ (c : Fin 26 → Int) (y : Fin 26) :
    boundaryFn Q zAbGroup c y = sm cL (fun x => cinc x y * c x) :=
  ls_sm cL (fun x => cinc x y) c

theorem cases26 (x : Fin 26) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
    x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨
    x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 := by
  revert x; decide

def om (x : Fin 26) : Int :=
  if x = 20 ∨ x = 23 ∨ x = 24 then 1 else if x = 21 ∨ x = 22 ∨ x = 25 then -1 else 0
def d0 (x : Fin 26) : Int := if x = 0 then 1 else 0

theorem om_chain : ∀ x : Fin 26, (cdim x : Int) ≠ 2 → om x = 0 := by decide
theorem om_cyc : ∀ y : Fin 26, sm cL (fun x => cinc x y * om x) = 0 := by decide +kernel
theorem d0_chain : ∀ x : Fin 26, (cdim x : Int) ≠ 0 → d0 x = 0 := by decide
theorem d0_cyc : ∀ y : Fin 26, sm cL (fun x => cinc x y * d0 x) = 0 := by decide +kernel
theorem dim2_cases : ∀ x : Fin 26, (cdim x : Int) = 2 →
    x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 := by decide
theorem not2 : ∀ x : Fin 26, (cdim x : Int) ≠ 1 + 1 →
    x ≠ 21 ∧ x ≠ 22 ∧ x ≠ 23 ∧ x ≠ 24 ∧ x ≠ 25 := by decide
theorem not1 : ∀ x : Fin 26, (cdim x : Int) ≠ 0 + 1 →
    x ≠ 8 ∧ x ≠ 12 ∧ x ≠ 16 ∧ x ≠ 13 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 19 := by decide

theorem omc (m : Int) : IsCycle Q zAbGroup 2 (fun x => m * om x) :=
  ⟨fun x hx => by show m * om x = 0; rw [om_chain x hx, Int.mul_zero],
   fun y => by
    rw [bdQ]
    show sm cL (fun x => cinc x y * (m * om x)) = 0
    rw [sm_mul, om_cyc, Int.mul_zero]⟩

theorem d0c (m : Int) : IsCycle Q zAbGroup 0 (fun x => m * d0 x) :=
  ⟨fun x hx => by show m * d0 x = 0; rw [d0_chain x hx, Int.mul_zero],
   fun y => by
    rw [bdQ]
    show sm cL (fun x => cinc x y * (m * d0 x)) = 0
    rw [sm_mul, d0_cyc, Int.mul_zero]⟩

def h2iso : AbGroupIso (HG Q zAbGroup 2) zAbGroup where
  toHom := ⟨Quot.lift (fun z => z.1 20) (fun a b h => by
      obtain ⟨_, b3, hb3, he⟩ := h
      have hz : ∀ x, b3 x = 0 := fun x => hb3 x (by
        have := cdim_le x
        show ((cdim x : Nat) : Int) ≠ 2 + 1
        omega)
      have e := he 20
      rw [bdQ] at e
      simp only [hz, Int.mul_zero] at e
      simp only [sm, cL, zadd, zneg] at e
      omega),
    fun x y => by
      induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
      rfl⟩
  invHom := ⟨fun m => Quot.mk _ ⟨fun x => m * om x, omc m⟩,
    fun m m' => ((HG_canon Q zAbGroup 2).2 _ _ _ (fun x => Int.add_mul m m' (om x))).symm⟩
  left_inv := by
    intro q
    induction q using Quot.ind with | mk c =>
    obtain ⟨c, hc⟩ := c
    have e8 : sm cL (fun x => cinc x 8 * c x) = 0 := (bdQ c 8).symm.trans (hc.2 8)
    have e9 : sm cL (fun x => cinc x 9 * c x) = 0 := (bdQ c 9).symm.trans (hc.2 9)
    have e10 : sm cL (fun x => cinc x 10 * c x) = 0 := (bdQ c 10).symm.trans (hc.2 10)
    have e11 : sm cL (fun x => cinc x 11 * c x) = 0 := (bdQ c 11).symm.trans (hc.2 11)
    have e12 : sm cL (fun x => cinc x 12 * c x) = 0 := (bdQ c 12).symm.trans (hc.2 12)
    have e13 : sm cL (fun x => cinc x 13 * c x) = 0 := (bdQ c 13).symm.trans (hc.2 13)
    have e14 : sm cL (fun x => cinc x 14 * c x) = 0 := (bdQ c 14).symm.trans (hc.2 14)
    have e15 : sm cL (fun x => cinc x 15 * c x) = 0 := (bdQ c 15).symm.trans (hc.2 15)
    have e16 : sm cL (fun x => cinc x 16 * c x) = 0 := (bdQ c 16).symm.trans (hc.2 16)
    have e17 : sm cL (fun x => cinc x 17 * c x) = 0 := (bdQ c 17).symm.trans (hc.2 17)
    have e18 : sm cL (fun x => cinc x 18 * c x) = 0 := (bdQ c 18).symm.trans (hc.2 18)
    have e19 : sm cL (fun x => cinc x 19 * c x) = 0 := (bdQ c 19).symm.trans (hc.2 19)
    simp [sm, cL, cinc] at e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
    have hpt : ∀ x, c 20 * om x = c x := by
      intro x
      by_cases hx : (cdim x : Int) = 2
      · rcases dim2_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [om] <;> omega
      · rw [om_chain x hx, hc.1 x hx]
        exact Int.mul_zero _
    show Quot.mk (HomologyRel Q zAbGroup 2) (⟨fun x => c 20 * om x, omc (c 20)⟩ :
      {c : Fin 26 → Int // IsCycle Q zAbGroup 2 c}) = Quot.mk _ ⟨c, hc⟩
    exact congrArg (Quot.mk _) (Subtype.ext (funext hpt))
  right_inv := fun m => by
    show m * om 20 = m
    simp [om]

def b2 (c : Fin 26 → Int) : Fin 26 → Int := fun x =>
  if x = 21 then c 10 + c 8 else if x = 22 then c 8 else if x = 23 then c 9 else
  if x = 24 then c 12 else if x = 25 then c 13 else 0

def h1iso : AbGroupIso (HG Q zAbGroup 1) unitAbGroup where
  toHom := ⟨fun _ => (), fun _ _ => rfl⟩
  invHom := ⟨fun _ => (HG Q zAbGroup 1).zero, fun _ _ => ((HG Q zAbGroup 1).zero_add _).symm⟩
  left_inv := by
    intro q
    induction q using Quot.ind with | mk c =>
    obtain ⟨c, hc⟩ := c
    show Quot.mk _ (szero zAbGroup (IsCycle Q zAbGroup 1) (cyc_closed Q zAbGroup 1)) =
      Quot.mk _ ⟨c, hc⟩
    apply Eq.symm
    apply Quot.sound
    show IsBoundary Q zAbGroup 1 (fun x => zAbGroup.add (c x) (zAbGroup.neg zAbGroup.zero))
    refine ⟨fun x hx => ?_, b2 c, fun x hx => ?_, fun y => ?_⟩
    · show c x + -0 = 0
      rw [hc.1 x hx]
      rfl
    · obtain ⟨h1, h2, h3, h4, h5⟩ := not2 x hx
      simp [b2, h1, h2, h3, h4, h5, zzero]
    · have z0 : c 0 = 0 := hc.1 0 (by decide)
      have z1 : c 1 = 0 := hc.1 1 (by decide)
      have z2 : c 2 = 0 := hc.1 2 (by decide)
      have z3 : c 3 = 0 := hc.1 3 (by decide)
      have z4 : c 4 = 0 := hc.1 4 (by decide)
      have z5 : c 5 = 0 := hc.1 5 (by decide)
      have z6 : c 6 = 0 := hc.1 6 (by decide)
      have z7 : c 7 = 0 := hc.1 7 (by decide)
      have z20 : c 20 = 0 := hc.1 20 (by decide)
      have z21 : c 21 = 0 := hc.1 21 (by decide)
      have z22 : c 22 = 0 := hc.1 22 (by decide)
      have z23 : c 23 = 0 := hc.1 23 (by decide)
      have z24 : c 24 = 0 := hc.1 24 (by decide)
      have z25 : c 25 = 0 := hc.1 25 (by decide)
      have v0 : sm cL (fun x => cinc x 0 * c x) = 0 := (bdQ c 0).symm.trans (hc.2 0)
      have v1 : sm cL (fun x => cinc x 1 * c x) = 0 := (bdQ c 1).symm.trans (hc.2 1)
      have v2 : sm cL (fun x => cinc x 2 * c x) = 0 := (bdQ c 2).symm.trans (hc.2 2)
      have v3 : sm cL (fun x => cinc x 3 * c x) = 0 := (bdQ c 3).symm.trans (hc.2 3)
      have v4 : sm cL (fun x => cinc x 4 * c x) = 0 := (bdQ c 4).symm.trans (hc.2 4)
      have v5 : sm cL (fun x => cinc x 5 * c x) = 0 := (bdQ c 5).symm.trans (hc.2 5)
      have v6 : sm cL (fun x => cinc x 6 * c x) = 0 := (bdQ c 6).symm.trans (hc.2 6)
      have v7 : sm cL (fun x => cinc x 7 * c x) = 0 := (bdQ c 7).symm.trans (hc.2 7)
      simp [sm, cL, cinc] at v0 v1 v2 v3 v4 v5 v6 v7
      rw [bdQ]
      show sm cL (fun x => cinc x y * b2 c x) = c y + -0
      rcases cases26 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sm, cL, cinc, b2] <;> omega
  right_inv := fun _ => rfl

def b1f (c : Fin 26 → Int) : Fin 26 → Int := fun x =>
  if x = 8 then c 1 + c 3 + c 5 + c 7 else if x = 12 then c 2 + c 6 else if x = 16 then c 4 else
  if x = 13 then c 3 + c 7 else if x = 17 then c 5 else if x = 18 then c 6 else
  if x = 19 then c 7 else 0

def h0iso : AbGroupIso (HG Q zAbGroup 0) zAbGroup where
  toHom := ⟨Quot.lift (fun z => sm cL z.1) (fun a b h => by
      obtain ⟨_, b1, _, he⟩ := h
      have e : sm cL (fun y => sm cL (fun x => cinc x y * b1 x)) =
          sm cL (fun y => a.1 y + -(b.1 y)) := by
        congr 1
        funext y
        rw [← bdQ]
        exact he y
      simp [sm, cL, cinc] at e
      show sm cL a.1 = sm cL b.1
      simp only [sm, cL]
      omega),
    fun x y => by
      induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
      exact sm_add cL a.1 b.1⟩
  invHom := ⟨fun m => Quot.mk _ ⟨fun x => m * d0 x, d0c m⟩,
    fun m m' => ((HG_canon Q zAbGroup 0).2 _ _ _ (fun x => Int.add_mul m m' (d0 x))).symm⟩
  left_inv := by
    intro q
    induction q using Quot.ind with | mk c =>
    obtain ⟨c, hc⟩ := c
    show Quot.mk (HomologyRel Q zAbGroup 0) (⟨fun x => sm cL c * d0 x, d0c (sm cL c)⟩ :
      {c : Fin 26 → Int // IsCycle Q zAbGroup 0 c}) = Quot.mk _ ⟨c, hc⟩
    apply Eq.symm
    apply Quot.sound
    show IsBoundary Q zAbGroup 0 (fun x => zAbGroup.add (c x) (zAbGroup.neg (sm cL c * d0 x)))
    refine ⟨fun x hx => ?_, b1f c, fun x hx => ?_, fun y => ?_⟩
    · show c x + -(sm cL c * d0 x) = 0
      rw [hc.1 x hx, d0_chain x hx, Int.mul_zero]
      rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := not1 x hx
      simp [b1f, h1, h2, h3, h4, h5, h6, h7, zzero]
    · have z8 : c 8 = 0 := hc.1 8 (by decide)
      have z9 : c 9 = 0 := hc.1 9 (by decide)
      have z10 : c 10 = 0 := hc.1 10 (by decide)
      have z11 : c 11 = 0 := hc.1 11 (by decide)
      have z12 : c 12 = 0 := hc.1 12 (by decide)
      have z13 : c 13 = 0 := hc.1 13 (by decide)
      have z14 : c 14 = 0 := hc.1 14 (by decide)
      have z15 : c 15 = 0 := hc.1 15 (by decide)
      have z16 : c 16 = 0 := hc.1 16 (by decide)
      have z17 : c 17 = 0 := hc.1 17 (by decide)
      have z18 : c 18 = 0 := hc.1 18 (by decide)
      have z19 : c 19 = 0 := hc.1 19 (by decide)
      have z20 : c 20 = 0 := hc.1 20 (by decide)
      have z21 : c 21 = 0 := hc.1 21 (by decide)
      have z22 : c 22 = 0 := hc.1 22 (by decide)
      have z23 : c 23 = 0 := hc.1 23 (by decide)
      have z24 : c 24 = 0 := hc.1 24 (by decide)
      have z25 : c 25 = 0 := hc.1 25 (by decide)
      rw [bdQ]
      show sm cL (fun x => cinc x y * b1f c x) = c y + -(sm cL c * d0 y)
      rcases cases26 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sm, cL, cinc, b1f, d0] <;> omega
  right_inv := fun m => by
    show sm cL (fun x => m * d0 x) = m
    simp [sm, cL, d0]

theorem final : type_of% @OMA.S_mo_439120.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P A G k
    exact ⟨⟨HG P G k, CG (dualComplex P) G ((n : Int) - k), HG_canon P G k,
      CG_canon (dualComplex P) G ((n : Int) - k), iso1 P G k _ rfl⟩,
      ⟨CG P G k, HG (dualComplex P) G ((n : Int) - k), CG_canon P G k,
      HG_canon (dualComplex P) G ((n : Int) - k), iso2 P G k _ rfl⟩⟩
  · intro n P l
    exact ⟨part2a P l, fun σ => part2b P σ l⟩
  · intro n P
    exact ⟨fun k hk => part3a P k hk, part3b P⟩
  · refine ⟨Q, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, ⟨HG Q zAbGroup 0, HG_canon Q zAbGroup 0, ⟨h0iso⟩⟩,
      ⟨HG Q zAbGroup 1, HG_canon Q zAbGroup 1, ⟨h1iso⟩⟩,
      ⟨HG Q zAbGroup 2, HG_canon Q zAbGroup 2, ⟨h2iso⟩⟩, ?_, ?_, ?_⟩
    · obtain ⟨i⟩ := iso1' Q zAbGroup 0 2 (by omega)
      exact ⟨CG (dualComplex Q) zAbGroup 2, CG_canon (dualComplex Q) zAbGroup 2, ⟨isoComp i h0iso⟩⟩
    · obtain ⟨i⟩ := iso1' Q zAbGroup 1 1 (by omega)
      exact ⟨CG (dualComplex Q) zAbGroup 1, CG_canon (dualComplex Q) zAbGroup 1, ⟨isoComp i h1iso⟩⟩
    · obtain ⟨i⟩ := iso1' Q zAbGroup 2 0 (by omega)
      exact ⟨CG (dualComplex Q) zAbGroup 0, CG_canon (dualComplex Q) zAbGroup 0, ⟨isoComp i h2iso⟩⟩

end OMA.P439120

theorem OMA.solution : type_of% @OMA.S_mo_439120.main := OMA.P439120.final
