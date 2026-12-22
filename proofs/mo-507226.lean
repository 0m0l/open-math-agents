import OMAStatements.S_mo_507226
import Mathlib

-- Problem: mo-507226
-- Upstream: https://mathoverflow.net/questions/507226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_507226
open OMA.S_mo_507226

lemma az (V : F2Space) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

lemma cancel (V : F2Space) {x y : V.Carrier} (h : V.add x y = V.zero) : x = y := by
  have e := congrArg (V.add x) h
  rwa [← V.add_assoc, V.add_self, V.zero_add, az, eq_comm] at e

lemma basic (C : Multicomplex) :
    (∀ x, totalDiffFun C (totalDiffFun C x) = C.space.zero) ∧
    (∀ x, InKer C.space C.d0 x → InKer C.space C.d0 (C.d1.toFun x)) ∧
    (∀ x, InIm C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun x)) ∧
    (∀ x, InKer C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    let _ : Std.Associative C.space.add := ⟨C.space.add_assoc⟩
    let _ : Std.Commutative C.space.add := ⟨C.space.add_comm⟩
    simp only [totalDiffFun, F2LinearMap.map_add, C.d0_sq, C.d2_sq, C.space.zero_add, az]
    have h := congrArg₂ C.space.add (C.d0_d1 x)
      (congrArg₂ C.space.add (C.d0_d2_d1_sq x) (C.d1_d2 x))
    simp only [C.space.zero_add] at h
    exact Eq.trans (by ac_rfl) h
  · intro x hx
    unfold InKer at *
    rw [cancel _ (C.d0_d1 x), hx, C.d1.map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, cancel _ (C.d0_d1 x)⟩
  · intro x hx
    unfold InKer at hx
    have h := C.d0_d2_d1_sq x
    rw [hx, C.d2.map_zero, az] at h
    exact ⟨_, cancel _ h⟩

def page (V : F2Space) (P R : V.Carrier → Prop) :=
  Quot (fun a b : {x // P x} => R (V.add a.val b.val))

lemma transport {V W : F2Space} (P R : V.Carrier → Prop) (Q S : W.Carrier → Prop)
    (f : F2LinearMap V W) (g : F2LinearMap W V)
    (gf : ∀ x, g.toFun (f.toFun x) = x) (fg : ∀ x, f.toFun (g.toFun x) = x)
    (fp : ∀ x, P x → Q (f.toFun x)) (fr : ∀ x, R x → S (f.toFun x))
    (gq : ∀ x, Q x → P (g.toFun x)) (gs : ∀ x, S x → R (g.toFun x)) :
    TypeBijection (page V P R) (page W Q S) := by
  unfold page
  refine ⟨Quot.map (fun x => ⟨_, fp x.val x.property⟩) ?_,
    Quot.map (fun x => ⟨_, gq x.val x.property⟩) ?_, ?_, ?_⟩
  · intro a b h
    simpa only [f.map_add] using fr _ h
  · intro a b h
    simpa only [g.map_add] using gs _ h
  · refine Quot.ind ?_
    intro x
    exact congrArg (Quot.mk _) (Subtype.ext (gf x.val))
  · refine Quot.ind ?_
    intro x
    exact congrArg (Quot.mk _) (Subtype.ext (fg x.val))

variable {A B : Multicomplex} (F : FilteredMap A B)

lemma ker (x) (hx : InKer A.space A.d0 x) : InKer B.space B.d0 (F.f0.toFun x) := by
  unfold InKer at *
  rw [F.comm0, hx, F.f0.map_zero]

lemma im (x) (hx : InIm A.space A.d0 x) : InIm B.space B.d0 (F.f0.toFun x) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, F.comm0 y⟩

lemma swap (x) (hx : InKer A.space A.d0 x) :
    B.space.add (B.d0.toFun (F.f1.toFun x)) (B.d1.toFun (F.f0.toFun x)) =
      F.f0.toFun (A.d1.toFun x) := by
  unfold InKer at hx
  rw [F.comm1, hx, F.f1.map_zero, az]

lemma cyc (x) (hx : IsE2Cycle A x) : IsE2Cycle B (F.f0.toFun x) := by
  obtain ⟨h, y, hy⟩ := hx
  refine ⟨ker F x h, B.space.add (F.f1.toFun x) (F.f0.toFun y), ?_⟩
  rw [B.d0.map_add, F.comm0, hy, ← swap F x h, ← B.space.add_assoc,
    B.space.add_self, B.space.zero_add]

lemma bd (x) (hx : IsE2Boundary A x) : IsE2Boundary B (F.f0.toFun x) := by
  obtain ⟨u, v, hu, rfl⟩ := hx
  refine ⟨_, B.space.add (F.f0.toFun v) (F.f1.toFun u), ker F u hu, ?_⟩
  rw [B.d0.map_add, B.space.add_assoc, swap F u hu, F.comm0, F.f0.map_add]


def tot : F2LinearMap A.space B.space where
  toFun := filteredTotal F
  map_zero := by simp only [filteredTotal, F2LinearMap.map_zero, B.space.zero_add]
  map_add := by
    let _ : Std.Associative B.space.add := ⟨B.space.add_assoc⟩
    let _ : Std.Commutative B.space.add := ⟨B.space.add_comm⟩
    intro x y
    simp only [filteredTotal, F2LinearMap.map_add]
    ac_rfl

def tz (C : Multicomplex) (x) := totalDiffFun C x = C.space.zero
def tb (C : Multicomplex) (x) := ∃ y, totalDiffFun C y = x

lemma tk (x) (hx : tz A x) : tz B ((tot F).toFun x) := by
  change totalDiffFun B (filteredTotal F x) = _
  unfold tz at hx
  rw [filteredTotal, F.comm_tot, hx]
  exact (tot F).map_zero

lemma ti (x) (hx : tb A x) : tb B ((tot F).toFun x) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, F.comm_tot y⟩

lemma invariance (A B : Multicomplex) (h : FilteredIso A B) :
    TypeBijection (E1Page A) (E1Page B) ∧
    TypeBijection (E2Page A) (E2Page B) ∧
    TypeBijection (EInfPage A) (EInfPage B) := by
  obtain ⟨f, g, gf, fg, tgf, tfg⟩ := h
  exact ⟨transport (InKer A.space A.d0) (InIm A.space A.d0)
    (InKer B.space B.d0) (InIm B.space B.d0) f.f0 g.f0 gf fg
    (ker f) (im f) (ker g) (im g),
    transport (IsE2Cycle A) (IsE2Boundary A) (IsE2Cycle B) (IsE2Boundary B)
      f.f0 g.f0 gf fg (cyc f) (bd f) (cyc g) (bd g),
    transport (tz A) (tb A) (tz B) (tb B) (tot f) (tot g) tgf tfg
      (tk f) (ti f) (tk g) (ti g)⟩

def V : F2Space where
  Carrier := Bool × Bool × Bool × Bool
  zero := (false,false,false,false)
  add x y := (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2 ^^ y.2.2.2)
  add_assoc := by intros; simp only [Bool.xor_assoc]
  add_comm := by intros; simp only [Bool.xor_comm]
  zero_add := by intro x; simp
  add_self := by intro x; simp

def first : F2LinearMap V V where
  toFun x := (false,x.1,false,false)
  map_zero := rfl
  map_add := by intros; rfl

def second (b : Bool) : F2LinearMap V V where
  toFun x := (false,false,false, b && x.2.2.1)
  map_zero := by cases b <;> rfl
  map_add := by cases b <;> intros <;> rfl

def exampleC (b : Bool) : Multicomplex where
  space := V
  d0 := first
  d1 := second b
  d2 := second (!b)
  d0_sq := by intro; rfl
  d0_d1 := by cases b <;> intro <;> rfl
  d0_d2_d1_sq := by cases b <;> intro <;> rfl
  d1_d2 := by cases b <;> intro <;> rfl
  d2_sq := by cases b <;> intro <;> rfl

abbrev X := exampleC true
abbrev Y := exampleC false

lemma same : EInfPage X = EInfPage Y := by
  have e : totalDiffFun X = totalDiffFun Y := by
    funext x
    simp [totalDiffFun, X, Y, exampleC, V, first, second]
  unfold EInfPage
  rw [e]

  rfl

lemma singletonX (a b : E2Page X) : a = b := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      apply Quot.sound
      obtain ⟨⟨p,q,r,s⟩, hp, y, hr⟩ := a
      obtain ⟨⟨i,j,k,l⟩, hi, z, hk⟩ := b
      refine ⟨(false,false,s ^^ l,false), (q ^^ j,false,false,false), rfl, ?_⟩
      simp [InKer, X, exampleC, first, second, V] at hp hr hi hk
      simp [X, exampleC, first, second, V, hp, hi, hr, hk]

def readBit : E2Page Y → Bool := by
  unfold E2Page
  refine Quot.lift (fun x => x.val.2.2.1) ?_
  rintro a b ⟨u,v,_,h⟩
  have e := congrArg (fun x : V.Carrier => x.2.2.1) h
  change false = (a.val.2.2.1 ^^ b.val.2.2.1) at e
  exact by simpa using e.symm

def sample (b : Bool) : E2Page Y :=
  Quot.mk _ ⟨(false,false,b,false), rfl, (false,false,false,false), rfl⟩

lemma distinct : ¬ TypeBijection (E2Page X) (E2Page Y) := by
  rintro ⟨f,g,_,h⟩
  have e := congrArg f (singletonX (g (sample false)) (g (sample true)))
  rw [h,h] at e
  have bad : false = true := congrArg readBit e
  contradiction

lemma reflBij (α : Type) : TypeBijection α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

end OMA.Aux_mo_507226

open OMA.S_mo_507226 OMA.Aux_mo_507226

theorem OMA.solution : type_of% @OMA.S_mo_507226.main := by
  refine ⟨basic, invariance, X, Y, ?_, ?_, reflBij (E1Page X), ?_, distinct,
    fun h => distinct (invariance X Y h).2.1⟩
  · exact ⟨(true,false,false,false), fun h => (by decide : true ≠ false) (congrArg (fun x : V.Carrier => x.2.1) h)⟩
  · exact ⟨(true,false,false,false), fun h => (by decide : true ≠ false) (congrArg (fun x : V.Carrier => x.2.1) h)⟩
  · rw [same]
    exact reflBij _

