import OMAStatements.S_mo_235470
import Mathlib.Algebra.Group.Defs

namespace OMA.MooreK
open OMA.S_mo_235470

@[simp] theorem inv1 {G : Type} [Group G] : (1 : G)⁻¹ = 1 := inv_eq_of_mul_eq_one_right (one_mul 1)

theorem hone {A B : Type} [Group A] [Group B] (f : GroupHom A B) : f.toFun 1 = 1 := by
  have h : f.toFun 1 * f.toFun 1 = f.toFun 1 := by rw [← f.map_mul, one_mul]
  have h2 := congrArg (fun z => (f.toFun 1)⁻¹ * z) h
  simpa only [inv_mul_cancel_left, inv_mul_cancel] using h2

theorem hmul {A B : Type} [Group A] [Group B] (f : GroupHom A B) (x y : A) :
    f.toFun (x * y) = f.toFun x * f.toFun y := f.map_mul x y

theorem hinv {A B : Type} [Group A] [Group B] (f : GroupHom A B) (x : A) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  have h : f.toFun x * f.toFun x⁻¹ = 1 := by rw [← f.map_mul, mul_inv_cancel, hone]
  have h2 := congrArg (fun z => (f.toFun x)⁻¹ * z) h
  simpa only [inv_mul_cancel_left, mul_one] using h2

def hcomp {A B C : Type} [Group A] [Group B] [Group C] (g : GroupHom B C) (f : GroupHom A B) :
    GroupHom A C := ⟨fun x => g.toFun (f.toFun x), fun x y => by rw [f.map_mul, g.map_mul]⟩

structure Cong {Z : Type} [Group Z] (r : Z → Z → Prop) : Prop where
  refl : ∀ x, r x x
  symm : ∀ {x y}, r x y → r y x
  trans : ∀ {x y z}, r x y → r y z → r x z
  mul : ∀ {x y u v}, r x y → r u v → r (x * u) (y * v)
  inv : ∀ {x y}, r x y → r x⁻¹ y⁻¹

theorem Cong.of {Z : Type} [Group Z] {r : Z → Z → Prop} (N : Z → Prop) (h1 : N 1)
    (hm : ∀ x y, N x → N y → N (x * y)) (hi : ∀ x, N x → N x⁻¹)
    (hc : ∀ z x, N x → N (z * x * z⁻¹)) (hr : ∀ x y, r x y ↔ N (x⁻¹ * y)) : Cong r where
  refl x := by rw [hr, inv_mul_cancel]; exact h1
  symm {x y} h := by
    rw [hr] at h ⊢
    have := hi _ h
    rwa [mul_inv_rev, inv_inv] at this
  trans {x y z} h k := by
    rw [hr] at h k ⊢
    have := hm _ _ h k
    rwa [mul_assoc, mul_inv_cancel_left] at this
  mul {x y u v} h k := by
    rw [hr] at h k ⊢
    have := hm _ _ (hc u⁻¹ _ h) k
    have e : u⁻¹ * (x⁻¹ * y) * u⁻¹⁻¹ * (u⁻¹ * v) = (x * u)⁻¹ * (y * v) := by simp [mul_assoc]
    rwa [e] at this
  inv {x y} h := by
    rw [hr] at h ⊢
    have := hc x _ (hi _ h)
    have e : x * (x⁻¹ * y)⁻¹ * x⁻¹ = x⁻¹⁻¹ * y⁻¹ := by simp [mul_assoc]
    rwa [e] at this

theorem Cong.exact {Z : Type} [Group Z] {r : Z → Z → Prop} (c : Cong r) {x y : Z}
    (h : Quot.mk r x = Quot.mk r y) : r x y :=
  @Quotient.exact Z ⟨r, ⟨c.refl, c.symm, c.trans⟩⟩ x y h

def Cong.op {Z : Type} [Group Z] {r : Z → Z → Prop} (c : Cong r) (p q : Quot r) : Quot r :=
  Quot.lift (fun x => Quot.lift (fun y => Quot.mk r (x * y))
      (fun _ _ h => Quot.sound (c.mul (c.refl x) h)))
    (fun a b h => funext fun q => by
      obtain ⟨y⟩ := q
      exact Quot.sound (c.mul h (c.refl y))) p q

abbrev Cong.grp {Z : Type} [Group Z] {r : Z → Z → Prop} (c : Cong r) : Group (Quot r) where
  mul := c.op
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨d⟩
    exact congrArg (Quot.mk r) (mul_assoc a b d)
  one := Quot.mk r 1
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk r) (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk r) (mul_one a)
  inv := Quot.lift (fun x => Quot.mk r x⁻¹) (fun _ _ h => Quot.sound (c.inv h))
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk r) (inv_mul_cancel a)

def Cong.map {Z W : Type} [Group Z] [Group W] {r : Z → Z → Prop} {t : W → W → Prop}
    (c : Cong r) (k : Cong t) (f : GroupHom Z W)
    (h : ∀ x y, r x y → t (f.toFun x) (f.toFun y)) :
    @GroupHom (Quot r) (Quot t) c.grp k.grp :=
  @GroupHom.mk _ _ c.grp k.grp
    (Quot.lift (fun x => Quot.mk t (f.toFun x)) (fun x y e => Quot.sound (h x y e))) (by
      rintro ⟨a⟩ ⟨b⟩
      exact congrArg (Quot.mk t) (f.map_mul a b))

section faces
variable (S : SimplicialGroup)

theorem ds10 (n) (h h') (x : S.G n) : (S.d n 1 h).toFun ((S.s n 0 h').toFun x) = x :=
  S.d_s_succ n 0 h' x
theorem ds21 (n) (h h') (x : S.G n) : (S.d n 2 h).toFun ((S.s n 1 h').toFun x) = x :=
  S.d_s_succ n 1 h' x
theorem ds32 (n) (h h') (x : S.G n) : (S.d n 3 h).toFun ((S.s n 2 h').toFun x) = x :=
  S.d_s_succ n 2 h' x
theorem ds01 (m) (h h') (x : S.G (m + 1)) : (S.d (m + 1) 0 h).toFun ((S.s (m + 1) 1 h').toFun x) =
    (S.s m 0 (by omega)).toFun ((S.d m 0 (by omega)).toFun x) :=
  S.d_s_lt m 0 1 (by omega) h' (by omega) x
theorem ds02 (m) (h h') (x : S.G (m + 1)) : (S.d (m + 1) 0 h).toFun ((S.s (m + 1) 2 h').toFun x) =
    (S.s m 1 (by omega)).toFun ((S.d m 0 (by omega)).toFun x) :=
  S.d_s_lt m 0 2 (by omega) h' (by omega) x

variable {S} {m : Nat} {x : S.G (m + 1)} (hx : mooreMem S (m + 1) x)
include hx
theorem md (i) (h : i + 1 ≤ m + 1) : (S.d m (i + 1) h).toFun x = 1 := hx i (by omega)
theorem ds20 (i) (h h') : (S.d (m + 1) (i + 2) h).toFun ((S.s (m + 1) 0 h').toFun x) = 1 :=
  (S.d_s_gt m (i + 2) 0 h h' (by omega) x).trans
    ((congrArg _ (md hx i (by omega))).trans (hone _))
theorem ds31 (i) (h h') : (S.d (m + 1) (i + 3) h).toFun ((S.s (m + 1) 1 h').toFun x) = 1 :=
  (S.d_s_gt m (i + 3) 1 h h' (by omega) x).trans
    ((congrArg _ (md hx (i + 1) (by omega))).trans (hone _))
theorem ds42 (i) (h h') : (S.d (m + 1) (i + 4) h).toFun ((S.s (m + 1) 2 h').toFun x) = 1 :=
  (S.d_s_gt m (i + 4) 2 h h' (by omega) x).trans
    ((congrArg _ (md hx (i + 2) (by omega))).trans (hone _))
theorem ds12 (h h') : (S.d (m + 1) 1 h).toFun ((S.s (m + 1) 2 h').toFun x) = 1 :=
  (S.d_s_lt m 1 2 (by omega) h' (by omega) x).trans
    ((congrArg _ (md hx 0 (by omega))).trans (hone _))
omit hx in
theorem dd0 {k : Nat} {x : S.G (k + 2)} (hx : mooreMem S (k + 2) x) (i) (h h') :
    (S.d k i h).toFun ((S.d (k + 1) 0 h').toFun x) = 1 :=
  (S.d_d k 0 (i + 1) (by omega) (by omega) (by omega) x).symm.trans
    ((congrArg _ (md hx i (by omega))).trans (hone _))
end faces

section moore
variable (S : SimplicialGroup)

abbrev mooreP (n : Nat) : SubgroupP (S.G n) where
  mem := mooreMem S n
  one_mem := by
    cases n with
    | zero => trivial
    | succ k => exact fun i hi => hone _
  mul_mem {x y} hx hy := by
    cases n with
    | zero => trivial
    | succ k => exact fun i hi => by rw [hmul, hx i hi, hy i hi, one_mul]
  inv_mem {x} hx := by
    cases n with
    | zero => trivial
    | succ k => exact fun i hi => by rw [hinv, hx i hi, inv1]

abbrev cycP (n : Nat) : SubgroupP (S.G n) where
  mem := mooreCycleMem S n
  one_mem := by
    cases n with
    | zero => trivial
    | succ k => exact ⟨(mooreP S (k + 1)).one_mem, hone _⟩
  mul_mem {x y} hx hy := by
    cases n with
    | zero => trivial
    | succ k => exact ⟨(mooreP S (k + 1)).mul_mem hx.1 hy.1, by
        rw [hmul, hx.2, hy.2, one_mul]⟩
  inv_mem {x} hx := by
    cases n with
    | zero => trivial
    | succ k => exact ⟨(mooreP S (k + 1)).inv_mem hx.1, by rw [hinv, hx.2, inv1]⟩

variable {S}

theorem cyc_moore {n : Nat} {x : S.G n} (h : mooreCycleMem S n x) : mooreMem S n x := by
  cases n with
  | zero => trivial
  | succ k => exact h.1

theorem bd_one (n) : mooreBoundaryMem S n 1 := ⟨1, (mooreP S (n + 1)).one_mem, hone _⟩

theorem bd_mul {n} {x y : S.G n} : mooreBoundaryMem S n x → mooreBoundaryMem S n y →
    mooreBoundaryMem S n (x * y) := by
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨a * b, (mooreP S (n + 1)).mul_mem ha hb, hmul _ _ _⟩

theorem bd_inv {n} {x : S.G n} : mooreBoundaryMem S n x → mooreBoundaryMem S n x⁻¹ := by
  rintro ⟨a, ha, rfl⟩
  exact ⟨a⁻¹, (mooreP S (n + 1)).inv_mem ha, hinv _ _⟩

theorem bd_conj {n} (z : S.G n) {x : S.G n} : mooreBoundaryMem S n x →
    mooreBoundaryMem S n (z * x * z⁻¹) := by
  rintro ⟨a, ha, rfl⟩
  refine ⟨(S.s n 0 (by omega)).toFun z * a * ((S.s n 0 (by omega)).toFun z)⁻¹, ?_, ?_⟩
  · intro i hi
    rw [hmul, hmul, hinv, ha i hi]
    simp
  · rw [hmul, hmul, hinv, S.d_s_eq n 0]

theorem bd_cyc {n} {x : S.G n} : mooreBoundaryMem S n x → mooreCycleMem S n x := by
  rintro ⟨a, ha, rfl⟩
  cases n with
  | zero => trivial
  | succ k => exact ⟨fun i hi => dd0 ha (i + 1) _ _, dd0 ha 0 _ _⟩

theorem comm0 {m : Nat} {x y : S.G (m + 1)} (hx : mooreCycleMem S (m + 1) x)
    (hy : mooreCycleMem S (m + 1) y) : mooreBoundaryMem S (m + 1) (x * y * x⁻¹ * y⁻¹) := by
  let X := (S.s (m + 1) 0 (by omega)).toFun x
  let Y := (S.s (m + 1) 0 (by omega)).toFun y * ((S.s (m + 1) 1 (by omega)).toFun y)⁻¹
  refine ⟨X * Y * X⁻¹ * Y⁻¹, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, hi =>
      show (S.d (m + 1) 1 _).toFun _ = 1
      simp only [X, Y, hmul, hinv, ds10, S.d_s_eq (m + 1) 1]
      simp
    | 1, hi =>
      show (S.d (m + 1) 2 _).toFun _ = 1
      simp only [X, Y, hmul, hinv, ds20 hx.1 0, ds20 hy.1 0, ds21]
      simp
    | i + 2, hi =>
      show (S.d (m + 1) (i + 3) _).toFun _ = 1
      simp only [X, Y, hmul, hinv, ds20 hx.1 (i + 1), ds20 hy.1 (i + 1), ds31 hy.1 i]
      simp
  · simp only [X, Y, hmul, hinv, S.d_s_eq (m + 1) 0, ds01, hy.2, hone]
    simp [mul_assoc]

variable (S)

abbrev cycG (n : Nat) : Group {a : S.G n // mooreCycleMem S n a} := subgroupGroup (cycP S n)

theorem piC (n : Nat) : @Cong _ (cycG S n) (piRel S n) :=
  @Cong.of _ (cycG S n) _ (fun z => mooreBoundaryMem S n z.1) (bd_one n) (fun _ _ => bd_mul)
    (fun _ => bd_inv) (fun z _ => bd_conj z.1) (fun _ _ => Iff.rfl)

abbrev piG (n : Nat) : Group (PiType S n) := @Cong.grp _ (cycG S n) _ (piC S n)

end moore

section rel
variable {S : SimplicialGroup} {H : SimplicialSubgroup S}

theorem rb_conj {n} {z x : S.G (n + 1)} (hz : relCycleMem S H n z) :
    relBoundaryMem S H n x → relBoundaryMem S H n (z * x * z⁻¹) := by
  rintro ⟨b, h, hb, hh, hH, rfl⟩
  let t := (S.s n 0 (by omega)).toFun ((S.d n 0 (by omega)).toFun z)
  have ht : (H.sub (n + 1)).mem t := H.s_closed _ _ _ _ hz.2
  refine ⟨z * b * z⁻¹ * (z * h * z⁻¹ * (t * h⁻¹ * t⁻¹)), t * h * t⁻¹, bd_mul (bd_conj z hb) ?_,
    fun i hi => ?_, (H.sub _).mul_mem ((H.sub _).mul_mem ht hH) ((H.sub _).inv_mem ht), by simp [mul_assoc]⟩
  · let A := (S.s (n + 1) 0 (by omega)).toFun z
    let B := (S.s (n + 1) 0 (by omega)).toFun h
    let C := (S.s (n + 1) 1 (by omega)).toFun z
    refine ⟨A * B * A⁻¹ * (C * B⁻¹ * C⁻¹), fun i hi => ?_, ?_⟩
    · match i, hi with
      | 0, hi =>
        show (S.d (n + 1) 1 _).toFun _ = 1
        simp only [A, B, C, hmul, hinv, ds10, S.d_s_eq (n + 1) 1]
        simp [mul_assoc]
      | i + 1, hi =>
        show (S.d (n + 1) (i + 2) _).toFun _ = 1
        simp only [A, B, C, hmul, hinv, ds20 hh i]
        simp
    · simp only [A, B, C, t, hmul, hinv, S.d_s_eq (n + 1) 0, ds01]
  · rw [hmul, hmul, hh i hi, hinv]
    simp

theorem rb_one (n) : relBoundaryMem S H n 1 :=
  ⟨1, 1, bd_one _, (mooreP S (n + 1)).one_mem, (H.sub _).one_mem, (one_mul 1).symm⟩

theorem rb_mul {n} {x y : S.G (n + 1)} : relBoundaryMem S H n x → relBoundaryMem S H n y →
    relBoundaryMem S H n (x * y) := by
  rintro ⟨b, h, hb, hh, hH, rfl⟩ ⟨b', h', hb', hh', hH', rfl⟩
  exact ⟨b * (h * b' * h⁻¹), h * h', bd_mul hb (bd_conj h hb'), (mooreP S (n + 1)).mul_mem hh hh',
    (H.sub _).mul_mem hH hH', by simp [mul_assoc]⟩

theorem rb_inv {n} {x : S.G (n + 1)} : relBoundaryMem S H n x → relBoundaryMem S H n x⁻¹ := by
  rintro ⟨b, h, hb, hh, hH, rfl⟩
  exact ⟨h⁻¹ * b⁻¹ * h⁻¹⁻¹, h⁻¹, bd_conj h⁻¹ (bd_inv hb), (mooreP S (n + 1)).inv_mem hh,
    (H.sub _).inv_mem hH, by simp [mul_assoc]⟩

theorem comm1 {k : Nat} {x y : S.G (k + 2)} (hx : relCycleMem S H (k + 1) x)
    (hy : relCycleMem S H (k + 1) y) : relBoundaryMem S H (k + 1) (x * y * x⁻¹ * y⁻¹) := by
  let a := (S.d (k + 1) 0 (by omega)).toFun x
  let b := (S.d (k + 1) 0 (by omega)).toFun y
  let A := (S.s (k + 1) 0 (by omega)).toFun a
  let B := (S.s (k + 1) 0 (by omega)).toFun b * ((S.s (k + 1) 1 (by omega)).toFun b)⁻¹
  let c := A * B * A⁻¹ * B⁻¹
  have hA : (H.sub _).mem A := H.s_closed _ _ _ _ hx.2
  have hB : (H.sub _).mem B := (H.sub _).mul_mem (H.s_closed _ _ _ _ hy.2)
    ((H.sub _).inv_mem (H.s_closed _ _ _ _ hy.2))
  have ha : mooreMem S (k + 1) a := fun i hi => dd0 hx.1 _ _ _
  have hb : mooreMem S (k + 1) b := fun i hi => dd0 hy.1 _ _ _
  refine ⟨x * y * x⁻¹ * y⁻¹ * c⁻¹, c, ?_, fun i hi => ?_, (H.sub _).mul_mem ((H.sub _).mul_mem
    ((H.sub _).mul_mem hA hB) ((H.sub _).inv_mem hA)) ((H.sub _).inv_mem hB), by simp [mul_assoc]⟩
  · let P := (S.s (k + 2) 0 (by omega)).toFun x
    let Q := (S.s (k + 2) 0 (by omega)).toFun y
    let U := (S.s (k + 2) 1 (by omega)).toFun x
    let V := (S.s (k + 2) 1 (by omega)).toFun y * ((S.s (k + 2) 2 (by omega)).toFun y)⁻¹
    refine ⟨P * Q * P⁻¹ * Q⁻¹ * (U * V * U⁻¹ * V⁻¹)⁻¹, fun i hi => ?_, ?_⟩
    · match i, hi with
      | 0, hi =>
        show (S.d (k + 2) 1 _).toFun _ = 1
        simp only [P, Q, U, V, hmul, hinv, ds10, S.d_s_eq (k + 2) 1, ds12 hy.1]
        simp [mul_assoc]
      | 1, hi =>
        show (S.d (k + 2) 2 _).toFun _ = 1
        simp only [P, Q, U, V, hmul, hinv, ds20 hx.1 0, ds20 hy.1 0, ds21,
          S.d_s_eq (k + 2) 2]
        simp
      | 2, hi =>
        show (S.d (k + 2) 3 _).toFun _ = 1
        simp only [P, Q, U, V, hmul, hinv, ds20 hx.1 1, ds20 hy.1 1, ds31 hx.1 0,
          ds31 hy.1 0, ds32]
        simp
      | i + 3, hi =>
        show (S.d (k + 2) (i + 4) _).toFun _ = 1
        simp only [P, Q, U, V, hmul, hinv, ds20 hx.1 (i + 2), ds20 hy.1 (i + 2),
          ds31 hx.1 (i + 1), ds31 hy.1 (i + 1), ds42 hy.1 i]
        simp
    · simp only [P, Q, U, V, c, A, B, a, b, hmul, hinv, S.d_s_eq (k + 2) 0, ds01, ds02]
  · match i, hi with
    | 0, hi =>
      show (S.d (k + 1) 1 _).toFun _ = 1
      simp only [c, A, B, hmul, hinv, ds10, S.d_s_eq (k + 1) 1]
      simp
    | 1, hi =>
      show (S.d (k + 1) 2 _).toFun _ = 1
      simp only [c, A, B, hmul, hinv, ds20 ha 0, ds20 hb 0, ds21]
      simp
    | i + 2, hi =>
      show (S.d (k + 1) (i + 3) _).toFun _ = 1
      simp only [c, A, B, hmul, hinv, ds20 ha (i + 1), ds20 hb (i + 1), ds31 hb i]
      simp

variable (S H)

abbrev relP (n : Nat) : SubgroupP (S.G (n + 1)) where
  mem := relCycleMem S H n
  one_mem := ⟨(mooreP S (n + 1)).one_mem, by rw [hone]; exact (H.sub n).one_mem⟩
  mul_mem hx hy := ⟨(mooreP S (n + 1)).mul_mem hx.1 hy.1, by
    rw [hmul]; exact (H.sub n).mul_mem hx.2 hy.2⟩
  inv_mem hx := ⟨(mooreP S (n + 1)).inv_mem hx.1, by rw [hinv]; exact (H.sub n).inv_mem hx.2⟩

abbrev relZ (n : Nat) : Group {a : S.G (n + 1) // relCycleMem S H n a} :=
  subgroupGroup (relP S H n)

theorem relC (n : Nat) : @Cong _ (relZ S H n) (piRelPairRel S H n) :=
  @Cong.of _ (relZ S H n) _ (fun z => relBoundaryMem S H n z.1) (rb_one n) (fun _ _ => rb_mul)
    (fun _ => rb_inv) (fun z _ => rb_conj z.2) (fun _ _ => Iff.rfl)

abbrev relG (n : Nat) : Group (PiRelType S H n) := @Cong.grp _ (relZ S H n) _ (relC S H n)
end rel

section les
variable (S : SimplicialGroup) (H : SimplicialSubgroup S)

theorem sub_moore {n : Nat} {x : (subSimplicialGroup S H).G n} :
    mooreMem (subSimplicialGroup S H) n x ↔ mooreMem S n x.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k => exact ⟨fun h i hi => congrArg Subtype.val (h i hi), fun h i hi => Subtype.ext (h i hi)⟩

theorem sub_cyc {n : Nat} {x : (subSimplicialGroup S H).G n} :
    mooreCycleMem (subSimplicialGroup S H) n x ↔ mooreCycleMem S n x.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k => exact ⟨fun h => ⟨(sub_moore S H).1 h.1, congrArg Subtype.val h.2⟩,
      fun h => ⟨(sub_moore S H).2 h.1, Subtype.ext h.2⟩⟩

theorem d_cyc {n : Nat} {x : S.G (n + 1)} (h : relCycleMem S H n x) :
    mooreCycleMem (subSimplicialGroup S H) n ⟨(S.d n 0 (by omega)).toFun x, h.2⟩ := by
  refine (sub_cyc S H).2 ?_
  cases n with
  | zero => trivial
  | succ k => exact ⟨fun i hi => dd0 h.1 (i + 1) _ _, dd0 h.1 0 _ _⟩

abbrev iM (n : Nat) : @GroupHom (PiType (subSimplicialGroup S H) n) (PiType S n)
    (piG (subSimplicialGroup S H) n) (piG S n) :=
  @Cong.map _ _ (cycG (subSimplicialGroup S H) n) (cycG S n) _ _ (piC _ n) (piC S n)
    (@GroupHom.mk _ _ (cycG (subSimplicialGroup S H) n) (cycG S n)
      (fun x => ⟨x.1.1, (sub_cyc S H).1 x.2⟩) (fun _ _ => rfl)) (by
        rintro x y ⟨w, hw, e⟩
        exact ⟨w.1, (sub_moore S H).1 hw, congrArg Subtype.val e⟩)

abbrev jM (n : Nat) : @GroupHom (PiType S (n + 1)) (PiRelType S H n)
    (piG S (n + 1)) (relG S H n) :=
  @Cong.map _ _ (cycG S (n + 1)) (relZ S H n) _ _ (piC S (n + 1)) (relC S H n)
    (@GroupHom.mk _ _ (cycG S (n + 1)) (relZ S H n)
      (fun x => ⟨x.1, x.2.1, by rw [x.2.2]; exact (H.sub n).one_mem⟩) (fun _ _ => rfl))
    (fun x y h => ⟨x.1⁻¹ * y.1, 1, h, (mooreP S (n + 1)).one_mem, (H.sub _).one_mem,
      (mul_one _).symm⟩)

abbrev dM (n : Nat) : @GroupHom (PiRelType S H n) (PiType (subSimplicialGroup S H) n)
    (relG S H n) (piG (subSimplicialGroup S H) n) :=
  @Cong.map _ _ (relZ S H n) (cycG (subSimplicialGroup S H) n) _ _ (relC S H n) (piC _ n)
    (@GroupHom.mk _ _ (relZ S H n) (cycG (subSimplicialGroup S H) n)
      (fun x => ⟨_, d_cyc S H x.2⟩)
      (fun x y => Subtype.ext (Subtype.ext ((S.d n 0 _).map_mul x.1 y.1)))) (by
        rintro x y ⟨_, h, ⟨w, hw, rfl⟩, hh, hH, e⟩
        refine ⟨⟨h, hH⟩, (sub_moore S H).2 hh, Subtype.ext ?_⟩
        show (S.d n 0 _).toFun h = ((S.d n 0 _).toFun x.1)⁻¹ * (S.d n 0 _).toFun y.1
        rw [← hinv, ← hmul, e, hmul, dd0 hw 0, one_mul])

end les

def abRel (G : Type) [Group G] (x y : G) : Prop :=
  ∀ (C : Type) [Group C], (∀ a b : C, a * b = b * a) → ∀ f : GroupHom G C, f.toFun x = f.toFun y

theorem abC (G : Type) [Group G] : Cong (abRel G) where
  refl _ _ _ _ _ := rfl
  symm h C _ hC f := (h C hC f).symm
  trans h k C _ hC f := (h C hC f).trans (k C hC f)
  mul h k C _ hC f := by rw [f.map_mul, f.map_mul, h C hC f, k C hC f]
  inv h C _ hC f := by rw [hinv, hinv, h C hC f]

def abM {G K : Type} [Group G] [Group K] (f : GroupHom G K) :
    @GroupHom (Quot (abRel G)) (Quot (abRel K)) (abC G).grp (abC K).grp :=
  (abC G).map (abC K) f (fun _ _ h C _ hC g => h C hC (hcomp g f))

def Ab (S : SimplicialGroup) : SimplicialGroup where
  G n := Quot (abRel (S.G n))
  grp n := (abC (S.G n)).grp
  d n i hi := abM (S.d n i hi)
  s n i hi := abM (S.s n i hi)
  d_d := by
    rintro n i j hi hj hij ⟨x⟩
    exact congrArg (Quot.mk _) (S.d_d n i j hi hj hij x)
  s_s := by
    rintro n i j hi hj hij ⟨x⟩
    exact congrArg (Quot.mk _) (S.s_s n i j hi hj hij x)
  d_s_lt := by
    rintro n i j hi hj hij ⟨x⟩
    exact congrArg (Quot.mk _) (S.d_s_lt n i j hi hj hij x)
  d_s_eq := by
    rintro n j hj ⟨x⟩
    exact congrArg (Quot.mk _) (S.d_s_eq n j hj x)
  d_s_succ := by
    rintro n j hj ⟨x⟩
    exact congrArg (Quot.mk _) (S.d_s_succ n j hj x)
  d_s_gt := by
    rintro n i j hi hj hij ⟨x⟩
    exact congrArg (Quot.mk _) (S.d_s_gt n i j hi hj hij x)

theorem partC1 (S : SimplicialGroup) :
    ∃ (A : SimplicialGroup) (q : SimplicialHom S A), IsAbelianization S A q := by
  refine ⟨Ab S, ⟨fun n => @GroupHom.mk _ _ _ ((abC (S.G n)).grp) (Quot.mk _) (fun _ _ => rfl),
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, ?_⟩
  · rintro n ⟨x⟩ ⟨y⟩
    refine Quot.sound fun C _ hC f => ?_
    rw [f.map_mul, f.map_mul, hC]
  · intro C hC f
    refine ⟨⟨⟨fun n => @GroupHom.mk _ _ ((abC (S.G n)).grp) _
      (Quot.lift (f.level n).toFun (fun x y h => h _ (hC n) (f.level n))) ?_, ?_, ?_⟩,
      fun _ _ => rfl⟩, ?_⟩
    · rintro ⟨x⟩ ⟨y⟩
      exact (f.level n).map_mul x y
    · rintro n i hi ⟨x⟩
      exact f.comm_d n i hi x
    · rintro n i hi ⟨x⟩
      exact f.comm_s n i hi x
    · rintro g₁ g₂ h n ⟨y⟩
      exact h n y

section homology
variable {A : SimplicialGroup} (B : SimplicialSubgroup A) (hA : IsSimplicialAbelian A)
include hA

abbrev mooreG (S : SimplicialGroup) (n : Nat) : Group {a : S.G n // mooreMem S n a} :=
  subgroupGroup (mooreP S n)

theorem chC (n : Nat) : @Cong _ (mooreG A n) (relChainRel A B n) :=
  @Cong.of _ (mooreG A n) _ (fun z => (B.sub n).mem z.1) (B.sub n).one_mem
    (fun _ _ => (B.sub n).mul_mem) (fun _ => (B.sub n).inv_mem)
    (fun z x h => by
      show (B.sub n).mem (z.1 * x.1 * z.1⁻¹)
      rw [hA n z.1 x.1, mul_assoc, mul_inv_cancel, mul_one]
      exact h) (fun _ _ => Iff.rfl)

abbrev chG (n : Nat) : Group (RelMooreChain A B n) :=
  @Cong.grp _ (mooreG A n) _ (chC B hA n)

omit hA in
theorem moore_d {n : Nat} {x : A.G (n + 1)} (h : mooreMem A (n + 1) x) :
    mooreMem A n ((A.d n 0 (by omega)).toFun x) := by
  cases n with
  | zero => trivial
  | succ k => exact fun i hi => dd0 h (i + 1) _ _

abbrev chM (n : Nat) : @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n)
    (chG B hA (n + 1)) (chG B hA n) :=
  @Cong.map _ _ (mooreG A (n + 1)) (mooreG A n) _ _ (chC B hA (n + 1)) (chC B hA n)
    (@GroupHom.mk _ _ (mooreG A (n + 1)) (mooreG A n) (fun x => ⟨_, moore_d x.2⟩)
      (fun x y => Subtype.ext ((A.d n 0 _).map_mul x.1 y.1))) (by
        intro x y h
        show (B.sub n).mem (((A.d n 0 _).toFun x.1)⁻¹ * (A.d n 0 _).toFun y.1)
        rw [← hinv, ← hmul]
        exact B.d_closed _ _ _ _ h)

abbrev chF (n : Nat) (c : RelMooreChain A B (n + 1)) : RelMooreChain A B n :=
  @GroupHom.toFun _ _ (chG B hA (n + 1)) (chG B hA n) (chM B hA n) c

theorem ch_cyc {n : Nat} {x : {a : A.G (n + 1) // mooreMem A (n + 1) a}} :
    chF B hA n (Quot.mk _ x) = (chG B hA n).one ↔ relCycleMem A B n x.1 := by
  constructor
  · intro e
    refine ⟨x.2, ?_⟩
    have h0 := @Cong.exact _ (mooreG A n) _ (chC B hA n) _ _ e.symm
    have h : (B.sub n).mem (1⁻¹ * (A.d n 0 (by omega)).toFun x.1) := h0
    rwa [inv1, one_mul] at h
  · intro h
    refine (Quot.sound ?_).symm
    show (B.sub n).mem (1⁻¹ * (A.d n 0 _).toFun x.1)
    rw [inv1, one_mul]
    exact h.2

end homology

section hurewicz
variable {S A : SimplicialGroup} (q : SimplicialHom S A) (H : SimplicialSubgroup S)

theorem q_moore {n : Nat} {x : S.G n} (h : mooreMem S n x) : mooreMem A n ((q.level n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k => exact fun i hi => by rw [← q.comm_d, h i hi, hone]

theorem q_cyc {n : Nat} {x : S.G n} (h : mooreCycleMem S n x) :
    mooreCycleMem A n ((q.level n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨q_moore q h.1, by rw [← q.comm_d, h.2, hone]⟩

theorem q_rel {n : Nat} {x : S.G (n + 1)} (h : relCycleMem S H n x) :
    relCycleMem A (imageSubgroup q H) n ((q.level (n + 1)).toFun x) :=
  ⟨q_moore q h.1, _, h.2, q.comm_d _ _ _ _⟩

theorem q_bd {n : Nat} {x : S.G n} : mooreBoundaryMem S n x →
    mooreBoundaryMem A n ((q.level n).toFun x) := by
  rintro ⟨w, hw, rfl⟩
  exact ⟨_, q_moore q hw, (q.comm_d _ _ _ _).symm⟩

theorem q_iv {n : Nat} (x y : S.G n) : (q.level n).toFun (x⁻¹ * y) =
    ((q.level n).toFun x)⁻¹ * (q.level n).toFun y := by rw [hmul, hinv]

abbrev qA (n : Nat) : @GroupHom (PiType S n) (PiType A n) (piG S n) (piG A n) :=
  @Cong.map _ _ (cycG S n) (cycG A n) _ _ (piC S n) (piC A n)
    (@GroupHom.mk _ _ (cycG S n) (cycG A n) (fun x => ⟨_, q_cyc q x.2⟩)
      (fun x y => Subtype.ext ((q.level n).map_mul x.1 y.1))) (fun x y h => by
        have := q_bd q h
        rwa [q_iv] at this)

abbrev qR (n : Nat) : @GroupHom (PiRelType S H n) (PiRelType A (imageSubgroup q H) n)
    (relG S H n) (relG A (imageSubgroup q H) n) :=
  @Cong.map _ _ (relZ S H n) (relZ A (imageSubgroup q H) n) _ _ (relC S H n) (relC A _ n)
    (@GroupHom.mk _ _ (relZ S H n) (relZ A (imageSubgroup q H) n) (fun x => ⟨_, q_rel q H x.2⟩)
      (fun x y => Subtype.ext ((q.level (n + 1)).map_mul x.1 y.1))) (by
        rintro x y ⟨b, h, hb, hh, hH, e⟩
        have e' := congrArg (q.level (n + 1)).toFun e
        rw [q_iv, hmul] at e'
        exact ⟨_, _, q_bd q hb, q_moore q hh, ⟨h, hH, rfl⟩, e'⟩)

def qS : SimplicialHom (subSimplicialGroup S H) (subSimplicialGroup A (imageSubgroup q H)) where
  level n := @GroupHom.mk _ _ (subgroupGroup _) (subgroupGroup _)
    (fun x => ⟨(q.level n).toFun x.1, x.1, x.2, rfl⟩)
    (fun x y => Subtype.ext ((q.level n).map_mul x.1 y.1))
  comm_d n i hi x := Subtype.ext (q.comm_d n i hi x.1)
  comm_s n i hi x := Subtype.ext (q.comm_s n i hi x.1)

omit q in
theorem d_iter (n : Nat) (i : Nat) (hi : i ≤ n + 1) (g : S.G 0) :
    (S.d n i hi).toFun (iterS0 S (n + 1) g) = iterS0 S n g := by
  induction n generalizing i with
  | zero =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact S.d_s_eq 0 0 _ g
    · exact ds10 S 0 _ _ g
  | succ k ih =>
    match i, hi with
    | 0, hi => exact S.d_s_eq (k + 1) 0 _ _
    | 1, hi => exact ds10 S (k + 1) _ _ _
    | i + 2, hi =>
      exact (S.d_s_gt k (i + 2) 0 hi (by omega) (by omega) _).trans
        (congrArg _ (ih (i + 1) (by omega)))

omit q in
theorem iter_mem {g : S.G 0} (hg : (H.sub 0).mem g) (n : Nat) : (H.sub n).mem (iterS0 S n g) := by
  induction n with
  | zero => exact hg
  | succ k ih => exact H.s_closed _ _ _ _ ih

omit q in
theorem conj_rel {n : Nat} {g : S.G 0} (hg : (H.sub 0).mem g) {x : S.G (n + 1)}
    (h : relCycleMem S H n x) :
    relCycleMem S H n (iterS0 S (n + 1) g * x * (iterS0 S (n + 1) g)⁻¹) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hmul, hmul, hinv, h.1 i hi]
    simp
  · rw [hmul, hmul, hinv, d_iter]
    exact (H.sub n).mul_mem ((H.sub n).mul_mem (iter_mem H hg n) h.2)
      ((H.sub n).inv_mem (iter_mem H hg n))

end hurewicz

inductive Tm (X : Type) : Type
  | one : Tm X
  | gen : X → Tm X
  | mul : Tm X → Tm X → Tm X
  | inv : Tm X → Tm X

def Tm.ev {X K : Type} [Group K] (f : X → K) : Tm X → K
  | .one => 1
  | .gen x => f x
  | .mul a b => a.ev f * b.ev f
  | .inv a => (a.ev f)⁻¹

def TmRel {X : Type} (P : X → Prop) (a b : Tm X) : Prop :=
  ∀ (K : Type) [Group K] (f : X → K), (∀ x, P x → f x = 1) → a.ev f = b.ev f

def FG {X : Type} (P : X → Prop) : Type := Quot (TmRel P)

def FG.op {X : Type} {P : X → Prop} (p q : FG P) : FG P :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk (TmRel P) (a.mul b))
      (fun _ _ h => Quot.sound fun K _ f hf => congrArg (a.ev f * ·) (h K f hf)))
    (fun a b h => funext fun q => by
      obtain ⟨y⟩ := q
      exact Quot.sound fun K _ f hf => congrArg (· * y.ev f) (h K f hf)) p q

instance {X : Type} (P : X → Prop) : Group (FG P) where
  mul := FG.op
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quot.sound fun K _ f _ => mul_assoc (a.ev f) (b.ev f) (c.ev f)
  one := Quot.mk _ .one
  one_mul := by
    rintro ⟨a⟩
    exact Quot.sound fun K _ f _ => one_mul (a.ev f)
  mul_one := by
    rintro ⟨a⟩
    exact Quot.sound fun K _ f _ => mul_one (a.ev f)
  inv := Quot.lift (fun a => Quot.mk _ a.inv)
    (fun _ _ h => Quot.sound fun K _ f hf => congrArg (fun z => z⁻¹) (h K f hf))
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact Quot.sound fun K _ f _ => inv_mul_cancel (a.ev f)

section fg
variable {X : Type} {P : X → Prop} {K : Type} [Group K]

def FG.of (P : X → Prop) (x : X) : FG P := Quot.mk _ (.gen x)

theorem FG.of_one {x : X} (h : P x) : FG.of P x = 1 := Quot.sound fun _ _ _ hf => hf x h

def FG.lift (f : X → K) (hf : ∀ x, P x → f x = 1) : GroupHom (FG P) K where
  toFun := Quot.lift (fun a => a.ev f) (fun _ _ h => h K f hf)
  map_mul := by
    rintro ⟨a⟩ ⟨b⟩
    rfl

theorem FG.ext (u v : GroupHom (FG P) K) (h : ∀ x, u.toFun (FG.of P x) = v.toFun (FG.of P x))
    (g : FG P) : u.toFun g = v.toFun g := by
  obtain ⟨a⟩ := g
  induction a with
  | one => exact (hone u).trans (hone v).symm
  | gen x => exact h x
  | mul a b ha hb =>
    exact (u.map_mul (Quot.mk _ a) (Quot.mk _ b)).trans
      ((congr (congrArg (· * ·) ha) hb).trans (v.map_mul (Quot.mk _ a) (Quot.mk _ b)).symm)
  | inv a ha =>
    exact (hinv u (Quot.mk _ a)).trans ((congrArg (·⁻¹) ha).trans (hinv v (Quot.mk _ a)).symm)
end fg

section kan
variable (X : SimplicialSet)

def Dg (n : Nat) (x : X.S (n + 1)) : Prop := ∃ y, x = X.s n 0 (by omega) y

abbrev KG (n : Nat) : Type := FG (Dg X n)
abbrev tau (n : Nat) (x : X.S (n + 1)) : KG X n := FG.of (Dg X n) x

theorem tau1 (n) (y : X.S n) : tau X n (X.s n 0 (by omega) y) = 1 := FG.of_one ⟨y, rfl⟩

def kd (n : Nat) : (i : Nat) → i ≤ n + 1 → GroupHom (KG X (n + 1)) (KG X n)
  | 0, _ => FG.lift (fun x => tau X n (X.d (n + 1) 1 (by omega) x) *
      (tau X n (X.d (n + 1) 0 (by omega) x))⁻¹) (by
        rintro _ ⟨y, rfl⟩
        rw [X.d_s_eq (n + 1) 0, X.d_s_succ (n + 1) 0, mul_inv_cancel])
  | i + 1, hi => FG.lift (fun x => tau X n (X.d (n + 1) (i + 2) (by omega) x)) (by
        rintro _ ⟨y, rfl⟩
        exact (congrArg _ (X.d_s_gt n (i + 2) 0 (by omega) (by omega) (by omega) y)).trans
          (tau1 X n _))

def ks (n i : Nat) (hi : i ≤ n) : GroupHom (KG X n) (KG X (n + 1)) :=
  FG.lift (fun x => tau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x)) (by
    rintro _ ⟨y, rfl⟩
    exact (congrArg _ (X.s_s n 0 i (by omega) hi (by omega) y)).symm.trans
      (tau1 X (n + 1) _))

theorem xdd (n i k) (h : i ≤ k) (a : i ≤ n + 1) (b : k + 1 ≤ n + 2) (x : X.S (n + 2)) :
    X.d n i a (X.d (n + 1) (k + 1) b x) = X.d n k (by omega) (X.d (n + 1) i (by omega) x) :=
  X.d_d n i (k + 1) a b (by omega) x

theorem xds (n i k) (h : i ≤ k) (a : i ≤ n + 2) (b : k + 1 ≤ n + 1) (x : X.S (n + 1)) :
    X.d (n + 1) i a (X.s (n + 1) (k + 1) b x) = X.s n k (by omega) (X.d n i (by omega) x) :=
  X.d_s_lt n i (k + 1) (by omega) b (by omega) x

theorem kd0 (n h) (x : X.S (n + 2)) : (kd X n 0 h).toFun (tau X (n + 1) x) =
    tau X n (X.d (n + 1) 1 (by omega) x) * (tau X n (X.d (n + 1) 0 (by omega) x))⁻¹ := rfl
theorem kdS (n i h) (x : X.S (n + 2)) : (kd X n (i + 1) h).toFun (tau X (n + 1) x) =
    tau X n (X.d (n + 1) (i + 2) (by omega) x) := rfl
theorem ksS (n i h) (x : X.S (n + 1)) : (ks X n i h).toFun (tau X n x) =
    tau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x) := rfl

theorem kdd (n i k : Nat) (hi : i ≤ n + 1) (hk : k ≤ n + 1) (h : i ≤ k) (x : KG X (n + 2)) :
    (kd X n i hi).toFun ((kd X (n + 1) (k + 1) (by omega)).toFun x) =
      (kd X n k hk).toFun ((kd X (n + 1) i (by omega)).toFun x) := by
  refine FG.ext (hcomp (kd X n i hi) (kd X (n + 1) (k + 1) (by omega)))
    (hcomp (kd X n k hk) (kd X (n + 1) i (by omega))) (fun x => ?_) x
  show (kd X n i hi).toFun ((kd X (n + 1) (k + 1) _).toFun (tau X (n + 2) x)) =
    (kd X n k hk).toFun ((kd X (n + 1) i _).toFun (tau X (n + 2) x))
  match i, k, hi, hk, h with
  | 0, 0, hi, hk, h =>
    simp only [kdS, kd0, hmul, hinv]
    rw [xdd X (n + 1) 1 1 (by omega), xdd X (n + 1) 0 1 (by omega), xdd X (n + 1) 0 0 (by omega)]
    simp [mul_assoc]
  | 0, k + 1, hi, hk, h =>
    simp only [kdS, kd0, hmul, hinv]
    rw [xdd X (n + 1) 1 (k + 2) (by omega), xdd X (n + 1) 0 (k + 2) (by omega)]
  | i + 1, k + 1, hi, hk, h =>
    simp only [kdS]
    exact congrArg _ (X.d_d (n + 1) (i + 2) (k + 3) (by omega) (by omega) (by omega) x)

def KS : SimplicialGroup where
  G := KG X
  grp n := inferInstance
  d := kd X
  s := ks X
  d_d n i j hi hj hij x := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact kdd X n i k hi (by omega) (by omega) x
  s_s n i j hi hj hij x := by
    refine FG.ext (hcomp (ks X (n + 1) i (by omega)) (ks X n j hj))
      (hcomp (ks X (n + 1) (j + 1) (by omega)) (ks X n i hi)) (fun x => ?_) x
    exact congrArg (tau X (n + 2)) (X.s_s (n + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega) x)
  d_s_lt n i j hi hj hij x := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine FG.ext (hcomp (kd X (n + 1) i (by omega)) (ks X (n + 1) (k + 1) hj))
      (hcomp (ks X n k (by omega)) (kd X n i hi)) (fun x => ?_) x
    show (kd X (n + 1) i (by omega)).toFun ((ks X (n + 1) (k + 1) hj).toFun (tau X (n + 1) x)) =
      (ks X n k (by omega)).toFun ((kd X n i hi).toFun (tau X (n + 1) x))
    match i, hi with
    | 0, hi =>
      simp only [ksS, kd0, hmul, hinv]
      rw [xds X (n + 1) 1 (k + 1) (by omega), xds X (n + 1) 0 (k + 1) (by omega)]
    | i + 1, hi =>
      exact congrArg (tau X (n + 1)) (X.d_s_lt (n + 1) (i + 2) (k + 2) (by omega) (by omega) (by omega) x)
  d_s_eq n j hj x := by
    refine FG.ext (hcomp (kd X n j (by omega)) (ks X n j hj)) ⟨id, fun _ _ => rfl⟩ (fun x => ?_) x
    show (kd X n j _).toFun ((ks X n j hj).toFun (tau X n x)) = tau X n x
    match j, hj with
    | 0, hj =>
      simp only [ksS, kd0]
      rw [show X.d (n + 1) 1 _ (X.s (n + 1) (0 + 1) _ x) = x from X.d_s_eq (n + 1) 1 (by omega) x,
        xds X n 0 0 (by omega), tau1, inv1, mul_one]
    | j + 1, hj => exact congrArg (tau X n) (X.d_s_eq (n + 1) (j + 2) (by omega) x)
  d_s_succ n j hj x := by
    refine FG.ext (hcomp (kd X n (j + 1) (by omega)) (ks X n j hj)) ⟨id, fun _ _ => rfl⟩
      (fun x => ?_) x
    exact congrArg (tau X n) (X.d_s_succ (n + 1) (j + 1) (by omega) x)
  d_s_gt n i j hi hj hij x := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    refine FG.ext (hcomp (kd X (n + 1) (k + 2) hi) (ks X (n + 1) j hj))
      (hcomp (ks X n j (by omega)) (kd X n (k + 1) (by omega))) (fun x => ?_) x
    exact congrArg (tau X (n + 1))
      (X.d_s_gt (n + 1) (k + 3) (j + 1) (by omega) (by omega) (by omega) x)

theorem KS_loop : IsKanLoopGroup X (KS X) (tau X) :=
  ⟨tau1 X, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun n K _ f hf =>
    ⟨⟨FG.lift f (by rintro _ ⟨y, rfl⟩; exact hf y), fun _ => rfl⟩, fun u v h => FG.ext u v h⟩⟩

def kl (K : SimplicialSubset X) (n : Nat) : GroupHom (KG (subSimplicialSet X K) n) (KG X n) :=
  FG.lift (fun k => tau X n k.1) (by
    rintro _ ⟨y, rfl⟩
    exact tau1 X n y.1)

def KI (K : SimplicialSubset X) : SimplicialHom (KS (subSimplicialSet X K)) (KS X) where
  level := kl X K
  comm_d n i hi x := by
    refine FG.ext (hcomp (kl X K n) (kd (subSimplicialSet X K) n i hi))
      (hcomp (kd X n i hi) (kl X K (n + 1))) (fun x => ?_) x
    match i, hi with
    | 0, hi =>
      show (kl X K n).toFun (tau _ n _ * (tau _ n _)⁻¹) = _
      rw [hmul, hinv]
      rfl
    | i + 1, hi => rfl
  comm_s n i hi x :=
    FG.ext (hcomp (kl X K (n + 1)) (ks (subSimplicialSet X K) n i hi))
      (hcomp (ks X n i hi) (kl X K n)) (fun _ => rfl) x
end kan

end OMA.MooreK

open OMA.S_mo_235470 OMA.MooreK in
theorem OMA.solution : type_of% @OMA.S_mo_235470.main := by
  refine ⟨fun S => ?_, fun S H => ?_, ⟨partC1, fun A B hA => ?_, fun S A q H hA => ?_⟩,
    fun X K => ⟨KS X, tau X, KS _, tau _, KI X K, KS_loop X, KS_loop _, fun _ _ => rfl⟩⟩
  · refine ⟨fun n z x _ => bd_conj z, fun n => ⟨cycG S n, piG S n, fun _ _ => rfl,
      ⟨rfl, fun _ _ => rfl⟩, ?_⟩⟩
    rintro hn ⟨x⟩ ⟨y⟩
    refine Quot.sound ?_
    show mooreBoundaryMem S n ((x.1 * y.1)⁻¹ * (y.1 * x.1))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := comm0 ((cycP S (m + 1)).inv_mem y.2) ((cycP S (m + 1)).inv_mem x.2)
    rwa [inv_inv, inv_inv, ← mul_inv_rev, mul_assoc] at this
  · refine ⟨piG S, piG _, relG S H, iM S H, jM S H, dM S H, fun n z x hz => rb_conj hz,
      fun n x y => ⟨(relP S H n).mul_mem x.2 y.2, rfl⟩, fun n x => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩,
      fun n x => ⟨d_cyc S H x.2, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro n hn ⟨x⟩ ⟨y⟩
      refine Quot.sound ?_
      show relBoundaryMem S H n ((x.1 * y.1)⁻¹ * (y.1 * x.1))
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := comm1 ((relP S H (m + 1)).inv_mem y.2) ((relP S H (m + 1)).inv_mem x.2)
      rwa [inv_inv, inv_inv, ← mul_inv_rev, mul_assoc] at this
    · rintro n ⟨x⟩
      constructor
      · rintro ⟨⟨y⟩, e⟩
        rw [← show _ = Quot.mk _ x from e]
        refine Quot.sound ⟨1, y.1.1⁻¹, bd_one _, (mooreP S (n + 1)).inv_mem ((sub_cyc S H).1 y.2).1,
          (H.sub _).inv_mem y.1.2, ?_⟩
        show y.1.1⁻¹ * 1 = _
        simp
      · intro e
        obtain ⟨b, h, hb, hh, hH, e'⟩ := @Cong.exact _ (relZ S H n) _ (relC S H n) _ _ e.symm
        have e2 : x.1 = b * h := by
          rw [← e']
          show x.1 = 1⁻¹ * x.1
          simp
        have h0 : (S.d n 0 (by omega)).toFun h = 1 := by
          have := x.2.2
          rwa [e2, hmul, (bd_cyc hb).2, one_mul] at this
        refine ⟨Quot.mk _ ⟨⟨h, hH⟩, (sub_cyc S H).2 ⟨hh, h0⟩⟩, Quot.sound ?_⟩
        show mooreBoundaryMem S (n + 1) (h⁻¹ * x.1)
        have := bd_conj h⁻¹ hb
        rw [e2]
        rwa [inv_inv, mul_assoc] at this
    · rintro n ⟨x⟩
      constructor
      · rintro ⟨⟨y⟩, e⟩
        rw [← show _ = Quot.mk _ x from e]
        refine congrArg (Quot.mk _) (Subtype.ext (Subtype.ext ?_))
        exact y.2.2
      · intro e
        obtain ⟨w, hw, e'⟩ := @Cong.exact _ (cycG _ n) _ (piC _ n) _ _ e.symm
        have e2 : (S.d n 0 (by omega)).toFun w.1 = (S.d n 0 (by omega)).toFun x.1 := by
          refine (congrArg Subtype.val e').trans ?_
          show 1⁻¹ * _ = _
          simp
        have hw' := (sub_moore S H).1 hw
        refine ⟨Quot.mk _ ⟨x.1 * w.1⁻¹, (mooreP S (n + 1)).mul_mem x.2.1
          ((mooreP S (n + 1)).inv_mem hw'), ?_⟩, Quot.sound ⟨1, w.1, bd_one _, hw', w.2, ?_⟩⟩
        · rw [hmul, hinv, e2, mul_inv_cancel]
        · show (x.1 * w.1⁻¹)⁻¹ * x.1 = _
          simp [mul_assoc]
    · rintro n ⟨x⟩
      constructor
      · rintro ⟨⟨y⟩, e⟩
        rw [← show _ = Quot.mk _ x from e]
        have h : mooreBoundaryMem S n ((S.d n 0 (by omega)).toFun y.1) := ⟨y.1, y.2.1, rfl⟩
        refine Quot.sound ?_
        show mooreBoundaryMem S n (((S.d n 0 _).toFun y.1)⁻¹ * 1)
        rw [mul_one]
        exact bd_inv h
      · intro e
        obtain ⟨w, hw, e'⟩ := @Cong.exact _ (cycG S n) _ (piC S n) _ _ e.symm
        have e2 : (S.d n 0 (by omega)).toFun w = x.1.1 := by
          refine e'.trans ?_
          show 1⁻¹ * _ = _
          simp
        refine ⟨Quot.mk _ ⟨w, hw, by rw [e2]; exact x.1.2⟩, congrArg (Quot.mk _) ?_⟩
        exact Subtype.ext (Subtype.ext e2)
  · refine ⟨chG B hA, chM B hA, relG A B, fun n x => ⟨moore_d x.2, rfl⟩, ?_, fun n => ?_⟩
    · rintro n ⟨x⟩
      refine (ch_cyc B hA (x := ⟨_, moore_d x.2⟩)).2 ⟨moore_d x.2, ?_⟩
      show (B.sub n).mem ((A.d n 0 _).toFun ((A.d (n + 1) 0 _).toFun x.1))
      rw [dd0 x.2 0]
      exact (B.sub n).one_mem
    · have key : ∀ c : {c : RelMooreChain A B (n + 1) // chF B hA n c = (chG B hA n).one},
          ∃ x : {a : A.G (n + 1) // relCycleMem A B n a}, Quot.mk _ ⟨x.1, x.2.1⟩ = c.1 := by
        rintro ⟨⟨x⟩, h⟩
        exact ⟨⟨x.1, (ch_cyc B hA).1 h⟩, rfl⟩
      have wd : ∀ (c : {c : RelMooreChain A B (n + 1) // chF B hA n c = (chG B hA n).one})
          (x : {a : A.G (n + 1) // relCycleMem A B n a}), Quot.mk _ ⟨x.1, x.2.1⟩ = c.1 →
          piRelMk A B n (Classical.choose (key c)) = piRelMk A B n x := by
        intro c x h
        have h1 : (B.sub (n + 1)).mem ((Classical.choose (key c)).1⁻¹ * x.1) :=
          @Cong.exact _ (mooreG A (n + 1)) _ (chC B hA (n + 1)) _ _
            ((Classical.choose_spec (key c)).trans h.symm)
        exact Quot.sound ⟨1, _, bd_one _, (mooreP A (n + 1)).mul_mem
          ((mooreP A (n + 1)).inv_mem (Classical.choose (key c)).2.1) x.2.1, h1, (one_mul _).symm⟩
      refine ⟨fun c => piRelMk A B n (Classical.choose (key c)), ?_, ?_, ?_, ?_⟩
      · exact wd _ ⟨1, (relP A B n).one_mem⟩ rfl
      · intro x y
        refine wd _ ⟨_, (relP A B n).mul_mem (Classical.choose (key x)).2
          (Classical.choose (key y)).2⟩ ?_
        exact congr (congrArg (chG B hA (n + 1)).mul (Classical.choose_spec (key x)))
          (Classical.choose_spec (key y))
      · rintro ⟨x⟩
        exact ⟨⟨Quot.mk _ ⟨x.1, x.2.1⟩, (ch_cyc B hA).2 x.2⟩, wd _ x rfl⟩
      · intro x
        obtain ⟨z, hz⟩ : ∃ z, z = Classical.choose (key x) := ⟨_, rfl⟩
        have hs := Classical.choose_spec (key x)
        show piRelMk A B n (Classical.choose (key x)) = _ ↔ _
        rw [← hz] at hs ⊢
        constructor
        · intro e
          obtain ⟨b, h, ⟨w, hw, hb⟩, hh, hH, e'⟩ :=
            @Cong.exact _ (relZ A B n) _ (relC A B n) _ _ e.symm
          refine ⟨Quot.mk _ ⟨w, hw⟩, ?_⟩
          rw [← hs]
          refine Quot.sound ?_
          show (B.sub (n + 1)).mem (((A.d (n + 1) 0 _).toFun w)⁻¹ * z.1)
          have e2 : z.1 = b * h := by
            rw [← e']
            show z.1 = 1⁻¹ * z.1
            simp
          rw [hb, e2, inv_mul_cancel_left]
          exact hH
        · rintro ⟨⟨w⟩, e⟩
          have h1 : (B.sub (n + 1)).mem (((A.d (n + 1) 0 _).toFun w.1)⁻¹ * z.1) :=
            @Cong.exact _ (mooreG A (n + 1)) _ (chC B hA (n + 1)) _ _ (e.trans hs.symm)
          refine (Quot.sound ⟨(A.d (n + 1) 0 (by omega)).toFun w.1, _, ⟨w.1, w.2, rfl⟩,
            (mooreP A (n + 1)).mul_mem ((mooreP A (n + 1)).inv_mem (moore_d w.2)) z.2.1, h1, ?_⟩).symm
          show 1⁻¹ * z.1 = _
          simp
  · refine ⟨piG S, piG _, relG S H, piG A, piG _, relG A _, iM S H, jM S H, dM S H, iM A _, jM A _,
      dM A _, qA q, qA (qS q H), qR q H, fun n x => ⟨q_rel q H x.2, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro n ⟨x⟩
      rfl
    · rintro n ⟨x⟩
      rfl
    · rintro n ⟨x⟩
      exact congrArg (Quot.mk _) (Subtype.ext (Subtype.ext (q.comm_d _ _ _ _)))
    · intro n g hg x
      refine ⟨conj_rel H hg x.2, congrArg (Quot.mk _) (Subtype.ext ?_)⟩
      show (q.level (n + 1)).toFun _ = _
      rw [hmul, hmul, hinv, hA, ← mul_assoc, inv_mul_cancel, one_mul]
