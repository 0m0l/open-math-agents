import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib

noncomputable section
def dP (m p : Int) : Dyadic := Dyadic.ofIntWithPrec m p
instance : LinearOrder Dyadic where
  le_refl := Std.IsPreorder.le_refl
  le_trans := Std.IsPreorder.le_trans
  le_antisymm := Std.IsPartialOrder.le_antisymm
  lt_iff_le_not_ge := Std.LawfulOrderLT.lt_iff
  le_total := Std.IsLinearOrder.le_total
  toDecidableLE := Dyadic.instDecidableLE
instance : AddCommGroup Dyadic where
  nsmul := (· * ·)
  zsmul := (· * ·)
  add_zero := Dyadic.add_zero
  zero_add := Dyadic.zero_add
  add_assoc := Dyadic.add_assoc
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := Dyadic.neg_add_cancel
  add_comm := Dyadic.add_comm
  nsmul_zero := by grind
  nsmul_succ := by grind
  zsmul_zero' := by grind
  zsmul_succ' := by grind
  zsmul_neg' := by grind
namespace Dyadic
def step (prec : Int) : Dyadic := .ofOdd 1 prec (by decide)
theorem ofIntWithPrec_one (prec : Int) : ofIntWithPrec 1 prec = step prec := by
  simp [step, ofIntWithPrec, Int.trailingZeros_eq_zero_of_mod_eq (show 1 % 2 = 1 by decide)]
section Real
def toReal (d : Dyadic) : ℝ := d.toRat
@[simp]
lemma toReal_natCast (n : ℕ) : toReal (n : Dyadic) = (n : ℝ) := by simp [toReal]
@[simp]
lemma toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    toReal (ofNat(n) : Dyadic) = (ofNat(n) : ℝ) := by
  rw [← Nat.cast_ofNat (R := Dyadic), ← Nat.cast_ofNat (R := ℝ)]
  exact toReal_natCast n
@[simp]
lemma toReal_intCast (z : ℤ) : toReal (z : Dyadic) = (z : ℝ) := by simp [toReal]
@[simp]
lemma toReal_add (a b : Dyadic) : toReal (a + b) = toReal a + toReal b := by simp [toReal]
@[simp]
lemma toReal_mul (a b : Dyadic) : toReal (a * b) = toReal a * toReal b := by simp [toReal]
@[simp]
lemma toReal_pow (a : Dyadic) (n : ℕ) : toReal (a ^ n) = toReal a ^ n := by
  simpa [toReal] using map_pow (Rat.castHom ℝ) a.toRat n
def toRealAddMonoidHom : Dyadic →+ ℝ where
  toFun := toReal
  map_zero' := by simp [toReal]
  map_add' := toReal_add
@[simp]
lemma toReal_le_toReal {a b : Dyadic} : toReal a ≤ toReal b ↔ a ≤ b := by simp [toReal]
@[simp]
lemma toReal_lt_toReal {a b : Dyadic} : toReal a < toReal b ↔ a < b := by simp [toReal]
def toRealOrderEmbedding : Dyadic ↪o ℝ :=
  OrderEmbedding.ofStrictMono toReal fun _ _ h ↦ toReal_lt_toReal.mpr h
end Real
end Dyadic
namespace Inclusion
class ToSet (Iα : Type*) (α : outParam Type*) where
    toSet : Iα → Set α
instance {Iα α : Type*} [ToSet Iα α] : Membership α Iα where
  mem s a := ToSet.toSet s a
lemma ToSet.mem_def {Iα α : Type*} [ToSet Iα α] (a : α) (s : Iα) :
    a ∈ s ↔ a ∈ ToSet.toSet s := Iff.rfl
lemma ToSet.mem_of_eq_of_mem {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hy : y ∈ s) : x ∈ s := hxy ▸ hy
lemma ToSet.mem_of_mem_of_eq {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hx : x ∈ s) : y ∈ s := hxy ▸ hx
class Univ (Iα α : Type*) [ToSet Iα α] where
    univ : Iα
    mem_univ (x : α) : x ∈ univ
class Refine (Iα α : Type*) [ToSet Iα α] where
    refine : Iα → Iα → Iα
    mem_refine {x : α} {s t : Iα} (hs : x ∈ s) (ht : x ∈ t) : x ∈ refine s t
class Coarsen (Iα α : Type*) [ToSet Iα α] where
    coarsen : Iα → Iα → Iα
    mem_coarsen_left {x : α} {s t : Iα} (hx : x ∈ s) : x ∈ coarsen s t
    mem_coarsen_right {x : α} {s t : Iα} (hx : x ∈ t) : x ∈ coarsen s t
universe u
structure Cover (Iα α : Type*) [ToSet Iα α] where
    coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] (s : Iα) (F : Iα → Iβ) : Iβ
    mem_coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] {s : Iα} {F : Iα → Iβ} {x : α} {y : β}
    (hx : x ∈ s) (hy : ∀ t, x ∈ t → y ∈ F t) : y ∈ coverMap s F
section IntervalBool
inductive IntervalBool
  | true
  | false
  | undetermined
def IntervalBool.toPropSet : IntervalBool → Set Prop
  | true => {True}
  | false => {False}
  | undetermined => {True, False}
instance : ToSet IntervalBool Prop := ⟨IntervalBool.toPropSet⟩
@[simp]
theorem IntervalBool.mem_true_iff {p : Prop} : p ∈ IntervalBool.true ↔ p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
@[simp]
theorem IntervalBool.mem_false_iff {p : Prop} : p ∈ IntervalBool.false ↔ ¬p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
theorem IntervalBool.mem_true {p : Prop} (hp : p) : p ∈ IntervalBool.true :=
  IntervalBool.mem_true_iff.mpr hp
theorem IntervalBool.mem_false {p : Prop} (hp : ¬p) : p ∈ IntervalBool.false :=
  IntervalBool.mem_false_iff.mpr hp
@[simp]
theorem IntervalBool.mem_undetermined (p : Prop) : p ∈ IntervalBool.undetermined := by
  simpa [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet] using Classical.em p
def IntervalBool.not : IntervalBool → IntervalBool
  | .true => .false
  | .false => .true
  | .undetermined => .undetermined
theorem IntervalBool.not_mem {p : Prop} {a : IntervalBool}
    (hp : p ∈ a) : (¬p) ∈ a.not := by
  cases a <;> by_cases hp' : p <;> simp_all [IntervalBool.not]
def IntervalBool.and : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, _ | _, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.and_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∧ q) ∈ a.and b := by
  cases a <;> cases b <;> simp_all [IntervalBool.and]
def IntervalBool.or : IntervalBool → IntervalBool → IntervalBool
  | .true, _ | _, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.or_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∨ q) ∈ a.or b := by
  cases a <;> cases b <;> by_cases hp' : p <;> by_cases hq' : q <;>
    simp_all [IntervalBool.or]
theorem true_of_mem_intervalBool_true {p : Prop} (hp : p ∈ IntervalBool.true) : p :=
  IntervalBool.mem_true_iff.mp hp
theorem true_of_mem_intervalBool_eq_true {p : Prop} {b : IntervalBool} (hp : p ∈ b)
    (hb : b = IntervalBool.true) : p :=
  true_of_mem_intervalBool_true (hb ▸ hp)
def IntervalBool.isTrue : IntervalBool → Bool
  | .true => Bool.true
  | .false | .undetermined => Bool.false
theorem IntervalBool.eq_true_of_isTrue_eq_true {b : IntervalBool}
    (h : b.isTrue = Bool.true) : b = .true := by
  cases b <;> simp_all [IntervalBool.isTrue]
def IntervalBool.union : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
instance : Coarsen IntervalBool Prop where
  coarsen := IntervalBool.union
  mem_coarsen_left := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
  mem_coarsen_right := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
end IntervalBool
end Inclusion
namespace Inclusion
variable {α β : Type*}
structure DInterval (α : Type*) where
    lb : WithBot α
    ub : WithTop α
  deriving Inhabited
def DInterval.toSet [Preorder α] (I : DInterval α) : Set α := {a | I.lb ≤ a ∧ a ≤ I.ub}
instance [Preorder α] : ToSet (DInterval α) α := ⟨DInterval.toSet⟩
@[simp]
theorem DInterval.mem_def [Preorder α] {x : α} {I : DInterval α} :
    x ∈ I ↔ I.lb ≤ x ∧ x ≤ I.ub := Iff.rfl
def DInterval.map (I : DInterval α) (f : α → β) : DInterval β :=
  ⟨WithBot.map f I.lb, WithTop.map f I.ub⟩
theorem DInterval.map_map {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    (I.map f).map g = I.map (g ∘ f) := by
  simp [DInterval.map, WithBot.map_map, WithTop.map_map]
theorem DInterval.map_comp {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    I.map (g ∘ f) = (I.map f).map g := (I.map_map f g).symm
theorem DInterval.mem_map_iff [Preorder β] (f : α → β) {x : β} {I : DInterval α} :
    x ∈ I.map f ↔ (∀ a : α, I.lb = ↑a → f a ≤ x) ∧
      (∀ a : α, I.ub = ↑a → x ≤ f a) := by
  simp [DInterval.map, WithBot.le_coe_iff, WithTop.coe_le_iff,
    WithBot.map_eq_some_iff, WithTop.map_eq_some_iff]
def DInterval.univ (α : Type*) : DInterval α := ⟨⊥, ⊤⟩
instance [Preorder α] : Univ (DInterval α) α where
  univ := DInterval.univ α
  mem_univ _ := ⟨bot_le, le_top⟩
theorem DInterval.mem_map_univ [Preorder β] (f : α → β) (x : β) :
    x ∈ (DInterval.univ α).map f := ⟨bot_le, le_top⟩
def DInterval.singleton (a : α) : DInterval α := ⟨a, a⟩
theorem DInterval.mem_map_singleton [Preorder β] (a : α) (f : α → β) :
    f a ∈ (DInterval.singleton a).map f := ⟨le_rfl, le_rfl⟩
def DInterval.Icc (lb : WithBot α) (ub : WithTop α) : DInterval α := ⟨lb, ub⟩
theorem DInterval.mem_map_Icc [Preorder β] (f : α → β) {lb ub : α} {x : β}
    (hl : f lb ≤ x) (hu : x ≤ f ub) : x ∈ (DInterval.Icc lb ub).map f :=
  ⟨WithBot.coe_le_coe.mpr hl, WithTop.coe_le_coe.mpr hu⟩
theorem DInterval.map_lb_le [Preorder β] (f : α → β) {lb : α} {ub : WithTop α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : f lb ≤ x :=
  WithBot.coe_le_coe.mp hx.1
theorem DInterval.le_map_ub [Preorder β] (f : α → β) {lb : WithBot α} {ub : α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : x ≤ f ub :=
  WithTop.coe_le_coe.mp hx.2
def DInterval.Iic (ub : WithTop α) : DInterval α := ⟨⊥, ub⟩
def DInterval.Ici (lb : WithBot α) : DInterval α := ⟨lb, ⊤⟩
theorem DInterval.mem_Iic_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  ⟨bot_le, (WithTop.coe_le_coe.mpr hxy).trans hy.2⟩
theorem DInterval.mem_Ici_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  ⟨hx.1.trans (WithBot.coe_le_coe.mpr hxy), le_top⟩
theorem DInterval.mem_Icc_of_le [Preorder α] {a b x : α} {I J : DInterval α}
    (ha : a ∈ I) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.Icc, WithBot.le_coe_iff, WithTop.coe_le_iff]
theorem DInterval.mem_Iic_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hxy.le hy
theorem DInterval.mem_Ici_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hxy.le hx
theorem DInterval.mem_Ici_of_mem_Ici [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ici a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx ha
theorem DInterval.mem_Ici_of_mem_Ioi [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ioi a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx.le ha
theorem DInterval.mem_Iic_of_mem_Iic [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iic b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx hb
theorem DInterval.mem_Iic_of_mem_Iio [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iio b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx.le hb
theorem DInterval.mem_Icc_of_mem_Ico [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ico a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2.le hb
theorem DInterval.mem_Icc_of_mem_Ioc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2 hb
theorem DInterval.mem_Icc_of_mem_Icc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Icc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2 hb
theorem DInterval.mem_Icc_of_mem_Ioo [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioo a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2.le hb
def DInterval.inter [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨max I.lb J.lb, min I.ub J.ub⟩
instance [LinearOrder α] : Refine (DInterval α) α where
  refine := DInterval.inter
  mem_refine hs ht := ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩
@[simp]
theorem DInterval.map_inter [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.inter J).map f = (I.map f).inter (J.map f) := by
  simp [f.monotone.withBot_map.map_max, f.monotone.withTop_map.map_min,
    DInterval.inter, DInterval.map]
theorem DInterval.inter_mem [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hxI : x ∈ I.map f) (hxJ : x ∈ J.map f) :
    x ∈ (I.inter J).map f := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.inter, max_le, le_min]
def DInterval.hull [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨min I.lb J.lb, max I.ub J.ub⟩
theorem DInterval.mem_hull_left [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ I) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_left, le_max_left]
theorem DInterval.mem_hull_right [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ J) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_right, le_max_right]
instance [LinearOrder α] : Coarsen (DInterval α) α where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.mem_hull_left
  mem_coarsen_right := DInterval.mem_hull_right
@[simp]
theorem DInterval.map_hull [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.hull J).map f = (I.map f).hull (J.map f) := by
  simp [f.monotone.withBot_map.map_min, f.monotone.withTop_map.map_max,
    DInterval.hull, DInterval.map]
theorem DInterval.hull_mem_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ I.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_left hx
theorem DInterval.hull_mem_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ J.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_right hx
def DInterval.add [Add α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.lb with
    | some a, some b => some (a + b)
    | _, _ => ⊥
  ub := match I.ub, J.ub with
    | some a, some b => some (a + b)
    | _, _ => ⊤
@[simp]
theorem DInterval.add_lb [AddZero α] (I J : DInterval α) : (I.add J).lb = I.lb + J.lb := by
  rcases I with ⟨_ | il, iu⟩ <;> rcases J with ⟨_ | jl, ju⟩ <;> rfl
@[simp]
theorem DInterval.add_ub [AddZero α] (I J : DInterval α) : (I.add J).ub = I.ub + J.ub := by
  rcases I with ⟨il, _ | iu⟩ <;> rcases J with ⟨jl, _ | ju⟩ <;> rfl
theorem DInterval.add_mem [AddZero α] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    x + y ∈ (I.add J).map f := by
  rw [DInterval.mem_map_iff] at hx hy ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [DInterval.add_lb, WithBot.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.1 b hb.symm) (hy.1 c hc.symm)
  · rw [DInterval.add_ub, WithTop.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.2 b hb.symm) (hy.2 c hc.symm)
def DInterval.neg [Neg α] (I : DInterval α) : DInterval α where
  lb := match I.ub with
    | some a => some (-a)
    | ⊤ => ⊥
  ub := match I.lb with
    | some a => some (-a)
    | ⊥ => ⊤
theorem DInterval.neg_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x : β} {I : DInterval α} (hx : x ∈ I.map f) : -x ∈ I.neg.map f := by
  rw [DInterval.mem_map_iff] at hx ⊢
  rcases I with ⟨_ | l, _ | u⟩ <;>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp only [DInterval.neg] at ha <;>
    first
    | exact absurd ha (by simp)
    | (obtain rfl := Option.some.inj ha
       first
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.2 _ rfl))
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.1 _ rfl)))
def DInterval.abs [Zero α] [Neg α] [LinearOrder α] (I : DInterval α) : DInterval α :=
  match I.lb with
  | some lb =>
    if 0 ≤ lb then
      I
    else
      match I.ub with
      | some ub => if ub ≤ 0 then  ⟨some (-ub), some (-lb)⟩ else ⟨0, some (max (-lb) ub)⟩
      | ⊤ => DInterval.Ici 0
  | ⊥ =>
    let lb := match I.ub with
      | some ub => if ub ≤ 0 then some (-ub) else 0
      | ⊤ => 0
    DInterval.Ici lb
def DInterval.sub [Sub α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.ub with
    | some a, some b => some (a - b)
    | _, _ => ⊥
  ub := match I.ub, J.lb with
    | some a, some b => some (a - b)
    | _, _ => ⊤
theorem DInterval.sub_eq_add_neg [AddGroup α] (I J : DInterval α) : I.sub J = I.add J.neg := by
  rcases I with ⟨_ | il, _ | iu⟩ <;> rcases J with ⟨_ | jl, _ | ju⟩ <;>
    simp [DInterval.sub, DInterval.add, DInterval.neg, _root_.sub_eq_add_neg] <;> rfl
theorem DInterval.sub_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x - y ∈ (I.sub J).map f := by
  rw [_root_.sub_eq_add_neg, DInterval.sub_eq_add_neg]
  exact DInterval.add_mem f hx (DInterval.neg_mem f hy)
def DInterval.mulBound [Mul α] [Zero α] [DecidableEq α] :
    Option α → Option α → Option α
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none
theorem DInterval.map_mulBound_le [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → f (x * y) ≤ z)
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → f 0 ≤ z) :
    WithBot.map f (DInterval.mulBound a b : WithBot α) ≤ z := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact bot_le
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.mpr (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact bot_le
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.mpr (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact bot_le
  · exact WithBot.coe_le_coe.mpr (hmul x y rfl rfl)
theorem DInterval.le_map_mulBound [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → z ≤ f (x * y))
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → z ≤ f 0) :
    z ≤ WithTop.map f (DInterval.mulBound a b : WithTop α) := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact le_top
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.mpr (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact le_top
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.mpr (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact le_top
  · exact WithTop.coe_le_coe.mpr (hmul x y rfl rfl)
def DInterval.mul [Mul α] [Zero α] [LinearOrder α] (I J : DInterval α) : DInterval α :=
  if 0 ≤ I.lb then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.lb, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.ub⟩
    else
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.ub J.ub⟩
  else if I.ub ≤ 0 then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.lb⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.ub, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.lb J.lb⟩
  else
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨min (DInterval.mulBound I.lb J.ub) (DInterval.mulBound I.ub J.lb),
        max (DInterval.mulBound I.lb J.lb) (DInterval.mulBound I.ub J.ub)⟩
theorem DInterval.mul_mem [Mul α] [Zero α] [LinearOrder α] (f : α ↪o ℝ) (map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) {x y : ℝ} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x * y ∈ (I.mul J).map f := by
  have hz : ∀ e : α, (0 : α) ≤ e ↔ 0 ≤ f e := fun e => by rw [← map_zero, f.le_iff_le]
  have hz' : ∀ e : α, e ≤ (0 : α) ↔ f e ≤ 0 := fun e => by rw [← map_zero, f.le_iff_le]
  obtain ⟨hxl, hxu⟩ := (DInterval.mem_map_iff f).mp hx
  obtain ⟨hyl, hyu⟩ := (DInterval.mem_map_iff f).mp hy
  have hx0 : 0 ≤ I.lb → 0 ≤ x := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).mp h
    linarith [hxl l hl, (hz l).mp h0l]
  have hy0 : 0 ≤ J.lb → 0 ≤ y := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).mp h
    linarith [hyl l hl, (hz l).mp h0l]
  have hx0' : I.ub ≤ 0 → x ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).mp h
    linarith [hxu l hl, (hz' l).mp h0l]
  have hy0' : J.ub ≤ 0 → y ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).mp h
    linarith [hyu l hl, (hz' l).mp h0l]
  have sxl : ∀ a, I.lb = some a → (0 : WithBot α) ≤ I.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).mp (WithBot.coe_le_coe.mp h)
  have syl : ∀ a, J.lb = some a → (0 : WithBot α) ≤ J.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).mp (WithBot.coe_le_coe.mp h)
  have sxu : ∀ a, I.ub = some a → I.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).mp (WithTop.coe_le_coe.mp h)
  have syu : ∀ a, J.ub = some a → J.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).mp (WithTop.coe_le_coe.mp h)
  have nxl : ∀ a, I.lb = some a → ¬ (0 : WithBot α) ≤ I.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.mpr ((hz a).mpr h'))
  have nyl : ∀ a, J.lb = some a → ¬ (0 : WithBot α) ≤ J.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.mpr ((hz a).mpr h'))
  have nxu : ∀ a, I.ub = some a → ¬ I.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.mpr ((hz' a).mpr h'))
  have nyu : ∀ a, J.ub = some a → ¬ J.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.mpr ((hz' a).mpr h'))
  have hb1 : I.lb = none → ¬ (0 : WithBot α) ≤ I.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have hb2 : J.lb = none → ¬ (0 : WithBot α) ≤ J.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have ht1 : I.ub = none → ¬ I.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  have ht2 : J.ub = none → ¬ J.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  unfold DInterval.mul
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | refine ⟨DInterval.map_mulBound_le f _ _ ?_ ?_, DInterval.le_map_mulBound f _ _ ?_ ?_⟩
    | constructor
  all_goals try (first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith)))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withBot_map (min_le_left _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withBot_map (min_le_right _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withTop_map (le_max_right _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withTop_map (le_max_left _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
def DInterval.pow [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    (I : DInterval α) (n : ℕ) : DInterval α :=
  if n = 0 then
    DInterval.singleton 1
  else if n % 2 = 1 || 0 ≤ I.lb then
    I.map (· ^ n)
  else if I.ub ≤ 0 then
    let lb := match I.ub with | some ub => some (ub ^ n) | ⊤ => ⊥
    let ub := match I.lb with | some lb => some (lb ^ n) | ⊥ => ⊤
    ⟨lb, ub⟩
  else
    let ub := match I.lb, I.ub with
      | some lb, some ub => some (max (-lb) ub ^ n)
      | _, _ => ⊤
    ⟨0, ub⟩
theorem Even.pow_le_pow_of_nonpos {β : Type*} [Ring β] [LinearOrder β] [IsStrictOrderedRing β]
    {n : ℕ} (hn : Even n) {a b : β} (ha : a ≤ 0) (hab : b ≤ a) : a ^ n ≤ b ^ n := by
  rw [← hn.pow_abs a, ← hn.pow_abs b]
  refine pow_le_pow_left₀ (abs_nonneg a) ?_ n
  rw [abs_of_nonpos ha, abs_of_nonpos (hab.trans ha)]
  exact neg_le_neg hab
theorem DInterval.pow_mem [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    [Ring β] [LinearOrder β] [IsStrictOrderedRing β] (f : α ↪o β)
    (map_zero : f 0 = 0) (map_one : f 1 = 1) (map_neg : ∀ a, f (-a) = -f a)
    (map_pow : ∀ a n, f (a ^ n) = f a ^ n) (n : ℕ) {x : β} {I : DInterval α}
    (hx : x ∈ I.map f) : x ^ n ∈ (I.pow n).map f := by
  have ⟨hl, hu⟩ := (DInterval.mem_map_iff f).mp hx
  unfold DInterval.pow
  split_ifs with h0 hsign hneg
  · simp [h0, DInterval.singleton, DInterval.map, map_one]
  · simp only [DInterval.map_map, DInterval.mem_map_iff, Function.comp_apply, map_pow]
    obtain hn | hpos : Odd n ∨ 0 ≤ I.lb := by simpa [Nat.odd_iff] using hsign
    · simpa [hn.pow_le_pow] using And.intro hl hu
    · have hx0 : 0 ≤ x := by simpa [map_zero] using (f.monotone.withBot_map hpos).trans hx.1
      constructor <;> intro a ha
      · apply pow_le_pow_left₀ _ (hl _ ha) n
        simpa [ha, map_zero] using f.monotone.withBot_map hpos
      · exact pow_le_pow_left₀ hx0 (hu _ ha) n
  all_goals obtain ⟨hn, _⟩ : Even n ∧ ¬0 ≤ I.lb := (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsign; exact ⟨Nat.even_iff.mpr (by omega), hsign.2⟩)
  · obtain ⟨ub, hub, hub0⟩ := WithTop.le_coe_iff.mp hneg
    have hub0 : f ub ≤ 0 := by simpa [map_zero] using f.monotone hub0
    constructor
    · have H := Even.pow_le_pow_of_nonpos hn hub0 (hu _ hub)
      simp [hub, DInterval.map, WithBot.some_eq_coe, map_pow]
      exact_mod_cast H
    · cases h : I.lb with
      | bot => exact le_top
      | coe lb =>
        have H := Even.pow_le_pow_of_nonpos hn ((hu _ hub).trans hub0) (hl _ h)
        simp [DInterval.map, WithTop.some_eq_coe, map_pow]
        exact_mod_cast H
  · constructor
    · have h0x : (0 : β) ≤ x ^ n := hn.pow_nonneg x
      simp only [DInterval.map]
      rw [show (0 : WithBot α) = ((0 : α) : WithBot α) from rfl, WithBot.map_coe, map_zero]
      exact WithBot.coe_le_coe.mpr h0x
    · rcases I with ⟨_ | lb, _ | ub⟩ <;> try exact le_top
      apply WithTop.coe_le_coe.mpr
      rw [map_pow, f.monotone.map_max, map_neg, ← hn.pow_abs x]
      apply pow_le_pow_left₀ (abs_nonneg x)
      rw [abs_le']
      simp [hl _ rfl, hu _ rfl]
def DInterval.orderRelFalse (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.lb, J.ub with
  | some il, some ju => if r il ju then .undetermined else .false
  | _, _ => .undetermined
theorem DInterval.orderRelFalse_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRelFalse r I J := by
  rcases I with ⟨_ | il, iu⟩
  · simp [DInterval.orderRelFalse]
  rcases J with ⟨jl, _ | ju⟩
  · simp [DInterval.orderRelFalse]
  dsimp [DInterval.orderRelFalse]
  split_ifs with h
  · simp
  · exact IntervalBool.mem_false fun hxy ↦ h <| f.map_rel_iff.mp <|
      trans (DInterval.map_lb_le f hx) (trans hxy (DInterval.le_map_ub f hy))
def DInterval.orderRel (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if r iu jl then
        .true
      else
        DInterval.orderRelFalse r I J
  | _, _ => DInterval.orderRelFalse r I J
theorem DInterval.orderRel_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRel r I J := by
  have hFalse := DInterval.orderRelFalse_mem f hx hy
  rcases I with ⟨il, _ | iu⟩
  · exact hFalse
  rcases J with ⟨_ | jl, ju⟩
  · exact hFalse
  dsimp [DInterval.orderRel]
  split_ifs with h
  · apply IntervalBool.mem_true
    exact trans (DInterval.le_map_ub f hx) <| trans (f.map_rel_iff.mpr h) (DInterval.map_lb_le f hy)
  · exact hFalse
def DInterval.le [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu ≤ jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il ≤ ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il ≤ ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.le_mem [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x ≤ y) ∈ I.le J :=
  DInterval.orderRel_mem f hx hy
def DInterval.lt [LT α] [DecidableLT α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu < jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il < ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il < ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.lt_mem [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x < y) ∈ I.lt J :=
  DInterval.orderRel_mem f.ltEmbedding hx hy
def DInterval.eq [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  (I.le J).and (J.le I)
theorem DInterval.eq_mem [Preorder α] [PartialOrder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x = y) ∈ I.eq J := by
  apply ToSet.mem_of_eq_of_mem (propext le_antisymm_iff)
  exact IntervalBool.and_mem (DInterval.le_mem f hx hy) (DInterval.le_mem f hy hx)
theorem DInterval.mem_Ici [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ici a) ∈ I.le J := DInterval.le_mem f ha hx
theorem DInterval.mem_Ioi [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ioi a) ∈ I.lt J := DInterval.lt_mem f ha hx
theorem DInterval.mem_Iic [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iic b) ∈ I.le J := DInterval.le_mem f hx hb
theorem DInterval.mem_Iio [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iio b) ∈ I.lt J := DInterval.lt_mem f hx hb
theorem DInterval.mem_Icc [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ico [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.lt_mem f hx hb)
theorem DInterval.mem_Ioc [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ioo [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f)
    (hb : b ∈ K.map f) : (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.lt_mem f hx hb)
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
instance instToSetIntervalDyadicReal : ToSet (DInterval Dyadic) ℝ where
  toSet I := (I.map Dyadic.toReal).toSet
instance : Univ (DInterval Dyadic) ℝ where
  univ := DInterval.univ Dyadic
  mem_univ := DInterval.mem_map_univ Dyadic.toReal
instance : Refine (DInterval Dyadic) ℝ where
  refine := DInterval.inter
  mem_refine := DInterval.inter_mem Dyadic.toRealOrderEmbedding
instance : Coarsen (DInterval Dyadic) ℝ where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.hull_mem_left Dyadic.toRealOrderEmbedding
  mem_coarsen_right := DInterval.hull_mem_right Dyadic.toRealOrderEmbedding
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def midpoint (a b : Dyadic) : Dyadic :=
  match a + b with
  | .zero => .zero
  | .ofOdd n k hn => .ofOdd n (k + 1) hn
def binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β] :
    ℕ → DInterval Dyadic → (DInterval Dyadic → Iβ) → Iβ
  | 0, I, F => F I
  | n + 1, I, F =>
      match I with
      | ⟨some l, some u⟩ =>
          let m := midpoint l u
          Coarsen.coarsen β (binarySplitMap n ⟨l, m⟩ F) (binarySplitMap n ⟨m, u⟩ F)
      | _ => F I
theorem mem_binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β]
    (n : ℕ) {I : DInterval Dyadic} {F : DInterval Dyadic → Iβ} {y : β} {r : ℝ}
    (hr : r ∈ I) (hy : ∀ J, r ∈ J → y ∈ F J) : y ∈ binarySplitMap n I F := by
  induction n generalizing I with
  | zero => exact hy I hr
  | succ n ih => match I with
    | ⟨some l, some u⟩ =>
      let m := midpoint l u
      by_cases hl : r ≤ Dyadic.toReal m
      · exact Coarsen.mem_coarsen_left (ih ⟨hr.1, WithTop.coe_le_coe.mpr hl⟩)
      · exact Coarsen.mem_coarsen_right (ih ⟨WithBot.coe_le_coe.mpr (le_of_not_ge hl), hr.2⟩)
    | ⟨⊥, ⊤⟩ | ⟨⊥, some u⟩ | ⟨some l, ⊤⟩ => exact hy _ hr
def binarySplit (n : ℕ) : Cover (DInterval Dyadic) ℝ where
  coverMap := binarySplitMap n
  mem_coverMap := mem_binarySplitMap n
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
theorem mem_iff_mem_map {x : ℝ} {I : DInterval Dyadic} : x ∈ I ↔ x ∈ I.map Dyadic.toReal :=
  Iff.rfl
section Constants
theorem natCast_mem (n : ℕ) : (n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (n : Dyadic) Dyadic.toReal
theorem ofNat_mem (n : ℕ) : (OfNat.ofNat n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  rw [Semiring.toGrindSemiring_ofNat]
  exact natCast_mem n
theorem intCast_mem (z : ℤ) : (z : ℝ) ∈ DInterval.singleton (z : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (z : Dyadic) Dyadic.toReal
end Constants
section Arithmetic
theorem add_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I.add J :=
  DInterval.add_mem Dyadic.toRealAddMonoidHom hx hy
theorem neg_mem {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : -x ∈ I.neg :=
  DInterval.neg_mem Dyadic.toRealAddMonoidHom hx
theorem sub_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ I.sub J :=
  DInterval.sub_mem Dyadic.toRealAddMonoidHom hx hy
theorem mul_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I.mul J :=
  DInterval.mul_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    Dyadic.toReal_mul hx hy
theorem pow_mem (n : ℕ) {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : x ^ n ∈ I.pow n :=
  DInterval.pow_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    (by exact map_one (Rat.castHom ℝ)) (map_neg Dyadic.toRealAddMonoidHom) Dyadic.toReal_pow n hx
end Arithmetic
section Props
theorem le_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x ≤ y) ∈ I.le J :=
  DInterval.le_mem Dyadic.toRealOrderEmbedding hx hy
theorem lt_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x < y) ∈ I.lt J :=
  DInterval.lt_mem Dyadic.toRealOrderEmbedding hx hy
theorem eq_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x = y) ∈ I.eq J :=
  DInterval.eq_mem Dyadic.toRealOrderEmbedding hx hy
theorem mem_Ici {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ici a) ∈ I.le J :=
  DInterval.mem_Ici Dyadic.toRealOrderEmbedding ha hx
theorem mem_Ioi {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ioi a) ∈ I.lt J :=
  DInterval.mem_Ioi Dyadic.toRealOrderEmbedding ha hx
theorem mem_Iic {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iic b) ∈ I.le J :=
  DInterval.mem_Iic Dyadic.toRealOrderEmbedding hx hb
theorem mem_Iio {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iio b) ∈ I.lt J :=
  DInterval.mem_Iio Dyadic.toRealOrderEmbedding hx hb
theorem mem_Icc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  DInterval.mem_Icc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ico {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  DInterval.mem_Ico Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  DInterval.mem_Ioc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioo {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  DInterval.mem_Ioo Dyadic.toRealOrderEmbedding ha hx hb
end Props
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def rat (x : ℚ) (prec : ℕ) : DInterval Dyadic :=
  let lower := x.toDyadic prec
  let upper := if lower.toRat = x then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem ratCast_mem (q : ℚ) (prec : ℕ) : (q : ℝ) ∈ rat q prec := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · exact Rat.cast_le.mpr Rat.toRat_toDyadic_le
  · split_ifs with h
    · rw [Dyadic.toReal, h]
    · rw [← Dyadic.ofIntWithPrec_one]
      exact Rat.cast_lt.mpr Rat.lt_toRat_toDyadic_add |>.le
def natDiv (m d prec : ℕ) : DInterval Dyadic :=
  let scaled := m <<< prec
  let quotient := scaled / d
  let lower := Dyadic.ofIntWithPrec quotient prec
  let upper := if quotient * d = scaled then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem natDiv_eq_rat (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    natDiv m d prec = rat (mkRat m d) prec := by
  rw [natDiv, rat]
  congr 2 <;>
    simp [Rat.toDyadic_mkRat, Dyadic.toRat_ofIntWithPrec_eq_mkRat, Rat.mkRat_eq_iff,
      Int.shiftLeft_eq, Nat.shiftLeft_eq, hd.ne']
  norm_cast
theorem natDiv_mem (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    (m : ℝ) / d ∈ natDiv m d prec := by
  rw [natDiv_eq_rat m prec hd]
  simpa [Rat.cast_mkRat_of_ne_zero, hd.ne'] using ratCast_mem (mkRat m d) prec
def scientific (m : ℕ) (s : Bool) (e prec : ℕ) : DInterval Dyadic :=
  if s then
    natDiv m (10 ^ e) prec
  else
    DInterval.singleton (m * (10 : Dyadic) ^ e)
theorem scientific_mem (m : ℕ) (s : Bool) (e prec : ℕ) :
    (OfScientific.ofScientific (α := ℝ) m s e) ∈ scientific m s e prec := by
  cases s
  · simpa [scientific, NNRatCast.ofScientific_eq_ite, mem_iff_mem_map] using
      DInterval.mem_map_singleton (m * (10 : Dyadic) ^ e) Dyadic.toReal
  · simpa [scientific, NNRatCast.ofScientific_eq_ite] using
      natDiv_mem m prec (Nat.pow_pos (by decide : 0 < 10))
end IntervalDyadicReal
end Inclusion
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
end EHP
end
section
namespace EHP
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x ≤ M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8 ≤
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        exact hd.congr_deriv (by simp only [id_eq]; push_cast; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0 ≤ M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]
end EHP
end
section
open Polynomial
namespace EHP
def sexticDeficit (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6
def sexticDeficitFirst (a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₁ + 2 * a₂ * h + 3 * a₃ * h ^ 2 + 4 * a₄ * h ^ 3 - 24 * h ^ 5
def sexticDeficitSecond (a₂ a₃ a₄ h : ℝ) : ℝ :=
  2 * a₂ + 6 * a₃ * h + 12 * a₄ * h ^ 2 - 120 * h ^ 4
theorem sexticDeficit_hasDerivAt (a₀ a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficit a₀ a₁ a₂ a₃ a₄) (sexticDeficitFirst a₁ a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 - C 4 * X ^ 6
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficit a₀ a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficit]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitFirst a₁ a₂ a₃ a₄ h := by
    simp [P, sexticDeficitFirst, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitFirst_hasDerivAt (a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficitFirst a₁ a₂ a₃ a₄) (sexticDeficitSecond a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 + C (4 * a₄) * X ^ 3 - C 24 * X ^ 5
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficitFirst a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficitFirst]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitSecond a₂ a₃ a₄ h := by
    simp [P, sexticDeficitSecond, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitSecond_upper_bound (a₂ a₃ a₄ f g r v h : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hlo : v ≤ |h|) (hhi : |h| ≤ r) :
    sexticDeficitSecond a₂ a₃ a₄ h ≤
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hhi
  have hs : h ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hhi]
  have hvs : v ^ 2 ≤ h ^ 2 := by
    have H := mul_self_le_mul_self hv hlo
    simpa only [← sq, sq_abs] using H
  have hv4 : v ^ 4 ≤ h ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - v ^ 2)]
  have h3h : a₃ * h ≤ 4 * g * r := by
    calc
      a₃ * h ≤ |a₃ * h| := le_abs_self _
      _ = |a₃| * |h| := abs_mul _ _
      _ ≤ (4 * g) * r := mul_le_mul h₃ hhi (abs_nonneg _) (by positivity)
  have h4h : a₄ * h ^ 2 ≤ 4 * f * r ^ 2 := by
    calc
      a₄ * h ^ 2 ≤ (4 * f) * h ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ ≤ (4 * f) * r ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans _ (le_max_right _ _)
  dsimp [sexticDeficitSecond]
  nlinarith [h₂, h3h, h4h, hv4]
end EHP
end
section
open Polynomial
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6
theorem cubicSliceTest_phase_expansion (n α β f g θ h : ℝ) :
    cubicSliceTest
      (Complex.exp (((n * θ + α : ℝ) : ℂ) * Complex.I))
      ((f : ℂ) * Complex.exp ((((n - 2) * θ + α : ℝ) : ℂ) * Complex.I))
      (g * Real.sin ((n - 3) * θ + α + β)) h = cubicPhaseTest n α β f g θ h := by
  let φ₀ := n * θ + α
  let φ₁ := (n - 2) * θ + α
  let E := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let J := (f : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
  have he : E.re = Real.cos φ₀ := Complex.exp_ofReal_mul_I_re φ₀
  have hi : E.im = Real.sin φ₀ := Complex.exp_ofReal_mul_I_im φ₀
  have hjr : J.re = f * Real.cos φ₁ := by
    simp only [J, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hji : J.im = f * Real.sin φ₁ := by
    simp only [J, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  have hphase : φ₀ - φ₁ = 2 * θ := by dsimp [φ₀, φ₁]; ring
  have hzre : (E * star J).re = f * Real.cos (2 * θ) := by
    rw [← hphase, Real.cos_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  have hzim : (E * star J).im = f * Real.sin (2 * θ) := by
    rw [← hphase, Real.sin_sub]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  change cubicSliceTest E J (g * Real.sin ((n - 3) * θ + α + β)) h = _
  simp only [cubicSliceTest, he, hi, hji, hzre, hzim, cubicPhaseTest, φ₀, φ₁]
  ring
theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    cubicPhaseTest n α β f g θ =
      sexticDeficit
        (g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2))
        (4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (4 * f * Real.cos (2 * θ)) := by
  funext h
  dsimp [cubicPhaseTest, sexticDeficit]
  ring
theorem cubicPhase_height_coeff_bounds (n α β f g θ : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) ≤ f ^ 2 ∧
    |4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β)| ≤ 4 * g ∧
    4 * f * Real.cos (2 * θ) ≤ 4 * f := by
  constructor
  · have hs : Real.sin (2 * θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ), sq_nonneg (Real.cos (2 * θ))]
    calc
      _ ≤ f ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (Real.sin ((n - 2) * θ + α))]) (sq_nonneg f)
      _ = _ := mul_one _
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * g)]
    calc
      4 * g * |Real.cos (n * θ + α)| * |Real.sin ((n - 3) * θ + α + β)| ≤
          (4 * g * 1) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * g := by ring
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * θ))
      (show 0 ≤ 4 * f by positivity)
end EHP
end
section
open scoped BigOperators
namespace EHP
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ sinTaylor n y) (hb : sinTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith
theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ cosTaylor n y) (hb : cosTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith
end EHP
end
section
namespace EHP
theorem pi_grid_center_error :
    |Real.pi / 256 - (314159265358979323846 : ℝ) / 25600000000000000000000| ≤
      1 / 10000000000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem sin_pi_div_256_enclosure :
    Real.sin (Real.pi / 256) ∈ Set.Icc
      ((14148120384212744 : ℝ) / 1152921504606846976)
      ((14148120384212745 : ℝ) / 1152921504606846976) := by
  apply sin_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
theorem cos_pi_div_256_enclosure :
    Real.cos (Real.pi / 256) ∈ Set.Icc
      ((1152834691737939371 : ℝ) / 1152921504606846976)
      ((1152834691737939372 : ℝ) / 1152921504606846976) := by
  apply cos_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
end EHP
end
section
open Inclusion
namespace EHP
def roundDyadicInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat lo.toRat prec).lb
        (IntervalDyadicReal.rat hi.toRat prec).ub
  | _, _ => .univ _
theorem roundDyadicInterval_correct (I : DInterval Dyadic) (prec : ℕ)
    (x : ℝ) (hx : x ∈ I) : x ∈ roundDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal x
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal x
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo : lo.toReal ∈ (IntervalDyadicReal.rat lo.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem lo.toRat prec
      have hhi : hi.toReal ∈ (IntervalDyadicReal.rat hi.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem hi.toRat prec
      exact DInterval.mem_Icc_of_le hlo hb.1 hb.2 hhi
end EHP
end
section
open Inclusion
namespace EHP
def sineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 14148120384212744 60)
    (Dyadic.ofIntWithPrec 14148120384212745 60)
def cosineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 1152834691737939371 60)
    (Dyadic.ofIntWithPrec 1152834691737939372 60)
theorem sineStepEnclosure_correct : Real.sin (Real.pi / 256) ∈ sineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert sin_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert sin_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
theorem cosineStepEnclosure_correct : Real.cos (Real.pi / 256) ∈ cosineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert cos_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert cos_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
def trigGrid : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => (.singleton 0, .singleton 1)
  | n + 1 =>
    let z := trigGrid n
    (roundDyadicInterval ((z.1.mul cosineStepEnclosure).add (z.2.mul sineStepEnclosure)) 60,
      roundDyadicInterval ((z.2.mul cosineStepEnclosure).sub (z.1.mul sineStepEnclosure)) 60)
theorem trigGrid_correct (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).1 ∧
    Real.cos ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, trigGrid]
    constructor
    · change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1
      norm_num [Dyadic.toReal]
    · change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
      change (1 : ℝ) = ((1 : ℚ) : ℝ)
      norm_num
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℝ) * Real.pi / 256 =
        (n : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
    rw [heq, Real.sin_add, Real.cos_add]
    exact ⟨roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem ih.1 cosineStepEnclosure_correct)
      (IntervalDyadicReal.mul_mem ih.2 sineStepEnclosure_correct)),
      roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ih.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ih.1 sineStepEnclosure_correct))⟩
end EHP
end
section
open Inclusion
namespace EHP
structure ComplexDyadicInterval where
  re : DInterval Dyadic
  im : DInterval Dyadic
namespace ComplexDyadicInterval
def Contains (I : ComplexDyadicInterval) (z : ℂ) : Prop := z.re ∈ I.re ∧ z.im ∈ I.im
def mul (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩
def conjugate (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re, I.im.neg⟩
theorem mul_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.mul J).Contains (z * w) := by
  simp only [Contains, mul, Complex.mul_re, Complex.mul_im]
  exact ⟨IntervalDyadicReal.sub_mem (IntervalDyadicReal.mul_mem hz.1 hw.1)
      (IntervalDyadicReal.mul_mem hz.2 hw.2),
    IntervalDyadicReal.add_mem (IntervalDyadicReal.mul_mem hz.1 hw.2)
      (IntervalDyadicReal.mul_mem hz.2 hw.1)⟩
theorem conjugate_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.conjugate.Contains (star z) :=
  ⟨hz.1, IntervalDyadicReal.neg_mem hz.2⟩
end ComplexDyadicInterval
end EHP
end
section
open Inclusion
namespace EHP
def rationalSqrtLower (x : ℚ) (prec : ℕ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) / (2 : ℚ) ^ prec
def rationalSqrtUpper (x : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec
theorem rationalSqrt_bounds (x : ℚ) (hx : 0 ≤ x) (prec : ℕ) :
    (rationalSqrtLower x prec : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (rationalSqrtUpper x prec : ℝ) := by
  let N := ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊
  let m := Nat.sqrt N
  let S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : (N : ℝ) ≤ (x : ℝ) * S ^ 2 := by
    have H : (N : ℚ) ≤ x * ((2 : ℚ) ^ prec) ^ 2 :=
      Nat.floor_le (mul_nonneg hx (sq_nonneg ((2 : ℚ) ^ prec)))
    have H' : ((N : ℚ) : ℝ) ≤ ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using H'
  have hN' : (x : ℝ) * S ^ 2 < (N : ℝ) + 1 := by
    have H : x * ((2 : ℚ) ^ prec) ^ 2 < (N : ℚ) + 1 :=
      Nat.lt_floor_add_one (x * ((2 : ℚ) ^ prec) ^ (2 : ℕ))
    have H' : ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := Rat.cast_lt.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one] using H'
  have hm : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hm' : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_succ_sqrt' N
  constructor
  · simp only [rationalSqrtLower, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    change (m : ℝ) / S ≤ Real.sqrt (x : ℝ)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    exact hm.trans hN
  · simp only [rationalSqrtUpper, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    change Real.sqrt (x : ℝ) ≤ ((m : ℝ) + 1) / S
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    exact hN'.le.trans hm'
def sqrtDyadicInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat (rationalSqrtLower (max 0 lo.toRat) prec) prec).lb
        (IntervalDyadicReal.rat (rationalSqrtUpper (max 0 hi.toRat) prec) prec).ub
  | _, _ => .univ _
theorem sqrt_nonnegative_clamp (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
theorem sqrtDyadicInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : Real.sqrt x ∈ sqrtDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo := (rationalSqrt_bounds (max 0 lo.toRat) (le_max_left _ _) prec).1
      have hhi := (rationalSqrt_bounds (max 0 hi.toRat) (le_max_left _ _) prec).2
      have hmaxlo : Real.sqrt ((max 0 lo.toRat : ℚ) : ℝ) = Real.sqrt lo.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      have hmaxhi : Real.sqrt ((max 0 hi.toRat : ℚ) : ℝ) = Real.sqrt hi.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      rw [hmaxlo] at hlo
      rw [hmaxhi] at hhi
      have hl := hlo.trans (Real.sqrt_le_sqrt hb.1)
      have hh := (Real.sqrt_le_sqrt hb.2).trans hhi
      exact DInterval.mem_Icc_of_le
        (IntervalDyadicReal.ratCast_mem (rationalSqrtLower (max 0 lo.toRat) prec) prec)
        hl hh
        (IntervalDyadicReal.ratCast_mem (rationalSqrtUpper (max 0 hi.toRat) prec) prec)
end EHP
end
section
open Inclusion
namespace EHP
def positiveInverseInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      if 0 < lo.toRat then
        .Icc (IntervalDyadicReal.rat hi.toRat⁻¹ prec).lb
          (IntervalDyadicReal.rat lo.toRat⁻¹ prec).ub
      else .univ _
  | _, _ => .univ _
theorem positiveInverseInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : x⁻¹ ∈ positiveInverseInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      dsimp only [positiveInverseInterval]
      split_ifs with hpos
      · have hlo : 0 < lo.toReal := Rat.cast_pos.mpr hpos
        have hxpos : 0 < x := hlo.trans_le hb.1
        have hlow : ((hi.toRat⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hxpos hb.2
        have hupp : x⁻¹ ≤ ((lo.toRat⁻¹ : ℚ) : ℝ) := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hlo hb.1
        exact DInterval.mem_Icc_of_le
          (IntervalDyadicReal.ratCast_mem hi.toRat⁻¹ prec) hlow hupp
          (IntervalDyadicReal.ratCast_mem lo.toRat⁻¹ prec)
      · exact DInterval.mem_map_univ Dyadic.toReal _
end EHP
end
section
open Inclusion
namespace EHP.ComplexDyadicInterval
def add (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.add J.re, I.im.add J.im⟩
def sub (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.sub J.re, I.im.sub J.im⟩
def neg (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re.neg, I.im.neg⟩
def real (I : DInterval Dyadic) : ComplexDyadicInterval := ⟨I, .singleton 0⟩
def scale (I : ComplexDyadicInterval) (a : DInterval Dyadic) : ComplexDyadicInterval :=
  ⟨a.mul I.re, a.mul I.im⟩
def norm (I : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval ((I.re.pow 2).add (I.im.pow 2)) prec
theorem add_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.add J).Contains (z + w) :=
  ⟨IntervalDyadicReal.add_mem hz.1 hw.1, IntervalDyadicReal.add_mem hz.2 hw.2⟩
theorem sub_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.sub J).Contains (z - w) :=
  ⟨IntervalDyadicReal.sub_mem hz.1 hw.1, IntervalDyadicReal.sub_mem hz.2 hw.2⟩
theorem neg_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.neg.Contains (-z) :=
  ⟨IntervalDyadicReal.neg_mem hz.1, IntervalDyadicReal.neg_mem hz.2⟩
theorem real_correct (I : DInterval Dyadic) (x : ℝ) (hx : x ∈ I) :
    (real I).Contains (x : ℂ) := by
  refine ⟨hx, ?_⟩
  change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
  convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1 <;> norm_num [Dyadic.toReal]
theorem parts_correct (I J : DInterval Dyadic) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
    (ComplexDyadicInterval.mk I J).Contains ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simpa only [Contains, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, sub_zero, add_zero, zero_add] using And.intro hx hy
theorem scale_correct (I : ComplexDyadicInterval) (J : DInterval Dyadic) (z : ℂ) (x : ℝ)
    (hz : I.Contains z) (hx : x ∈ J) : (I.scale J).Contains ((x : ℂ) * z) := by
  simpa only [Contains, scale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
    And.intro (IntervalDyadicReal.mul_mem hx hz.1) (IntervalDyadicReal.mul_mem hx hz.2)
theorem norm_correct (I : ComplexDyadicInterval) (z : ℂ) (hz : I.Contains z) (prec : ℕ) :
    ‖z‖ ∈ I.norm prec := by
  have H := sqrtDyadicInterval_correct ((I.re.pow 2).add (I.im.pow 2)) prec
    (z.re ^ 2 + z.im ^ 2)
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.pow_mem 2 hz.1)
      (IntervalDyadicReal.pow_mem 2 hz.2))
  have hs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm
  rw [hs, Real.sqrt_sq (norm_nonneg z)] at H
  exact H
end EHP.ComplexDyadicInterval
end
section
open Inclusion
namespace EHP
def dyadicEnclosureCheck (I : DInterval Dyadic) (lo hi : Dyadic) : Bool :=
  match I.lb, I.ub with
  | some a, some b => decide (lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat)
  | _, _ => false
theorem dyadicEnclosureCheck_sound (I : DInterval Dyadic) (lo hi : Dyadic)
    (hcheck : dyadicEnclosureCheck I lo hi = true) (x : ℝ) (hx : x ∈ I) :
    x ∈ (DInterval.Icc lo hi : DInterval Dyadic) := by
  rcases I with ⟨a, b⟩
  cases a with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe a =>
    cases b with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe b =>
      have hab : a.toReal ≤ x ∧ x ≤ b.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hc : lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat := of_decide_eq_true hcheck
      exact DInterval.mem_map_Icc Dyadic.toReal
        ((Rat.cast_le.mpr hc.1).trans hab.1) (hab.2.trans (Rat.cast_le.mpr hc.2))
def intervalEnclosureCheck (I J : DInterval Dyadic) : Bool :=
  match J.lb, J.ub with
  | some lo, some hi => dyadicEnclosureCheck I lo hi
  | _, _ => false
theorem intervalEnclosureCheck_sound (I J : DInterval Dyadic)
    (hcheck : intervalEnclosureCheck I J = true) (x : ℝ) (hx : x ∈ I) : x ∈ J := by
  rcases J with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe lo =>
    cases hi with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe hi => exact dyadicEnclosureCheck_sound I lo hi hcheck x hx
end EHP
end
section
open Inclusion
namespace EHP
def trigWitnessStepCheck (a b : DInterval Dyadic × DInterval Dyadic) : Bool :=
  intervalEnclosureCheck ((a.1.mul cosineStepEnclosure).add (a.2.mul sineStepEnclosure)) b.1 &&
  intervalEnclosureCheck ((a.2.mul cosineStepEnclosure).sub (a.1.mul sineStepEnclosure)) b.2
def TrigWitnessValid (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic) : Prop :=
  Real.sin ((k : ℝ) * Real.pi / 256) ∈ a.1 ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ∈ a.2
theorem trigWitness_step (k : ℕ) (a b : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid k a) (hcheck : trigWitnessStepCheck a b = true) :
    TrigWitnessValid (k + 1) b := by
  simp only [trigWitnessStepCheck, Bool.and_eq_true] at hcheck
  have heq : ((k + 1 : ℕ) : ℝ) * Real.pi / 256 =
      (k : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
  unfold TrigWitnessValid
  rw [heq, Real.sin_add, Real.cos_add]
  exact ⟨intervalEnclosureCheck_sound _ _ hcheck.1 _
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem ha.1 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.2 sineStepEnclosure_correct)),
    intervalEnclosureCheck_sound _ _ hcheck.2 _
      (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ha.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.1 sineStepEnclosure_correct))⟩
theorem trigWitness_zero : TrigWitnessValid 0 (.singleton 0, .singleton 1) := by
  exact trigGrid_correct 0
theorem complex_exp_from_trigWitness (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid (k % 512) a) :
    (ComplexDyadicInterval.mk a.2 a.1).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ a.2 ∧ _ ∈ a.1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨ha.2, ha.1⟩
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te000 : DInterval Dyadic × DInterval Dyadic := (.singleton 0, .singleton 1)
theorem tv000 : TrigWitnessValid 0 te000 := trigWitness_zero
def te001 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384212744 60) (dP 14148120384212745 60)), (.Icc (dP 1152834691737939371 60) (dP 1152834691737939372 60)))
theorem tv001 : TrigWitnessValid 1 te001 :=
  trigWitness_step 0 te000 te001 tv000 (by decide +kernel : trigWitnessStepCheck te000 te001 = true)
def te002 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113536502 60) (dP 28294110113536506 60)), (.Icc (dP 1152574266204915291 60) (dP 1152574266204915295 60)))
theorem tv002 : TrigWitnessValid 2 te002 :=
  trigWitness_step 1 te001 te002 tv001 (by decide +kernel : trigWitnessStepCheck te001 te002 = true)
def te003 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853951077 60) (dP 42435838853951084 60)), (.Icc (dP 1152140267226902090 60) (dP 1152140267226902097 60)))
theorem tv003 : TrigWitnessValid 3 te003 :=
  trigWitness_step 2 te002 te003 tv002 (by decide +kernel : trigWitnessStepCheck te002 te003 = true)
def te004 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913125529 60) (dP 56571176913125539 60)), (.Icc (dP 1151532760162549484 60) (dP 1151532760162549494 60)))
theorem tv004 : TrigWitnessValid 4 te004 :=
  trigWitness_step 3 te003 te004 tv003 (by decide +kernel : trigWitnessStepCheck te003 te004 = true)
def te005 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561142007 60) (dP 70697995561142020 60)), (.Icc (dP 1150751836500186776 60) (dP 1150751836500186789 60)))
theorem tv005 : TrigWitnessValid 5 te005 :=
  trigWitness_step 4 te004 te005 tv004 (by decide +kernel : trigWitnessStepCheck te004 te005 = true)
def te006 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351074642 60) (dP 84814167351074659 60)), (.Icc (dP 1149797613844045057 60) (dP 1149797613844045073 60)))
theorem tv006 : TrigWitnessValid 6 te006 :=
  trigWitness_step 5 te005 te006 tv005 (by decide +kernel : trigWitnessStepCheck te005 te006 = true)
def te007 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439375231 60) (dP 98917566439375251 60)), (.Icc (dP 1148670235896546434 60) (dP 1148670235896546453 60)))
theorem tv007 : TrigWitnessValid 7 te007 :=
  trigWitness_step 6 te006 te007 tv006 (by decide +kernel : trigWitnessStepCheck te006 te007 = true)
def te008 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906017455 60) (dP 113006068906017478 60)), (.Icc (dP 1147369872436662978 60) (dP 1147369872436663000 60)))
theorem tv008 : TrigWitnessValid 8 te008 :=
  trigWitness_step 7 te007 te008 tv007 (by decide +kernel : trigWitnessStepCheck te007 te008 = true)
def te009 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074351422 60) (dP 127077553074351448 60)), (.Icc (dP 1145896719294348635 60) (dP 1145896719294348660 60)))
theorem tv009 : TrigWitnessValid 9 te009 :=
  trigWitness_step 8 te008 te009 tv008 (by decide +kernel : trigWitnessStepCheck te008 te009 = true)
def te010 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830620368 60) (dP 141129899830620397 60)), (.Icc (dP 1144250998321047955 60) (dP 1144250998321047983 60)))
theorem tv010 : TrigWitnessValid 10 te010 :=
  trigWitness_step 9 te009 te010 tv009 (by decide +kernel : trigWitnessStepCheck te009 te010 = true)
def te011 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943091393 60) (dP 155160992943091425 60)), (.Icc (dP 1142432957356286079 60) (dP 1142432957356286111 60)))
theorem tv011 : TrigWitnessValid 11 te011 :=
  trigWitness_step 10 te010 te011 tv010 (by decide +kernel : trigWitnessStepCheck te010 te011 = true)
def te012 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380752174 60) (dP 169168719380752209 60)), (.Icc (dP 1140442870190345020 60) (dP 1140442870190345055 60)))
theorem tv012 : TrigWitnessValid 12 te012 :=
  trigWitness_step 11 te011 te012 tv011 (by decide +kernel : trigWitnessStepCheck te011 te012 = true)
def te013 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631525666 60) (dP 183150969631525706 60)), (.Icc (dP 1138281036523031853 60) (dP 1138281036523031892 60)))
theorem tv013 : TrigWitnessValid 13 te013 :=
  trigWitness_step 12 te012 te013 tv012 (by decide +kernel : trigWitnessStepCheck te012 te013 = true)
def te014 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019954863 60) (dP 197105638019954907 60)), (.Icc (dP 1135947781918545026 60) (dP 1135947781918545069 60)))
theorem tv014 : TrigWitnessValid 14 te014 :=
  trigWitness_step 13 te013 te014 tv013 (by decide +kernel : trigWitnessStepCheck te013 te014 = true)
def te015 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024309771 60) (dP 211030623024309819 60)), (.Icc (dP 1133443457756445590 60) (dP 1133443457756445636 60)))
theorem tv015 : TrigWitnessValid 15 te015 :=
  trigWitness_step 14 te014 te015 tv014 (by decide +kernel : trigWitnessStepCheck te014 te015 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te016 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593068854 60) (dP 224923827593068906 60)), (.Icc (dP 1130768441178740729 60) (dP 1130768441178740778 60)))
theorem tv016 : TrigWitnessValid 16 te016 :=
  trigWitness_step 15 te015 te016 tv015 (by decide +kernel : trigWitnessStepCheck te015 te016 = true)
def te017 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460727281 60) (dP 238783159460727336 60)), (.Icc (dP 1127923135033087560 60) (dP 1127923135033087613 60)))
theorem tv017 : TrigWitnessValid 17 te017 :=
  trigWitness_step 16 te016 te017 tv016 (by decide +kernel : trigWitnessStepCheck te016 te017 = true)
def te018 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462884411 60) (dP 252606531462884469 60)), (.Icc (dP 1124907967812125762 60) (dP 1124907967812125819 60)))
theorem tv018 : TrigWitnessValid 18 te018 :=
  trigWitness_step 17 te017 te018 tv017 (by decide +kernel : trigWitnessStepCheck te017 te018 = true)
def te019 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850563076 60) (dP 266391861850563139 60)), (.Icc (dP 1121723393588948154 60) (dP 1121723393588948215 60)))
theorem tv019 : TrigWitnessValid 19 te019 :=
  trigWitness_step 18 te018 te019 tv018 (by decide +kernel : trigWitnessStepCheck te018 te019 = true)
def te020 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603713323 60) (dP 280137074603713391 60)), (.Icc (dP 1118369891948718961 60) (dP 1118369891948719026 60)))
theorem tv020 : TrigWitnessValid 20 te020 :=
  trigWitness_step 19 te019 te020 tv019 (by decide +kernel : trigWitnessStepCheck te019 te020 = true)
def te021 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743853394 60) (dP 293840099743853466 60)), (.Icc (dP 1114847967916450054 60) (dP 1114847967916450123 60)))
theorem tv021 : TrigWitnessValid 21 te021 :=
  trigWitness_step 20 te020 te021 tv020 (by decide +kernel : trigWitnessStepCheck te020 te021 = true)
def te022 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645800872 60) (dP 307498873645800948 60)), (.Icc (dP 1111158151880946038 60) (dP 1111158151880946111 60)))
theorem tv022 : TrigWitnessValid 22 te022 :=
  trigWitness_step 21 te021 te022 tv021 (by decide +kernel : trigWitnessStepCheck te021 te022 = true)
def te023 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348447042 60) (dP 321111339348447122 60)), (.Icc (dP 1107300999514929650 60) (dP 1107300999514929727 60)))
theorem tv023 : TrigWitnessValid 23 te023 :=
  trigWitness_step 22 te022 te023 tv022 (by decide +kernel : trigWitnessStepCheck te022 te023 = true)
def te024 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864527669 60) (dP 334675446864527753 60)), (.Icc (dP 1103277091691359490 60) (dP 1103277091691359571 60)))
theorem tv024 : TrigWitnessValid 24 te024 :=
  trigWitness_step 23 te023 te024 tv023 (by decide +kernel : trigWitnessStepCheck te023 te024 = true)
def te025 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489343540 60) (dP 348189153489343629 60)), (.Icc (dP 1099087034395952692 60) (dP 1099087034395952778 60)))
theorem tv025 : TrigWitnessValid 25 te025 :=
  trigWitness_step 24 te024 te025 tv024 (by decide +kernel : trigWitnessStepCheck te024 te025 = true)
def te026 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108384278 60) (dP 361650424108384371 60)), (.Icc (dP 1094731458635925702 60) (dP 1094731458635925793 60)))
theorem tv026 : TrigWitnessValid 26 te026 :=
  trigWitness_step 25 te025 te026 tv025 (by decide +kernel : trigWitnessStepCheck te025 te026 = true)
def te027 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503809100 60) (dP 375057231503809197 60)), (.Icc (dP 1090211020344966914 60) (dP 1090211020344967009 60)))
theorem tv027 : TrigWitnessValid 27 te027 :=
  trigWitness_step 26 te026 te027 tv026 (by decide +kernel : trigWitnessStepCheck te026 te027 = true)
def te028 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659738367 60) (dP 388407556659738470 60)), (.Icc (dP 1085526400284455466 60) (dP 1085526400284455566 60)))
theorem tv028 : TrigWitnessValid 28 te028 :=
  trigWitness_step 27 te027 te028 tv027 (by decide +kernel : trigWitnessStepCheck te027 te028 = true)
def te029 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066309953 60) (dP 401699389066310061 60)), (.Icc (dP 1080678303940941085 60) (dP 1080678303940941190 60)))
theorem tv029 : TrigWitnessValid 29 te029 :=
  trigWitness_step 28 te028 te029 tv028 (by decide +kernel : trigWitnessStepCheck te028 te029 = true)
def te030 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022454630 60) (dP 414930727022454742 60)), (.Icc (dP 1075667461419900405 60) (dP 1075667461419900515 60)))
theorem tv030 : TrigWitnessValid 30 te030 :=
  trigWitness_step 29 te029 te030 tv029 (by decide +kernel : trigWitnessStepCheck te029 te030 = true)
def te031 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937344888 60) (dP 428099577937345004 60)), (.Icc (dP 1070494627335785768 60) (dP 1070494627335785882 60)))
theorem tv031 : TrigWitnessValid 31 te031 :=
  trigWitness_step 30 te030 te031 tv030 (by decide +kernel : trigWitnessStepCheck te030 te031 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te032 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630471785 60) (dP 441203958630471906 60)), (.Icc (dP 1065160580698383061 60) (dP 1065160580698383180 60)))
theorem tv032 : TrigWitnessValid 32 te032 :=
  trigWitness_step 31 te031 te032 tv031 (by decide +kernel : trigWitnessStepCheck te031 te032 = true)
def te033 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630304637 60) (dP 454241895630304763 60)), (.Icc (dP 1059666124795495712 60) (dP 1059666124795495836 60)))
theorem tv033 : TrigWitnessValid 33 te033 :=
  trigWitness_step 32 te032 te033 tv032 (by decide +kernel : trigWitnessStepCheck te032 te033 = true)
def te034 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471488570 60) (dP 467211425471488701 60)), (.Icc (dP 1054012087071972499 60) (dP 1054012087071972628 60)))
theorem tv034 : TrigWitnessValid 34 te034 :=
  trigWitness_step 33 te033 te034 tv033 (by decide +kernel : trigWitnessStepCheck te033 te034 = true)
def te035 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990535183 60) (dP 480110594990535318 60)), (.Icc (dP 1048199319005097398 60) (dP 1048199319005097532 60)))
theorem tv035 : TrigWitnessValid 35 te035 :=
  trigWitness_step 34 te034 te035 tv034 (by decide +kernel : trigWitnessStepCheck te034 te035 = true)
def te036 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619961781 60) (dP 492937461619961920 60)), (.Icc (dP 1042228695976360240 60) (dP 1042228695976360379 60)))
theorem tv036 : TrigWitnessValid 36 te036 :=
  trigWitness_step 35 te035 te036 tv035 (by decide +kernel : trigWitnessStepCheck te035 te036 = true)
def te037 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680834896 60) (dP 505690093680835039 60)), (.Icc (dP 1036101117139627476 60) (dP 1036101117139627619 60)))
theorem tv037 : TrigWitnessValid 37 te037 :=
  trigWitness_step 36 te036 te037 tv036 (by decide +kernel : trigWitnessStepCheck te036 te037 = true)
def te038 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673674027 60) (dP 518366570673674175 60)), (.Icc (dP 1029817505285732910 60) (dP 1029817505285733058 60)))
theorem tv038 : TrigWitnessValid 38 te038 :=
  trigWitness_step 37 te037 te038 tv037 (by decide +kernel : trigWitnessStepCheck te037 te038 = true)
def te039 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567671800 60) (dP 530964983567671953 60)), (.Icc (dP 1023378806703508799 60) (dP 1023378806703508952 60)))
theorem tv039 : TrigWitnessValid 39 te039 :=
  trigWitness_step 38 te038 te039 tv038 (by decide +kernel : trigWitnessStepCheck te038 te039 = true)
def te040 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088186983 60) (dP 543483435088187142 60)), (.Icc (dP 1016785991037278231 60) (dP 1016785991037278389 60)))
theorem tv040 : TrigWitnessValid 40 te040 :=
  trigWitness_step 39 te039 te040 tv039 (by decide +kernel : trigWitnessStepCheck te039 te040 = true)
def te041 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002467070 60) (dP 555920040002467235 60)), (.Icc (dP 1010040051140830259 60) (dP 1010040051140830421 60)))
theorem tv041 : TrigWitnessValid 41 te041 :=
  trigWitness_step 40 te040 te041 tv040 (by decide +kernel : trigWitnessStepCheck te040 te041 = true)
def te042 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403557399 60) (dP 568272925403557570 60)), (.Icc (dP 1003142002927899770 60) (dP 1003142002927899936 60)))
theorem tv042 : TrigWitnessValid 42 te042 :=
  trigWitness_step 41 te041 te042 tv041 (by decide +kernel : trigWitnessStepCheck te041 te042 = true)
def te043 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992354050 60) (dP 580540230992354226 60)), (.Icc (dP 996092885219174615 60) (dP 996092885219174787 60)))
theorem tv043 : TrigWitnessValid 43 te043 :=
  trigWitness_step 42 te042 te043 tv042 (by decide +kernel : trigWitnessStepCheck te042 te043 = true)
def te044 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357758045 60) (dP 592720109357758227 60)), (.Icc (dP 988893759585853037 60) (dP 988893759585853215 60)))
theorem tv044 : TrigWitnessValid 44 te044 :=
  trigWitness_step 43 te043 te044 tv043 (by decide +kernel : trigWitnessStepCheck te043 te044 = true)
def te045 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254888669 60) (dP 604810726254888857 60)), (.Icc (dP 981545710189774949 60) (dP 981545710189775132 60)))
theorem tv045 : TrigWitnessValid 45 te045 :=
  trigWitness_step 44 te044 te045 tv044 (by decide +kernel : trigWitnessStepCheck te044 te045 = true)
def te046 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881313997 60) (dP 616810260881314191 60)), (.Icc (dP 974049843620151149 60) (dP 974049843620151338 60)))
theorem tv046 : TrigWitnessValid 46 te046 :=
  trigWitness_step 45 te045 te046 tv045 (by decide +kernel : trigWitnessStepCheck te045 te046 = true)
def te047 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151257048 60) (dP 628716906151257248 60)), (.Icc (dP 966407288726915060 60) (dP 966407288726915255 60)))
theorem tv047 : TrigWitnessValid 47 te047 :=
  trigWitness_step 46 te046 te047 tv046 (by decide +kernel : trigWitnessStepCheck te046 te047 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te048 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967736251 60) (dP 640528868967736457 60)), (.Icc (dP 958619196450722076 60) (dP 958619196450722276 60)))
theorem tv048 : TrigWitnessValid 48 te048 :=
  trigWitness_step 47 te047 te048 tv047 (by decide +kernel : trigWitnessStepCheck te047 te048 = true)
def te049 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492599258 60) (dP 652244370492599470 60)), (.Icc (dP 950686739649622137 60) (dP 950686739649622343 60)))
theorem tv049 : TrigWitnessValid 49 te049 :=
  trigWitness_step 48 te048 te049 tv048 (by decide +kernel : trigWitnessStepCheck te048 te049 = true)
def te050 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414409427 60) (dP 663861646414409644 60)), (.Icc (dP 942611112922431620 60) (dP 942611112922431832 60)))
theorem tv050 : TrigWitnessValid 50 te050 :=
  trigWitness_step 49 te049 te050 tv049 (by decide +kernel : trigWitnessStepCheck te049 te050 = true)
def te051 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214144631 60) (dP 675378947214144854 60)), (.Icc (dP 934393532428831149 60) (dP 934393532428831367 60)))
theorem tv051 : TrigWitnessValid 51 te051 :=
  trigWitness_step 50 te050 te051 tv050 (by decide +kernel : trigWitnessStepCheck te050 te051 = true)
def te052 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428668393 60) (dP 686794538428668621 60)), (.Icc (dP 926035235706216425 60) (dP 926035235706216649 60)))
theorem tv052 : TrigWitnessValid 52 te052 :=
  trigWitness_step 51 te051 te052 tv051 (by decide +kernel : trigWitnessStepCheck te051 te052 = true)
def te053 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911933649 60) (dP 698106700911933883 60)), (.Icc (dP 917537481483329641 60) (dP 917537481483329872 60)))
theorem tv053 : TrigWitnessValid 53 te053 :=
  trigWitness_step 52 te052 te053 tv052 (by decide +kernel : trigWitnessStepCheck te052 te053 = true)
def te054 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093879823 60) (dP 709313731093880064 60)), (.Icc (dP 908901549490699568 60) (dP 908901549490699806 60)))
theorem tv054 : TrigWitnessValid 54 te054 :=
  trigWitness_step 53 te053 te054 tv053 (by decide +kernel : trigWitnessStepCheck te053 te054 = true)
def te055 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236984212 60) (dP 720413941236984460 60)), (.Icc (dP 900128740267918842 60) (dP 900128740267919086 60)))
theorem tv055 : TrigWitnessValid 55 te055 :=
  trigWitness_step 54 te054 te055 tv054 (by decide +kernel : trigWitnessStepCheck te054 te055 = true)
def te056 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690429045 60) (dP 731405659690429300 60)), (.Icc (dP 891220374967787485 60) (dP 891220374967787735 60)))
theorem tv056 : TrigWitnessValid 56 te056 :=
  trigWitness_step 55 te055 te056 tv055 (by decide +kernel : trigWitnessStepCheck te055 te056 = true)
def te057 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141845952 60) (dP 742287231141846214 60)), (.Icc (dP 882177795157352154 60) (dP 882177795157352411 60)))
theorem tv057 : TrigWitnessValid 57 te057 :=
  trigWitness_step 56 te056 te057 tv056 (by decide +kernel : trigWitnessStepCheck te056 te057 = true)
def te058 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866599915 60) (dP 753057016866600184 60)), (.Icc (dP 873002362615871077 60) (dP 873002362615871341 60)))
theorem tv058 : TrigWitnessValid 58 te058 :=
  trigWitness_step 57 te057 te058 tv057 (by decide +kernel : trigWitnessStepCheck te057 te058 = true)
def te059 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974575172 60) (dP 763713394974575447 60)), (.Icc (dP 863695459129735109 60) (dP 863695459129735380 60)))
theorem tv059 : TrigWitnessValid 59 te059 :=
  trigWitness_step 58 te058 te059 tv058 (by decide +kernel : trigWitnessStepCheck te058 te059 = true)
def te060 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654425900 60) (dP 774254760654426181 60)), (.Icc (dP 854258486284375781 60) (dP 854258486284376058 60)))
theorem tv060 : TrigWitnessValid 60 te060 :=
  trigWitness_step 59 te059 te060 tv059 (by decide +kernel : trigWitnessStepCheck te059 te060 = true)
def te061 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415254904 60) (dP 784679526415255192 60)), (.Icc (dP 844692865253191689 60) (dP 844692865253191973 60)))
theorem tv061 : TrigWitnessValid 61 te061 :=
  trigWitness_step 60 te060 te061 tv060 (by decide +kernel : trigWitnessStepCheck te060 te061 = true)
def te062 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325683905 60) (dP 794986122325684200 60)), (.Icc (dP 835000036583525010 60) (dP 835000036583525300 60)))
theorem tv062 : TrigWitnessValid 62 te062 :=
  trigWitness_step 61 te061 te062 tv061 (by decide +kernel : trigWitnessStepCheck te061 te062 = true)
def te063 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250279432 60) (dP 805172996250279734 60)), (.Icc (dP 825181459979720369 60) (dP 825181459979720667 60)))
theorem tv063 : TrigWitnessValid 63 te063 :=
  trigWitness_step 62 te062 te063 tv062 (by decide +kernel : trigWitnessStepCheck te062 te063 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te064 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083298707 60) (dP 815238614083299017 60)), (.Icc (dP 815238614083298737 60) (dP 815238614083299043 60)))
theorem tv064 : TrigWitnessValid 64 te064 :=
  trigWitness_step 63 te063 te064 tv063 (by decide +kernel : trigWitnessStepCheck te063 te064 = true)
def te065 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979720331 60) (dP 825181459979720649 60)), (.Icc (dP 805172996250279454 60) (dP 805172996250279767 60)))
theorem tv065 : TrigWitnessValid 65 te065 :=
  trigWitness_step 64 te064 te065 tv064 (by decide +kernel : trigWitnessStepCheck te064 te065 = true)
def te066 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583524964 60) (dP 835000036583525289 60)), (.Icc (dP 794986122325683919 60) (dP 794986122325684240 60)))
theorem tv066 : TrigWitnessValid 66 te066 :=
  trigWitness_step 65 te065 te066 tv065 (by decide +kernel : trigWitnessStepCheck te065 te066 = true)
def te067 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253191636 60) (dP 844692865253191968 60)), (.Icc (dP 784679526415254911 60) (dP 784679526415255240 60)))
theorem tv067 : TrigWitnessValid 67 te067 :=
  trigWitness_step 66 te066 te067 tv066 (by decide +kernel : trigWitnessStepCheck te066 te067 = true)
def te068 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284375722 60) (dP 854258486284376060 60)), (.Icc (dP 774254760654425900 60) (dP 774254760654426236 60)))
theorem tv068 : TrigWitnessValid 68 te068 :=
  trigWitness_step 67 te067 te068 tv067 (by decide +kernel : trigWitnessStepCheck te067 te068 = true)
def te069 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129735043 60) (dP 863695459129735389 60)), (.Icc (dP 763713394974575165 60) (dP 763713394974575509 60)))
theorem tv069 : TrigWitnessValid 69 te069 :=
  trigWitness_step 68 te068 te069 tv068 (by decide +kernel : trigWitnessStepCheck te068 te069 = true)
def te070 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615871004 60) (dP 873002362615871357 60)), (.Icc (dP 753057016866599902 60) (dP 753057016866600253 60)))
theorem tv070 : TrigWitnessValid 70 te070 :=
  trigWitness_step 69 te069 te070 tv069 (by decide +kernel : trigWitnessStepCheck te069 te070 = true)
def te071 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157352073 60) (dP 882177795157352434 60)), (.Icc (dP 742287231141845932 60) (dP 742287231141846290 60)))
theorem tv071 : TrigWitnessValid 71 te071 :=
  trigWitness_step 70 te070 te071 tv070 (by decide +kernel : trigWitnessStepCheck te070 te071 = true)
def te072 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967787397 60) (dP 891220374967787766 60)), (.Icc (dP 731405659690429018 60) (dP 731405659690429384 60)))
theorem tv072 : TrigWitnessValid 72 te072 :=
  trigWitness_step 71 te071 te072 tv071 (by decide +kernel : trigWitnessStepCheck te071 te072 = true)
def te073 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267918747 60) (dP 900128740267919124 60)), (.Icc (dP 720413941236984177 60) (dP 720413941236984552 60)))
theorem tv073 : TrigWitnessValid 73 te073 :=
  trigWitness_step 72 te072 te073 tv072 (by decide +kernel : trigWitnessStepCheck te072 te073 = true)
def te074 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490699465 60) (dP 908901549490699851 60)), (.Icc (dP 709313731093879780 60) (dP 709313731093880164 60)))
theorem tv074 : TrigWitnessValid 74 te074 :=
  trigWitness_step 73 te073 te074 tv073 (by decide +kernel : trigWitnessStepCheck te073 te074 = true)
def te075 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483329530 60) (dP 917537481483329924 60)), (.Icc (dP 698106700911933598 60) (dP 698106700911933990 60)))
theorem tv075 : TrigWitnessValid 75 te075 :=
  trigWitness_step 74 te074 te075 tv074 (by decide +kernel : trigWitnessStepCheck te074 te075 = true)
def te076 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706216306 60) (dP 926035235706216708 60)), (.Icc (dP 686794538428668334 60) (dP 686794538428668735 60)))
theorem tv076 : TrigWitnessValid 76 te076 :=
  trigWitness_step 75 te075 te076 tv075 (by decide +kernel : trigWitnessStepCheck te075 te076 = true)
def te077 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428831023 60) (dP 934393532428831433 60)), (.Icc (dP 675378947214144565 60) (dP 675378947214144975 60)))
theorem tv077 : TrigWitnessValid 77 te077 :=
  trigWitness_step 76 te076 te077 tv076 (by decide +kernel : trigWitnessStepCheck te076 te077 = true)
def te078 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922431486 60) (dP 942611112922431905 60)), (.Icc (dP 663861646414409354 60) (dP 663861646414409772 60)))
theorem tv078 : TrigWitnessValid 78 te078 :=
  trigWitness_step 77 te077 te078 tv077 (by decide +kernel : trigWitnessStepCheck te077 te078 = true)
def te079 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621996 60) (dP 950686739649622423 60)), (.Icc (dP 652244370492599179 60) (dP 652244370492599606 60)))
theorem tv079 : TrigWitnessValid 79 te079 :=
  trigWitness_step 78 te078 te079 tv078 (by decide +kernel : trigWitnessStepCheck te078 te079 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te080 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721928 60) (dP 958619196450722364 60)), (.Icc (dP 640528868967736165 60) (dP 640528868967736600 60)))
theorem tv080 : TrigWitnessValid 80 te080 :=
  trigWitness_step 79 te079 te080 tv079 (by decide +kernel : trigWitnessStepCheck te079 te080 = true)
def te081 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914905 60) (dP 966407288726915349 60)), (.Icc (dP 628716906151256955 60) (dP 628716906151257399 60)))
theorem tv081 : TrigWitnessValid 81 te081 :=
  trigWitness_step 80 te080 te081 tv080 (by decide +kernel : trigWitnessStepCheck te080 te081 = true)
def te082 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150987 60) (dP 974049843620151439 60)), (.Icc (dP 616810260881313897 60) (dP 616810260881314350 60)))
theorem tv082 : TrigWitnessValid 82 te082 :=
  trigWitness_step 81 te081 te082 tv081 (by decide +kernel : trigWitnessStepCheck te081 te082 = true)
def te083 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774779 60) (dP 981545710189775240 60)), (.Icc (dP 604810726254888561 60) (dP 604810726254889023 60)))
theorem tv083 : TrigWitnessValid 83 te083 :=
  trigWitness_step 82 te082 te083 tv082 (by decide +kernel : trigWitnessStepCheck te082 te083 = true)
def te084 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852860 60) (dP 988893759585853330 60)), (.Icc (dP 592720109357757929 60) (dP 592720109357758401 60)))
theorem tv084 : TrigWitnessValid 84 te084 :=
  trigWitness_step 83 te083 te084 tv083 (by decide +kernel : trigWitnessStepCheck te083 te084 = true)
def te085 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219174431 60) (dP 996092885219174909 60)), (.Icc (dP 580540230992353926 60) (dP 580540230992354408 60)))
theorem tv085 : TrigWitnessValid 85 te085 :=
  trigWitness_step 84 te084 te085 tv084 (by decide +kernel : trigWitnessStepCheck te084 te085 = true)
def te086 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927899578 60) (dP 1003142002927900065 60)), (.Icc (dP 568272925403557268 60) (dP 568272925403557759 60)))
theorem tv086 : TrigWitnessValid 86 te086 :=
  trigWitness_step 85 te085 te086 tv085 (by decide +kernel : trigWitnessStepCheck te085 te086 = true)
def te087 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140830060 60) (dP 1010040051140830556 60)), (.Icc (dP 555920040002466931 60) (dP 555920040002467431 60)))
theorem tv087 : TrigWitnessValid 87 te087 :=
  trigWitness_step 86 te086 te087 tv086 (by decide +kernel : trigWitnessStepCheck te086 te087 = true)
def te088 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037278026 60) (dP 1016785991037278531 60)), (.Icc (dP 543483435088186836 60) (dP 543483435088187346 60)))
theorem tv088 : TrigWitnessValid 88 te088 :=
  trigWitness_step 87 te087 te088 tv087 (by decide +kernel : trigWitnessStepCheck te087 te088 = true)
def te089 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703508587 60) (dP 1023378806703509101 60)), (.Icc (dP 530964983567671645 60) (dP 530964983567672165 60)))
theorem tv089 : TrigWitnessValid 89 te089 :=
  trigWitness_step 88 te088 te089 tv088 (by decide +kernel : trigWitnessStepCheck te088 te089 = true)
def te090 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732690 60) (dP 1029817505285733214 60)), (.Icc (dP 518366570673673865 60) (dP 518366570673674395 60)))
theorem tv090 : TrigWitnessValid 90 te090 :=
  trigWitness_step 89 te089 te090 tv089 (by decide +kernel : trigWitnessStepCheck te089 te090 = true)
def te091 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139627248 60) (dP 1036101117139627782 60)), (.Icc (dP 505690093680834727 60) (dP 505690093680835267 60)))
theorem tv091 : TrigWitnessValid 91 te091 :=
  trigWitness_step 90 te090 te091 tv090 (by decide +kernel : trigWitnessStepCheck te090 te091 = true)
def te092 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976360005 60) (dP 1042228695976360549 60)), (.Icc (dP 492937461619961606 60) (dP 492937461619962156 60)))
theorem tv092 : TrigWitnessValid 92 te092 :=
  trigWitness_step 91 te091 te092 tv091 (by decide +kernel : trigWitnessStepCheck te091 te092 = true)
def te093 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005097156 60) (dP 1048199319005097709 60)), (.Icc (dP 480110594990535002 60) (dP 480110594990535561 60)))
theorem tv093 : TrigWitnessValid 93 te093 :=
  trigWitness_step 92 te092 te093 tv092 (by decide +kernel : trigWitnessStepCheck te092 te093 = true)
def te094 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071972249 60) (dP 1054012087071972812 60)), (.Icc (dP 467211425471488383 60) (dP 467211425471488951 60)))
theorem tv094 : TrigWitnessValid 94 te094 :=
  trigWitness_step 93 te093 te094 tv093 (by decide +kernel : trigWitnessStepCheck te093 te094 = true)
def te095 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795495455 60) (dP 1059666124795496028 60)), (.Icc (dP 454241895630304443 60) (dP 454241895630305020 60)))
theorem tv095 : TrigWitnessValid 95 te095 :=
  trigWitness_step 94 te094 te095 tv094 (by decide +kernel : trigWitnessStepCheck te094 te095 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te096 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382797 60) (dP 1065160580698383380 60)), (.Icc (dP 441203958630471584 60) (dP 441203958630472171 60)))
theorem tv096 : TrigWitnessValid 96 te096 :=
  trigWitness_step 95 te095 te096 tv095 (by decide +kernel : trigWitnessStepCheck te095 te096 = true)
def te097 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785497 60) (dP 1070494627335786090 60)), (.Icc (dP 428099577937344680 60) (dP 428099577937345277 60)))
theorem tv097 : TrigWitnessValid 97 te097 :=
  trigWitness_step 96 te096 te097 tv096 (by decide +kernel : trigWitnessStepCheck te096 te097 = true)
def te098 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419900127 60) (dP 1075667461419900731 60)), (.Icc (dP 414930727022454415 60) (dP 414930727022455022 60)))
theorem tv098 : TrigWitnessValid 98 te098 :=
  trigWitness_step 97 te097 te098 tv097 (by decide +kernel : trigWitnessStepCheck te097 te098 = true)
def te099 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940799 60) (dP 1080678303940941414 60)), (.Icc (dP 401699389066309731 60) (dP 401699389066310348 60)))
theorem tv099 : TrigWitnessValid 99 te099 :=
  trigWitness_step 98 te098 te099 tv098 (by decide +kernel : trigWitnessStepCheck te098 te099 = true)
def te100 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284455171 60) (dP 1085526400284455797 60)), (.Icc (dP 388407556659738138 60) (dP 388407556659738765 60)))
theorem tv100 : TrigWitnessValid 100 te100 :=
  trigWitness_step 99 te099 te100 tv099 (by decide +kernel : trigWitnessStepCheck te099 te100 = true)
def te101 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966610 60) (dP 1090211020344967247 60)), (.Icc (dP 375057231503808862 60) (dP 375057231503809501 60)))
theorem tv101 : TrigWitnessValid 101 te101 :=
  trigWitness_step 100 te100 te101 tv100 (by decide +kernel : trigWitnessStepCheck te100 te101 = true)
def te102 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925390 60) (dP 1094731458635926038 60)), (.Icc (dP 361650424108384032 60) (dP 361650424108384683 60)))
theorem tv102 : TrigWitnessValid 102 te102 :=
  trigWitness_step 101 te101 te102 tv101 (by decide +kernel : trigWitnessStepCheck te101 te102 = true)
def te103 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952372 60) (dP 1099087034395953031 60)), (.Icc (dP 348189153489343286 60) (dP 348189153489343948 60)))
theorem tv103 : TrigWitnessValid 103 te103 :=
  trigWitness_step 102 te102 te103 tv102 (by decide +kernel : trigWitnessStepCheck te102 te103 = true)
def te104 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691359162 60) (dP 1103277091691359833 60)), (.Icc (dP 334675446864527407 60) (dP 334675446864528080 60)))
theorem tv104 : TrigWitnessValid 104 te104 :=
  trigWitness_step 103 te103 te104 tv103 (by decide +kernel : trigWitnessStepCheck te103 te104 = true)
def te105 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514929314 60) (dP 1107300999514929997 60)), (.Icc (dP 321111339348446772 60) (dP 321111339348447457 60)))
theorem tv105 : TrigWitnessValid 105 te105 :=
  trigWitness_step 104 te104 te105 tv104 (by decide +kernel : trigWitnessStepCheck te104 te105 = true)
def te106 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945694 60) (dP 1111158151880946389 60)), (.Icc (dP 307498873645800595 60) (dP 307498873645801291 60)))
theorem tv106 : TrigWitnessValid 106 te106 :=
  trigWitness_step 105 te105 te106 tv105 (by decide +kernel : trigWitnessStepCheck te105 te106 = true)
def te107 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449702 60) (dP 1114847967916450409 60)), (.Icc (dP 293840099743853109 60) (dP 293840099743853818 60)))
theorem tv107 : TrigWitnessValid 107 te107 :=
  trigWitness_step 106 te106 te107 tv106 (by decide +kernel : trigWitnessStepCheck te106 te107 = true)
def te108 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718601 60) (dP 1118369891948719320 60)), (.Icc (dP 280137074603713030 60) (dP 280137074603713751 60)))
theorem tv108 : TrigWitnessValid 108 te108 :=
  trigWitness_step 107 te107 te108 tv107 (by decide +kernel : trigWitnessStepCheck te107 te108 = true)
def te109 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947786 60) (dP 1121723393588948517 60)), (.Icc (dP 266391861850562774 60) (dP 266391861850563507 60)))
theorem tv109 : TrigWitnessValid 109 te109 :=
  trigWitness_step 108 te108 te109 tv108 (by decide +kernel : trigWitnessStepCheck te108 te109 = true)
def te110 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125387 60) (dP 1124907967812126130 60)), (.Icc (dP 252606531462884100 60) (dP 252606531462884846 60)))
theorem tv110 : TrigWitnessValid 110 te110 :=
  trigWitness_step 109 te109 te110 tv109 (by decide +kernel : trigWitnessStepCheck te109 te110 = true)
def te111 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033087178 60) (dP 1127923135033087933 60)), (.Icc (dP 238783159460726963 60) (dP 238783159460727721 60)))
theorem tv111 : TrigWitnessValid 111 te111 :=
  trigWitness_step 110 te110 te111 tv110 (by decide +kernel : trigWitnessStepCheck te110 te111 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te112 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740338 60) (dP 1130768441178741106 60)), (.Icc (dP 224923827593068529 60) (dP 224923827593069299 60)))
theorem tv112 : TrigWitnessValid 112 te112 :=
  trigWitness_step 111 te111 te112 tv111 (by decide +kernel : trigWitnessStepCheck te111 te112 = true)
def te113 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756445191 60) (dP 1133443457756445971 60)), (.Icc (dP 211030623024309438 60) (dP 211030623024310220 60)))
theorem tv113 : TrigWitnessValid 113 te113 :=
  trigWitness_step 112 te112 te113 tv112 (by decide +kernel : trigWitnessStepCheck te112 te113 = true)
def te114 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544619 60) (dP 1135947781918545411 60)), (.Icc (dP 197105638019954522 60) (dP 197105638019955316 60)))
theorem tv114 : TrigWitnessValid 114 te114 :=
  trigWitness_step 113 te113 te114 tv113 (by decide +kernel : trigWitnessStepCheck te113 te114 = true)
def te115 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031437 60) (dP 1138281036523032242 60)), (.Icc (dP 183150969631525317 60) (dP 183150969631526124 60)))
theorem tv115 : TrigWitnessValid 115 te115 :=
  trigWitness_step 114 te114 te115 tv114 (by decide +kernel : trigWitnessStepCheck te114 te115 = true)
def te116 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344596 60) (dP 1140442870190345414 60)), (.Icc (dP 169168719380751816 60) (dP 169168719380752637 60)))
theorem tv116 : TrigWitnessValid 116 te116 :=
  trigWitness_step 115 te115 te116 tv115 (by decide +kernel : trigWitnessStepCheck te115 te116 = true)
def te117 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285647 60) (dP 1142432957356286478 60)), (.Icc (dP 155160992943091028 60) (dP 155160992943091862 60)))
theorem tv117 : TrigWitnessValid 117 te117 :=
  trigWitness_step 116 te116 te117 tv116 (by decide +kernel : trigWitnessStepCheck te116 te117 = true)
def te118 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047514 60) (dP 1144250998321048359 60)), (.Icc (dP 141129899830619996 60) (dP 141129899830620843 60)))
theorem tv118 : TrigWitnessValid 118 te118 :=
  trigWitness_step 117 te117 te118 tv117 (by decide +kernel : trigWitnessStepCheck te117 te118 = true)
def te119 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348186 60) (dP 1145896719294349044 60)), (.Icc (dP 127077553074351043 60) (dP 127077553074351903 60)))
theorem tv119 : TrigWitnessValid 119 te119 :=
  trigWitness_step 118 te118 te119 tv118 (by decide +kernel : trigWitnessStepCheck te118 te119 = true)
def te120 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662520 60) (dP 1147369872436663392 60)), (.Icc (dP 113006068906017068 60) (dP 113006068906017941 60)))
theorem tv120 : TrigWitnessValid 120 te120 :=
  trigWitness_step 119 te119 te120 tv119 (by decide +kernel : trigWitnessStepCheck te119 te120 = true)
def te121 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545967 60) (dP 1148670235896546853 60)), (.Icc (dP 98917566439374836 60) (dP 98917566439375722 60)))
theorem tv121 : TrigWitnessValid 121 te121 :=
  trigWitness_step 120 te120 te121 tv120 (by decide +kernel : trigWitnessStepCheck te120 te121 = true)
def te122 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044582 60) (dP 1149797613844045481 60)), (.Icc (dP 84814167351074239 60) (dP 84814167351075139 60)))
theorem tv122 : TrigWitnessValid 122 te122 :=
  trigWitness_step 121 te121 te122 tv121 (by decide +kernel : trigWitnessStepCheck te121 te122 = true)
def te123 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186293 60) (dP 1150751836500187206 60)), (.Icc (dP 70697995561141595 60) (dP 70697995561142509 60)))
theorem tv123 : TrigWitnessValid 123 te123 :=
  trigWitness_step 122 te122 te123 tv122 (by decide +kernel : trigWitnessStepCheck te122 te123 = true)
def te124 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548992 60) (dP 1151532760162549919 60)), (.Icc (dP 56571176913125108 60) (dP 56571176913126037 60)))
theorem tv124 : TrigWitnessValid 124 te124 :=
  trigWitness_step 123 te123 te124 tv123 (by decide +kernel : trigWitnessStepCheck te123 te124 = true)
def te125 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901589 60) (dP 1152140267226902531 60)), (.Icc (dP 42435838853950647 60) (dP 42435838853951590 60)))
theorem tv125 : TrigWitnessValid 125 te125 :=
  trigWitness_step 124 te124 te125 tv124 (by decide +kernel : trigWitnessStepCheck te124 te125 = true)
def te126 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914781 60) (dP 1152574266204915738 60)), (.Icc (dP 28294110113536063 60) (dP 28294110113537021 60)))
theorem tv126 : TrigWitnessValid 126 te126 :=
  trigWitness_step 125 te125 te126 tv125 (by decide +kernel : trigWitnessStepCheck te125 te126 = true)
def te127 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938852 60) (dP 1152834691737939823 60)), (.Icc (dP 14148120384212297 60) (dP 14148120384213270 60)))
theorem tv127 : TrigWitnessValid 127 te127 :=
  trigWitness_step 126 te126 te127 tv126 (by decide +kernel : trigWitnessStepCheck te126 te127 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te128 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152921504606846449 60) (dP 1152921504606847435 60)), (.Icc (dP (-454) 60) (dP 534 60)))
theorem tv128 : TrigWitnessValid 128 te128 :=
  trigWitness_step 127 te127 te128 tv127 (by decide +kernel : trigWitnessStepCheck te127 te128 = true)
def te129 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938838 60) (dP 1152834691737939838 60)), (.Icc (dP (-14148120384213205) 60) (dP (-14148120384212203) 60)))
theorem tv129 : TrigWitnessValid 129 te129 :=
  trigWitness_step 128 te128 te129 tv128 (by decide +kernel : trigWitnessStepCheck te128 te129 = true)
def te130 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914753 60) (dP 1152574266204915768 60)), (.Icc (dP (-28294110113536971) 60) (dP (-28294110113535954) 60)))
theorem tv130 : TrigWitnessValid 130 te130 :=
  trigWitness_step 129 te129 te130 tv129 (by decide +kernel : trigWitnessStepCheck te129 te130 = true)
def te131 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901546 60) (dP 1152140267226902577 60)), (.Icc (dP (-42435838853951554) 60) (dP (-42435838853950522) 60)))
theorem tv131 : TrigWitnessValid 131 te131 :=
  trigWitness_step 130 te130 te131 tv130 (by decide +kernel : trigWitnessStepCheck te130 te131 = true)
def te132 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548934 60) (dP 1151532760162549981 60)), (.Icc (dP (-56571176913126015) 60) (dP (-56571176913124968) 60)))
theorem tv132 : TrigWitnessValid 132 te132 :=
  trigWitness_step 131 te131 te132 tv131 (by decide +kernel : trigWitnessStepCheck te131 te132 = true)
def te133 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186220 60) (dP 1150751836500187283 60)), (.Icc (dP (-70697995561142502) 60) (dP (-70697995561141439) 60)))
theorem tv133 : TrigWitnessValid 133 te133 :=
  trigWitness_step 132 te132 te133 tv132 (by decide +kernel : trigWitnessStepCheck te132 te133 = true)
def te134 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044495 60) (dP 1149797613844045574 60)), (.Icc (dP (-84814167351075147) 60) (dP (-84814167351074068) 60)))
theorem tv134 : TrigWitnessValid 134 te134 :=
  trigWitness_step 133 te133 te134 tv133 (by decide +kernel : trigWitnessStepCheck te133 te134 = true)
def te135 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545866 60) (dP 1148670235896546961 60)), (.Icc (dP (-98917566439375745) 60) (dP (-98917566439374650) 60)))
theorem tv135 : TrigWitnessValid 135 te135 :=
  trigWitness_step 134 te134 te135 tv134 (by decide +kernel : trigWitnessStepCheck te134 te135 = true)
def te136 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662405 60) (dP 1147369872436663515 60)), (.Icc (dP (-113006068906017979) 60) (dP (-113006068906016867) 60)))
theorem tv136 : TrigWitnessValid 136 te136 :=
  trigWitness_step 135 te135 te136 tv135 (by decide +kernel : trigWitnessStepCheck te135 te136 = true)
def te137 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348056 60) (dP 1145896719294349183 60)), (.Icc (dP (-127077553074351956) 60) (dP (-127077553074350827) 60)))
theorem tv137 : TrigWitnessValid 137 te137 :=
  trigWitness_step 136 te136 te137 tv136 (by decide +kernel : trigWitnessStepCheck te136 te137 = true)
def te138 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047370 60) (dP 1144250998321048514 60)), (.Icc (dP (-141129899830620912) 60) (dP (-141129899830619766) 60)))
theorem tv138 : TrigWitnessValid 138 te138 :=
  trigWitness_step 137 te137 te138 tv137 (by decide +kernel : trigWitnessStepCheck te137 te138 = true)
def te139 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285488 60) (dP 1142432957356286649 60)), (.Icc (dP (-155160992943091946) 60) (dP (-155160992943090783) 60)))
theorem tv139 : TrigWitnessValid 139 te139 :=
  trigWitness_step 138 te138 te139 tv138 (by decide +kernel : trigWitnessStepCheck te138 te139 = true)
def te140 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344422 60) (dP 1140442870190345601 60)), (.Icc (dP (-169168719380752737) 60) (dP (-169168719380751557) 60)))
theorem tv140 : TrigWitnessValid 140 te140 :=
  trigWitness_step 139 te139 te140 tv139 (by decide +kernel : trigWitnessStepCheck te139 te140 = true)
def te141 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031249 60) (dP 1138281036523032445 60)), (.Icc (dP (-183150969631526241) 60) (dP (-183150969631525043) 60)))
theorem tv141 : TrigWitnessValid 141 te141 :=
  trigWitness_step 140 te140 te141 tv140 (by decide +kernel : trigWitnessStepCheck te140 te141 = true)
def te142 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544416 60) (dP 1135947781918545630 60)), (.Icc (dP (-197105638019955449) 60) (dP (-197105638019954233) 60)))
theorem tv142 : TrigWitnessValid 142 te142 :=
  trigWitness_step 141 te141 te142 tv141 (by decide +kernel : trigWitnessStepCheck te141 te142 = true)
def te143 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756444973 60) (dP 1133443457756446205 60)), (.Icc (dP (-211030623024310368) 60) (dP (-211030623024309134) 60)))
theorem tv143 : TrigWitnessValid 143 te143 :=
  trigWitness_step 142 te142 te143 tv142 (by decide +kernel : trigWitnessStepCheck te142 te143 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te144 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740105 60) (dP 1130768441178741355 60)), (.Icc (dP (-224923827593069462) 60) (dP (-224923827593068210) 60)))
theorem tv144 : TrigWitnessValid 144 te144 :=
  trigWitness_step 143 te143 te144 tv143 (by decide +kernel : trigWitnessStepCheck te143 te144 = true)
def te145 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033086930 60) (dP 1127923135033088198 60)), (.Icc (dP (-238783159460727899) 60) (dP (-238783159460726629) 60)))
theorem tv145 : TrigWitnessValid 145 te145 :=
  trigWitness_step 144 te144 te145 tv144 (by decide +kernel : trigWitnessStepCheck te144 te145 = true)
def te146 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125125 60) (dP 1124907967812126412 60)), (.Icc (dP (-252606531462885040) 60) (dP (-252606531462883751) 60)))
theorem tv146 : TrigWitnessValid 146 te146 :=
  trigWitness_step 145 te145 te146 tv145 (by decide +kernel : trigWitnessStepCheck te145 te146 = true)
def te147 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947510 60) (dP 1121723393588948816 60)), (.Icc (dP (-266391861850563717) 60) (dP (-266391861850562409) 60)))
theorem tv147 : TrigWitnessValid 147 te147 :=
  trigWitness_step 146 te146 te147 tv146 (by decide +kernel : trigWitnessStepCheck te146 te147 = true)
def te148 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718310 60) (dP 1118369891948719636 60)), (.Icc (dP (-280137074603713977) 60) (dP (-280137074603712649) 60)))
theorem tv148 : TrigWitnessValid 148 te148 :=
  trigWitness_step 147 te147 te148 tv147 (by decide +kernel : trigWitnessStepCheck te147 te148 = true)
def te149 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449396 60) (dP 1114847967916450742 60)), (.Icc (dP (-293840099743854060) 60) (dP (-293840099743852712) 60)))
theorem tv149 : TrigWitnessValid 149 te149 :=
  trigWitness_step 148 te148 te149 tv148 (by decide +kernel : trigWitnessStepCheck te148 te149 = true)
def te150 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945373 60) (dP 1111158151880946738 60)), (.Icc (dP (-307498873645801550) 60) (dP (-307498873645800182) 60)))
theorem tv150 : TrigWitnessValid 150 te150 :=
  trigWitness_step 149 te149 te150 tv149 (by decide +kernel : trigWitnessStepCheck te149 te150 = true)
def te151 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514928978 60) (dP 1107300999514930363 60)), (.Icc (dP (-321111339348447732) 60) (dP (-321111339348446343) 60)))
theorem tv151 : TrigWitnessValid 151 te151 :=
  trigWitness_step 150 te150 te151 tv150 (by decide +kernel : trigWitnessStepCheck te150 te151 = true)
def te152 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691358811 60) (dP 1103277091691360216 60)), (.Icc (dP (-334675446864528371) 60) (dP (-334675446864526962) 60)))
theorem tv152 : TrigWitnessValid 152 te152 :=
  trigWitness_step 151 te151 te152 tv151 (by decide +kernel : trigWitnessStepCheck te151 te152 = true)
def te153 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952006 60) (dP 1099087034395953431 60)), (.Icc (dP (-348189153489344255) 60) (dP (-348189153489342825) 60)))
theorem tv153 : TrigWitnessValid 153 te153 :=
  trigWitness_step 152 te152 te153 tv152 (by decide +kernel : trigWitnessStepCheck te152 te153 = true)
def te154 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925009 60) (dP 1094731458635926454 60)), (.Icc (dP (-361650424108385005) 60) (dP (-361650424108383555) 60)))
theorem tv154 : TrigWitnessValid 154 te154 :=
  trigWitness_step 153 te153 te154 tv153 (by decide +kernel : trigWitnessStepCheck te153 te154 = true)
def te155 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966213 60) (dP 1090211020344967678 60)), (.Icc (dP (-375057231503809839) 60) (dP (-375057231503808368) 60)))
theorem tv155 : TrigWitnessValid 155 te155 :=
  trigWitness_step 154 te154 te155 tv154 (by decide +kernel : trigWitnessStepCheck te154 te155 = true)
def te156 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284454757 60) (dP 1085526400284456244 60)), (.Icc (dP (-388407556659739120) 60) (dP (-388407556659737627) 60)))
theorem tv156 : TrigWitnessValid 156 te156 :=
  trigWitness_step 155 te155 te156 tv155 (by decide +kernel : trigWitnessStepCheck te155 te156 = true)
def te157 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940368 60) (dP 1080678303940941877 60)), (.Icc (dP (-401699389066310719) 60) (dP (-401699389066309204) 60)))
theorem tv157 : TrigWitnessValid 157 te157 :=
  trigWitness_step 156 te156 te157 tv156 (by decide +kernel : trigWitnessStepCheck te156 te157 = true)
def te158 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419899680 60) (dP 1075667461419901211 60)), (.Icc (dP (-414930727022455409) 60) (dP (-414930727022453872) 60)))
theorem tv158 : TrigWitnessValid 158 te158 :=
  trigWitness_step 157 te157 te158 tv157 (by decide +kernel : trigWitnessStepCheck te157 te158 = true)
def te159 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785034 60) (dP 1070494627335786588 60)), (.Icc (dP (-428099577937345680) 60) (dP (-428099577937344121) 60)))
theorem tv159 : TrigWitnessValid 159 te159 :=
  trigWitness_step 158 te158 te159 tv158 (by decide +kernel : trigWitnessStepCheck te158 te159 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te160 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382319 60) (dP 1065160580698383895 60)), (.Icc (dP (-441203958630472590) 60) (dP (-441203958630471009) 60)))
theorem tv160 : TrigWitnessValid 160 te160 :=
  trigWitness_step 159 te159 te160 tv159 (by decide +kernel : trigWitnessStepCheck te159 te160 = true)
def te161 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795494962 60) (dP 1059666124795496560 60)), (.Icc (dP (-454241895630305456) 60) (dP (-454241895630303852) 60)))
theorem tv161 : TrigWitnessValid 161 te161 :=
  trigWitness_step 160 te160 te161 tv160 (by decide +kernel : trigWitnessStepCheck te160 te161 = true)
def te162 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071971740 60) (dP 1054012087071973360 60)), (.Icc (dP (-467211425471489403) 60) (dP (-467211425471487776) 60)))
theorem tv162 : TrigWitnessValid 162 te162 :=
  trigWitness_step 161 te161 te162 tv161 (by decide +kernel : trigWitnessStepCheck te161 te162 = true)
def te163 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005096630 60) (dP 1048199319005098274 60)), (.Icc (dP (-480110594990536029) 60) (dP (-480110594990534379) 60)))
theorem tv163 : TrigWitnessValid 163 te163 :=
  trigWitness_step 162 te162 te163 tv162 (by decide +kernel : trigWitnessStepCheck te162 te163 = true)
def te164 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976359463 60) (dP 1042228695976361131 60)), (.Icc (dP (-492937461619962640) 60) (dP (-492937461619960967) 60)))
theorem tv164 : TrigWitnessValid 164 te164 :=
  trigWitness_step 163 te163 te164 tv163 (by decide +kernel : trigWitnessStepCheck te163 te164 = true)
def te165 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139626690 60) (dP 1036101117139628381 60)), (.Icc (dP (-505690093680835768) 60) (dP (-505690093680834072) 60)))
theorem tv165 : TrigWitnessValid 165 te165 :=
  trigWitness_step 164 te164 te165 tv164 (by decide +kernel : trigWitnessStepCheck te164 te165 = true)
def te166 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732115 60) (dP 1029817505285733830 60)), (.Icc (dP (-518366570673674913) 60) (dP (-518366570673673194) 60)))
theorem tv166 : TrigWitnessValid 166 te166 :=
  trigWitness_step 165 te165 te166 tv165 (by decide +kernel : trigWitnessStepCheck te165 te166 = true)
def te167 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703507995 60) (dP 1023378806703509734 60)), (.Icc (dP (-530964983567672701) 60) (dP (-530964983567670957) 60)))
theorem tv167 : TrigWitnessValid 167 te167 :=
  trigWitness_step 166 te166 te167 tv166 (by decide +kernel : trigWitnessStepCheck te166 te167 = true)
def te168 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037277417 60) (dP 1016785991037279181 60)), (.Icc (dP (-543483435088187899) 60) (dP (-543483435088186130) 60)))
theorem tv168 : TrigWitnessValid 168 te168 :=
  trigWitness_step 167 te167 te168 tv167 (by decide +kernel : trigWitnessStepCheck te167 te168 = true)
def te169 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140829435 60) (dP 1010040051140831224 60)), (.Icc (dP (-555920040002468002) 60) (dP (-555920040002466207) 60)))
theorem tv169 : TrigWitnessValid 169 te169 :=
  trigWitness_step 168 te168 te169 tv168 (by decide +kernel : trigWitnessStepCheck te168 te169 = true)
def te170 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927898936 60) (dP 1003142002927900750 60)), (.Icc (dP (-568272925403558347) 60) (dP (-568272925403556526) 60)))
theorem tv170 : TrigWitnessValid 170 te170 :=
  trigWitness_step 169 te169 te170 tv169 (by decide +kernel : trigWitnessStepCheck te169 te170 = true)
def te171 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219173773 60) (dP 996092885219175611 60)), (.Icc (dP (-580540230992355013) 60) (dP (-580540230992353167) 60)))
theorem tv171 : TrigWitnessValid 171 te171 :=
  trigWitness_step 170 te170 te171 tv170 (by decide +kernel : trigWitnessStepCheck te170 te171 = true)
def te172 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852185 60) (dP 988893759585854049 60)), (.Icc (dP (-592720109357759024) 60) (dP (-592720109357757153) 60)))
theorem tv172 : TrigWitnessValid 172 te172 :=
  trigWitness_step 171 te171 te172 tv171 (by decide +kernel : trigWitnessStepCheck te171 te172 = true)
def te173 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774087 60) (dP 981545710189775977 60)), (.Icc (dP (-604810726254889664) 60) (dP (-604810726254887766) 60)))
theorem tv173 : TrigWitnessValid 173 te173 :=
  trigWitness_step 172 te172 te173 tv172 (by decide +kernel : trigWitnessStepCheck te172 te173 = true)
def te174 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150277 60) (dP 974049843620152194 60)), (.Icc (dP (-616810260881315009) 60) (dP (-616810260881313084) 60)))
theorem tv174 : TrigWitnessValid 174 te174 :=
  trigWitness_step 173 te173 te174 tv173 (by decide +kernel : trigWitnessStepCheck te173 te174 = true)
def te175 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914178 60) (dP 966407288726916122 60)), (.Icc (dP (-628716906151258076) 60) (dP (-628716906151256124) 60)))
theorem tv175 : TrigWitnessValid 175 te175 :=
  trigWitness_step 174 te174 te175 tv174 (by decide +kernel : trigWitnessStepCheck te174 te175 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te176 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721184 60) (dP 958619196450723155 60)), (.Icc (dP (-640528868967737296) 60) (dP (-640528868967735316) 60)))
theorem tv176 : TrigWitnessValid 176 te176 :=
  trigWitness_step 175 te175 te176 tv175 (by decide +kernel : trigWitnessStepCheck te175 te176 = true)
def te177 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621235 60) (dP 950686739649623233 60)), (.Icc (dP (-652244370492600320) 60) (dP (-652244370492598312) 60)))
theorem tv177 : TrigWitnessValid 177 te177 :=
  trigWitness_step 176 te176 te177 tv176 (by decide +kernel : trigWitnessStepCheck te176 te177 = true)
def te178 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922430708 60) (dP 942611112922432733 60)), (.Icc (dP (-663861646414410505) 60) (dP (-663861646414408469) 60)))
theorem tv178 : TrigWitnessValid 178 te178 :=
  trigWitness_step 177 te177 te178 tv177 (by decide +kernel : trigWitnessStepCheck te177 te178 = true)
def te179 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428830227 60) (dP 934393532428832280 60)), (.Icc (dP (-675378947214145726) 60) (dP (-675378947214143662) 60)))
theorem tv179 : TrigWitnessValid 179 te179 :=
  trigWitness_step 178 te178 te179 tv178 (by decide +kernel : trigWitnessStepCheck te178 te179 = true)
def te180 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706215492 60) (dP 926035235706217574 60)), (.Icc (dP (-686794538428669504) 60) (dP (-686794538428667412) 60)))
theorem tv180 : TrigWitnessValid 180 te180 :=
  trigWitness_step 179 te179 te180 tv179 (by decide +kernel : trigWitnessStepCheck te179 te180 = true)
def te181 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483328698 60) (dP 917537481483330809 60)), (.Icc (dP (-698106700911934778) 60) (dP (-698106700911932656) 60)))
theorem tv181 : TrigWitnessValid 181 te181 :=
  trigWitness_step 180 te180 te181 tv180 (by decide +kernel : trigWitnessStepCheck te180 te181 = true)
def te182 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490698614 60) (dP 908901549490700755 60)), (.Icc (dP (-709313731093880970) 60) (dP (-709313731093878819) 60)))
theorem tv182 : TrigWitnessValid 182 te182 :=
  trigWitness_step 181 te181 te182 tv181 (by decide +kernel : trigWitnessStepCheck te181 te182 = true)
def te183 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267917877 60) (dP 900128740267920048 60)), (.Icc (dP (-720413941236985377) 60) (dP (-720413941236983196) 60)))
theorem tv183 : TrigWitnessValid 183 te183 :=
  trigWitness_step 182 te182 te183 tv182 (by decide +kernel : trigWitnessStepCheck te182 te183 = true)
def te184 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967786509 60) (dP 891220374967788710 60)), (.Icc (dP (-731405659690430229) 60) (dP (-731405659690428017) 60)))
theorem tv184 : TrigWitnessValid 184 te184 :=
  trigWitness_step 183 te183 te184 tv183 (by decide +kernel : trigWitnessStepCheck te183 te184 = true)
def te185 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157351167 60) (dP 882177795157353398 60)), (.Icc (dP (-742287231141847154) 60) (dP (-742287231141844912) 60)))
theorem tv185 : TrigWitnessValid 185 te185 :=
  trigWitness_step 184 te184 te185 tv184 (by decide +kernel : trigWitnessStepCheck te184 te185 = true)
def te186 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615870079 60) (dP 873002362615872341 60)), (.Icc (dP (-753057016866601136) 60) (dP (-753057016866598863) 60)))
theorem tv186 : TrigWitnessValid 186 te186 :=
  trigWitness_step 185 te185 te186 tv185 (by decide +kernel : trigWitnessStepCheck te185 te186 = true)
def te187 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129734099 60) (dP 863695459129736393 60)), (.Icc (dP (-763713394974576411) 60) (dP (-763713394974574107) 60)))
theorem tv187 : TrigWitnessValid 187 te187 :=
  trigWitness_step 186 te186 te187 tv186 (by decide +kernel : trigWitnessStepCheck te186 te187 = true)
def te188 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284374759 60) (dP 854258486284377084 60)), (.Icc (dP (-774254760654427157) 60) (dP (-774254760654424823) 60)))
theorem tv188 : TrigWitnessValid 188 te188 :=
  trigWitness_step 187 te187 te188 tv187 (by decide +kernel : trigWitnessStepCheck te187 te188 = true)
def te189 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253190655 60) (dP 844692865253193012 60)), (.Icc (dP (-784679526415256180) 60) (dP (-784679526415253814) 60)))
theorem tv189 : TrigWitnessValid 189 te189 :=
  trigWitness_step 188 te188 te189 tv188 (by decide +kernel : trigWitnessStepCheck te188 te189 = true)
def te190 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583523964 60) (dP 835000036583526353 60)), (.Icc (dP (-794986122325685200) 60) (dP (-794986122325682803) 60)))
theorem tv190 : TrigWitnessValid 190 te190 :=
  trigWitness_step 189 te189 te190 tv189 (by decide +kernel : trigWitnessStepCheck te189 te190 = true)
def te191 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979719312 60) (dP 825181459979721733 60)), (.Icc (dP (-805172996250280747) 60) (dP (-805172996250278317) 60)))
theorem tv191 : TrigWitnessValid 191 te191 :=
  trigWitness_step 190 te190 te191 tv190 (by decide +kernel : trigWitnessStepCheck te190 te191 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te192 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083297669 60) (dP 815238614083300122 60)), (.Icc (dP (-815238614083300043) 60) (dP (-815238614083297580) 60)))
theorem tv192 : TrigWitnessValid 192 te192 :=
  trigWitness_step 191 te191 te192 tv191 (by decide +kernel : trigWitnessStepCheck te191 te192 = true)
def te193 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250278373 60) (dP 805172996250280860 60)), (.Icc (dP (-825181459979721688) 60) (dP (-825181459979719191) 60)))
theorem tv193 : TrigWitnessValid 193 te193 :=
  trigWitness_step 192 te192 te193 tv192 (by decide +kernel : trigWitnessStepCheck te192 te193 = true)
def te194 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325682827 60) (dP 794986122325685347 60)), (.Icc (dP (-835000036583526342) 60) (dP (-835000036583523811) 60)))
theorem tv194 : TrigWitnessValid 194 te194 :=
  trigWitness_step 193 te193 te194 tv193 (by decide +kernel : trigWitnessStepCheck te193 te194 = true)
def te195 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415253806 60) (dP 784679526415256361 60)), (.Icc (dP (-844692865253193035) 60) (dP (-844692865253190470) 60)))
theorem tv195 : TrigWitnessValid 195 te195 :=
  trigWitness_step 194 te194 te195 tv194 (by decide +kernel : trigWitnessStepCheck te194 te195 = true)
def te196 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654424782 60) (dP 774254760654427372 60)), (.Icc (dP (-854258486284377141) 60) (dP (-854258486284374542) 60)))
theorem tv196 : TrigWitnessValid 196 te196 :=
  trigWitness_step 195 te195 te196 tv195 (by decide +kernel : trigWitnessStepCheck te195 te196 = true)
def te197 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974574034 60) (dP 763713394974576660 60)), (.Icc (dP (-863695459129736484) 60) (dP (-863695459129733850) 60)))
theorem tv197 : TrigWitnessValid 197 te197 :=
  trigWitness_step 196 te196 te197 tv196 (by decide +kernel : trigWitnessStepCheck te196 te197 = true)
def te198 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866598757 60) (dP 753057016866601418 60)), (.Icc (dP (-873002362615872466) 60) (dP (-873002362615869797) 60)))
theorem tv198 : TrigWitnessValid 198 te198 :=
  trigWitness_step 197 te197 te198 tv197 (by decide +kernel : trigWitnessStepCheck te197 te198 = true)
def te199 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141844773 60) (dP 742287231141847470 60)), (.Icc (dP (-882177795157353557) 60) (dP (-882177795157350852) 60)))
theorem tv199 : TrigWitnessValid 199 te199 :=
  trigWitness_step 198 te198 te199 tv198 (by decide +kernel : trigWitnessStepCheck te198 te199 = true)
def te200 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690427845 60) (dP 731405659690430579 60)), (.Icc (dP (-891220374967788903) 60) (dP (-891220374967786162) 60)))
theorem tv200 : TrigWitnessValid 200 te200 :=
  trigWitness_step 199 te199 te200 tv199 (by decide +kernel : trigWitnessStepCheck te199 te200 = true)
def te201 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236982990 60) (dP 720413941236985761 60)), (.Icc (dP (-900128740267920276) 60) (dP (-900128740267917498) 60)))
theorem tv201 : TrigWitnessValid 201 te201 :=
  trigWitness_step 200 te200 te201 tv200 (by decide +kernel : trigWitnessStepCheck te200 te201 = true)
def te202 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093878579 60) (dP 709313731093881388 60)), (.Icc (dP (-908901549490701017) 60) (dP (-908901549490698203) 60)))
theorem tv202 : TrigWitnessValid 202 te202 :=
  trigWitness_step 201 te201 te202 tv201 (by decide +kernel : trigWitnessStepCheck te201 te202 = true)
def te203 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911932383 60) (dP 698106700911935230 60)), (.Icc (dP (-917537481483331105) 60) (dP (-917537481483328253) 60)))
theorem tv203 : TrigWitnessValid 203 te203 :=
  trigWitness_step 202 te202 te203 tv202 (by decide +kernel : trigWitnessStepCheck te202 te203 = true)
def te204 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428667106 60) (dP 686794538428669991 60)), (.Icc (dP (-926035235706217904) 60) (dP (-926035235706215014) 60)))
theorem tv204 : TrigWitnessValid 204 te204 :=
  trigWitness_step 203 te203 te204 tv203 (by decide +kernel : trigWitnessStepCheck te203 te204 = true)
def te205 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214143323 60) (dP 675378947214146247 60)), (.Icc (dP (-934393532428832644) 60) (dP (-934393532428829715) 60)))
theorem tv205 : TrigWitnessValid 205 te205 :=
  trigWitness_step 204 te204 te205 tv204 (by decide +kernel : trigWitnessStepCheck te204 te205 = true)
def te206 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414408097 60) (dP 663861646414411060 60)), (.Icc (dP (-942611112922433131) 60) (dP (-942611112922430163) 60)))
theorem tv206 : TrigWitnessValid 206 te206 :=
  trigWitness_step 205 te205 te206 tv205 (by decide +kernel : trigWitnessStepCheck te205 te206 = true)
def te207 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492597907 60) (dP 652244370492600909 60)), (.Icc (dP (-950686739649623665) 60) (dP (-950686739649620657) 60)))
theorem tv207 : TrigWitnessValid 207 te207 :=
  trigWitness_step 206 te206 te207 tv206 (by decide +kernel : trigWitnessStepCheck te206 te207 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te208 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967734878 60) (dP 640528868967737920 60)), (.Icc (dP (-958619196450723621) 60) (dP (-958619196450720573) 60)))
theorem tv208 : TrigWitnessValid 208 te208 :=
  trigWitness_step 207 te207 te208 tv207 (by decide +kernel : trigWitnessStepCheck te207 te208 = true)
def te209 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151255652 60) (dP 628716906151258736 60)), (.Icc (dP (-966407288726916622) 60) (dP (-966407288726913534) 60)))
theorem tv209 : TrigWitnessValid 209 te209 :=
  trigWitness_step 208 te208 te209 tv208 (by decide +kernel : trigWitnessStepCheck te208 te209 = true)
def te210 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881312578 60) (dP 616810260881315704 60)), (.Icc (dP (-974049843620152729) 60) (dP (-974049843620149600) 60)))
theorem tv210 : TrigWitnessValid 210 te210 :=
  trigWitness_step 209 te209 te210 tv209 (by decide +kernel : trigWitnessStepCheck te209 te210 = true)
def te211 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254887226 60) (dP 604810726254890394 60)), (.Icc (dP (-981545710189776547) 60) (dP (-981545710189773376) 60)))
theorem tv211 : TrigWitnessValid 211 te211 :=
  trigWitness_step 210 te210 te211 tv210 (by decide +kernel : trigWitnessStepCheck te210 te211 = true)
def te212 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357756579 60) (dP 592720109357759789 60)), (.Icc (dP (-988893759585854654) 60) (dP (-988893759585851441) 60)))
theorem tv212 : TrigWitnessValid 212 te212 :=
  trigWitness_step 211 te211 te212 tv211 (by decide +kernel : trigWitnessStepCheck te211 te212 = true)
def te213 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992352560 60) (dP 580540230992355813 60)), (.Icc (dP (-996092885219176250) 60) (dP (-996092885219172995) 60)))
theorem tv213 : TrigWitnessValid 213 te213 :=
  trigWitness_step 212 te212 te213 tv212 (by decide +kernel : trigWitnessStepCheck te212 te213 = true)
def te214 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403555886 60) (dP 568272925403559182 60)), (.Icc (dP (-1003142002927901424) 60) (dP (-1003142002927898125) 60)))
theorem tv214 : TrigWitnessValid 214 te214 :=
  trigWitness_step 213 te213 te214 tv213 (by decide +kernel : trigWitnessStepCheck te213 te214 = true)
def te215 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002465533 60) (dP 555920040002468872 60)), (.Icc (dP (-1010040051140831933) 60) (dP (-1010040051140828591) 60)))
theorem tv215 : TrigWitnessValid 215 te215 :=
  trigWitness_step 214 te214 te215 tv214 (by decide +kernel : trigWitnessStepCheck te214 te215 = true)
def te216 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088185421 60) (dP 543483435088188804 60)), (.Icc (dP (-1016785991037279925) 60) (dP (-1016785991037276540) 60)))
theorem tv216 : TrigWitnessValid 216 te216 :=
  trigWitness_step 215 te215 te216 tv215 (by decide +kernel : trigWitnessStepCheck te215 te216 = true)
def te217 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567670214 60) (dP 530964983567673642 60)), (.Icc (dP (-1023378806703510513) 60) (dP (-1023378806703507084) 60)))
theorem tv217 : TrigWitnessValid 217 te217 :=
  trigWitness_step 216 te216 te217 tv216 (by decide +kernel : trigWitnessStepCheck te216 te217 = true)
def te218 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673672417 60) (dP 518366570673675890 60)), (.Icc (dP (-1029817505285734644) 60) (dP (-1029817505285731170) 60)))
theorem tv218 : TrigWitnessValid 218 te218 :=
  trigWitness_step 217 te217 te218 tv217 (by decide +kernel : trigWitnessStepCheck te217 te218 = true)
def te219 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680833261 60) (dP 505690093680836780 60)), (.Icc (dP (-1036101117139629230) 60) (dP (-1036101117139625710) 60)))
theorem tv219 : TrigWitnessValid 219 te219 :=
  trigWitness_step 218 te218 te219 tv218 (by decide +kernel : trigWitnessStepCheck te218 te219 = true)
def te220 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619960122 60) (dP 492937461619963687 60)), (.Icc (dP (-1042228695976362015) 60) (dP (-1042228695976358449) 60)))
theorem tv220 : TrigWitnessValid 220 te220 :=
  trigWitness_step 219 te219 te220 tv219 (by decide +kernel : trigWitnessStepCheck te219 te220 = true)
def te221 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990533500 60) (dP 480110594990537111 60)), (.Icc (dP (-1048199319005099194) 60) (dP (-1048199319005095581) 60)))
theorem tv221 : TrigWitnessValid 221 te221 :=
  trigWitness_step 220 te220 te221 tv220 (by decide +kernel : trigWitnessStepCheck te220 te221 = true)
def te222 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471486862 60) (dP 467211425471490521 60)), (.Icc (dP (-1054012087071974316) 60) (dP (-1054012087071970655) 60)))
theorem tv222 : TrigWitnessValid 222 te222 :=
  trigWitness_step 221 te221 te222 tv221 (by decide +kernel : trigWitnessStepCheck te221 te222 = true)
def te223 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630302903 60) (dP 454241895630306610 60)), (.Icc (dP (-1059666124795497551) 60) (dP (-1059666124795493842) 60)))
theorem tv223 : TrigWitnessValid 223 te223 :=
  trigWitness_step 222 te222 te223 tv222 (by decide +kernel : trigWitnessStepCheck te222 te223 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te224 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630470025 60) (dP 441203958630473780 60)), (.Icc (dP (-1065160580698384922) 60) (dP (-1065160580698381165) 60)))
theorem tv224 : TrigWitnessValid 224 te224 :=
  trigWitness_step 223 te223 te224 tv223 (by decide +kernel : trigWitnessStepCheck te223 te224 = true)
def te225 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937343102 60) (dP 428099577937346906 60)), (.Icc (dP (-1070494627335787652) 60) (dP (-1070494627335783846) 60)))
theorem tv225 : TrigWitnessValid 225 te225 :=
  trigWitness_step 224 te224 te225 tv224 (by decide +kernel : trigWitnessStepCheck te224 te225 = true)
def te226 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022452818 60) (dP 414930727022456671 60)), (.Icc (dP (-1075667461419902313) 60) (dP (-1075667461419898456) 60)))
theorem tv226 : TrigWitnessValid 226 te226 :=
  trigWitness_step 225 te225 te226 tv225 (by decide +kernel : trigWitnessStepCheck te225 te226 = true)
def te227 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066308115 60) (dP 401699389066312018 60)), (.Icc (dP (-1080678303940943016) 60) (dP (-1080678303940939108) 60)))
theorem tv227 : TrigWitnessValid 227 te227 :=
  trigWitness_step 226 te226 te227 tv226 (by decide +kernel : trigWitnessStepCheck te226 te227 = true)
def te228 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659736502 60) (dP 388407556659740456 60)), (.Icc (dP (-1085526400284457420) 60) (dP (-1085526400284453461) 60)))
theorem tv228 : TrigWitnessValid 228 te228 :=
  trigWitness_step 227 te227 te228 tv227 (by decide +kernel : trigWitnessStepCheck te227 te228 = true)
def te229 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503807207 60) (dP 375057231503811213 60)), (.Icc (dP (-1090211020344968891) 60) (dP (-1090211020344964881) 60)))
theorem tv229 : TrigWitnessValid 229 te229 :=
  trigWitness_step 228 te228 te229 tv228 (by decide +kernel : trigWitnessStepCheck te228 te229 = true)
def te230 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108382357 60) (dP 361650424108386415 60)), (.Icc (dP (-1094731458635927703) 60) (dP (-1094731458635923641) 60)))
theorem tv230 : TrigWitnessValid 230 te230 :=
  trigWitness_step 229 te229 te230 tv229 (by decide +kernel : trigWitnessStepCheck te229 te230 = true)
def te231 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489341591 60) (dP 348189153489345702 60)), (.Icc (dP (-1099087034395954717) 60) (dP (-1099087034395950603) 60)))
theorem tv231 : TrigWitnessValid 231 te231 :=
  trigWitness_step 230 te230 te231 tv230 (by decide +kernel : trigWitnessStepCheck te230 te231 = true)
def te232 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864525692 60) (dP 334675446864529856 60)), (.Icc (dP (-1103277091691361540) 60) (dP (-1103277091691357372) 60)))
theorem tv232 : TrigWitnessValid 232 te232 :=
  trigWitness_step 231 te231 te232 tv231 (by decide +kernel : trigWitnessStepCheck te231 te232 = true)
def te233 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348445037 60) (dP 321111339348449255 60)), (.Icc (dP (-1107300999514931725) 60) (dP (-1107300999514927503) 60)))
theorem tv233 : TrigWitnessValid 233 te233 :=
  trigWitness_step 232 te232 te233 tv232 (by decide +kernel : trigWitnessStepCheck te232 te233 = true)
def te234 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645798838 60) (dP 307498873645803111 60)), (.Icc (dP (-1111158151880948139) 60) (dP (-1111158151880943862) 60)))
theorem tv234 : TrigWitnessValid 234 te234 :=
  trigWitness_step 233 te233 te234 tv233 (by decide +kernel : trigWitnessStepCheck te233 te234 = true)
def te235 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743851331 60) (dP 293840099743855659 60)), (.Icc (dP (-1114847967916452180) 60) (dP (-1114847967916447849) 60)))
theorem tv235 : TrigWitnessValid 235 te235 :=
  trigWitness_step 234 te234 te235 tv234 (by decide +kernel : trigWitnessStepCheck te234 te235 = true)
def te236 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603711231 60) (dP 280137074603715615 60)), (.Icc (dP (-1118369891948721113) 60) (dP (-1118369891948716726) 60)))
theorem tv236 : TrigWitnessValid 236 te236 :=
  trigWitness_step 235 te235 te236 tv235 (by decide +kernel : trigWitnessStepCheck te235 te236 = true)
def te237 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850560953 60) (dP 266391861850565394 60)), (.Icc (dP (-1121723393588950333) 60) (dP (-1121723393588945889) 60)))
theorem tv237 : TrigWitnessValid 237 te237 :=
  trigWitness_step 236 te236 te237 tv236 (by decide +kernel : trigWitnessStepCheck te236 te237 = true)
def te238 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462882258 60) (dP 252606531462886755 60)), (.Icc (dP (-1124907967812127969) 60) (dP (-1124907967812123467) 60)))
theorem tv238 : TrigWitnessValid 238 te238 :=
  trigWitness_step 237 te237 te238 tv237 (by decide +kernel : trigWitnessStepCheck te237 te238 = true)
def te239 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460725099 60) (dP 238783159460729654 60)), (.Icc (dP (-1127923135033089795) 60) (dP (-1127923135033085235) 60)))
theorem tv239 : TrigWitnessValid 239 te239 :=
  trigWitness_step 238 te238 te239 tv238 (by decide +kernel : trigWitnessStepCheck te238 te239 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te240 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593066642 60) (dP 224923827593071256 60)), (.Icc (dP (-1130768441178742991) 60) (dP (-1130768441178738373) 60)))
theorem tv240 : TrigWitnessValid 240 te240 :=
  trigWitness_step 239 te239 te240 tv239 (by decide +kernel : trigWitnessStepCheck te239 te240 = true)
def te241 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024307527 60) (dP 211030623024312201 60)), (.Icc (dP (-1133443457756447880) 60) (dP (-1133443457756443203) 60)))
theorem tv241 : TrigWitnessValid 241 te241 :=
  trigWitness_step 240 te240 te241 tv240 (by decide +kernel : trigWitnessStepCheck te240 te241 = true)
def te242 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019952587 60) (dP 197105638019957322 60)), (.Icc (dP (-1135947781918547345) 60) (dP (-1135947781918542607) 60)))
theorem tv242 : TrigWitnessValid 242 te242 :=
  trigWitness_step 241 te241 te242 tv241 (by decide +kernel : trigWitnessStepCheck te241 te242 = true)
def te243 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631523358 60) (dP 183150969631528154 60)), (.Icc (dP (-1138281036523034201) 60) (dP (-1138281036523029402) 60)))
theorem tv243 : TrigWitnessValid 243 te243 :=
  trigWitness_step 242 te242 te243 tv242 (by decide +kernel : trigWitnessStepCheck te242 te243 = true)
def te244 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380749834 60) (dP 169168719380754690 60)), (.Icc (dP (-1140442870190347398) 60) (dP (-1140442870190342537) 60)))
theorem tv244 : TrigWitnessValid 244 te244 :=
  trigWitness_step 243 te243 te244 tv243 (by decide +kernel : trigWitnessStepCheck te243 te244 = true)
def te245 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943089021 60) (dP 155160992943093939 60)), (.Icc (dP (-1142432957356288487) 60) (dP (-1142432957356283563) 60)))
theorem tv245 : TrigWitnessValid 245 te245 :=
  trigWitness_step 244 te244 te245 tv244 (by decide +kernel : trigWitnessStepCheck te244 te245 = true)
def te246 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830617964 60) (dP 141129899830622946 60)), (.Icc (dP (-1144250998321050393) 60) (dP (-1144250998321045407) 60)))
theorem tv246 : TrigWitnessValid 246 te246 :=
  trigWitness_step 245 te245 te246 tv245 (by decide +kernel : trigWitnessStepCheck te245 te246 = true)
def te247 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074348986 60) (dP 127077553074354031 60)), (.Icc (dP (-1145896719294351104) 60) (dP (-1145896719294346054) 60)))
theorem tv247 : TrigWitnessValid 247 te247 :=
  trigWitness_step 246 te246 te247 tv246 (by decide +kernel : trigWitnessStepCheck te246 te247 = true)
def te248 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906014986 60) (dP 113006068906020096 60)), (.Icc (dP (-1147369872436665478) 60) (dP (-1147369872436660363) 60)))
theorem tv248 : TrigWitnessValid 248 te248 :=
  trigWitness_step 247 te247 te248 tv247 (by decide +kernel : trigWitnessStepCheck te247 te248 = true)
def te249 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439372728 60) (dP 98917566439377904 60)), (.Icc (dP (-1148670235896548965) 60) (dP (-1148670235896543785) 60)))
theorem tv249 : TrigWitnessValid 249 te249 :=
  trigWitness_step 248 te248 te249 tv248 (by decide +kernel : trigWitnessStepCheck te248 te249 = true)
def te250 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351072105 60) (dP 84814167351077347 60)), (.Icc (dP (-1149797613844047620) 60) (dP (-1149797613844042374) 60)))
theorem tv250 : TrigWitnessValid 250 te250 :=
  trigWitness_step 249 te249 te250 tv249 (by decide +kernel : trigWitnessStepCheck te249 te250 = true)
def te251 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561139436 60) (dP 70697995561144744 60)), (.Icc (dP (-1150751836500189372) 60) (dP (-1150751836500184059) 60)))
theorem tv251 : TrigWitnessValid 251 te251 :=
  trigWitness_step 250 te250 te251 tv250 (by decide +kernel : trigWitnessStepCheck te250 te251 = true)
def te252 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913122923 60) (dP 56571176913128299 60)), (.Icc (dP (-1151532760162552113) 60) (dP (-1151532760162546731) 60)))
theorem tv252 : TrigWitnessValid 252 te252 :=
  trigWitness_step 251 te251 te252 tv251 (by decide +kernel : trigWitnessStepCheck te251 te252 = true)
def te253 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853948436 60) (dP 42435838853953880 60)), (.Icc (dP (-1152140267226904753) 60) (dP (-1152140267226899303) 60)))
theorem tv253 : TrigWitnessValid 253 te253 :=
  trigWitness_step 252 te252 te253 tv252 (by decide +kernel : trigWitnessStepCheck te252 te253 = true)
def te254 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113533826 60) (dP 28294110113539339 60)), (.Icc (dP (-1152574266204917988) 60) (dP (-1152574266204912468) 60)))
theorem tv254 : TrigWitnessValid 254 te254 :=
  trigWitness_step 253 te253 te254 tv253 (by decide +kernel : trigWitnessStepCheck te253 te254 = true)
def te255 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384210033 60) (dP 14148120384215616 60)), (.Icc (dP (-1152834691737942102) 60) (dP (-1152834691737936512) 60)))
theorem tv255 : TrigWitnessValid 255 te255 :=
  trigWitness_step 254 te254 te255 tv254 (by decide +kernel : trigWitnessStepCheck te254 te255 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te256 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-2746) 60) (dP 2907 60)), (.Icc (dP (-1152921504606849743) 60) (dP (-1152921504606844081) 60)))
theorem tv256 : TrigWitnessValid 256 te256 :=
  trigWitness_step 255 te255 te256 tv255 (by decide +kernel : trigWitnessStepCheck te255 te256 = true)
def te257 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384215525) 60) (dP (-14148120384209801) 60)), (.Icc (dP (-1152834691737942175) 60) (dP (-1152834691737936442) 60)))
theorem tv257 : TrigWitnessValid 257 te257 :=
  trigWitness_step 256 te256 te257 tv256 (by decide +kernel : trigWitnessStepCheck te256 te257 = true)
def te258 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113539319) 60) (dP (-28294110113533523) 60)), (.Icc (dP (-1152574266204918134) 60) (dP (-1152574266204912328) 60)))
theorem tv258 : TrigWitnessValid 258 te258 :=
  trigWitness_step 257 te257 te258 tv257 (by decide +kernel : trigWitnessStepCheck te257 te258 = true)
def te259 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838853953932) 60) (dP (-42435838853948062) 60)), (.Icc (dP (-1152140267226904973) 60) (dP (-1152140267226899093) 60)))
theorem tv259 : TrigWitnessValid 259 te259 :=
  trigWitness_step 258 te258 te259 tv258 (by decide +kernel : trigWitnessStepCheck te258 te259 = true)
def te260 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913128423) 60) (dP (-56571176913122479) 60)), (.Icc (dP (-1151532760162552407) 60) (dP (-1151532760162546452) 60)))
theorem tv260 : TrigWitnessValid 260 te260 :=
  trigWitness_step 259 te259 te260 tv259 (by decide +kernel : trigWitnessStepCheck te259 te260 = true)
def te261 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561144940) 60) (dP (-70697995561138921) 60)), (.Icc (dP (-1150751836500189740) 60) (dP (-1150751836500183710) 60)))
theorem tv261 : TrigWitnessValid 261 te261 :=
  trigWitness_step 260 te260 te261 tv260 (by decide +kernel : trigWitnessStepCheck te260 te261 = true)
def te262 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351077615) 60) (dP (-84814167351071519) 60)), (.Icc (dP (-1149797613844048062) 60) (dP (-1149797613844041955) 60)))
theorem tv262 : TrigWitnessValid 262 te262 :=
  trigWitness_step 261 te261 te262 tv261 (by decide +kernel : trigWitnessStepCheck te261 te262 = true)
def te263 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439378244) 60) (dP (-98917566439372071) 60)), (.Icc (dP (-1148670235896549480) 60) (dP (-1148670235896543296) 60)))
theorem tv263 : TrigWitnessValid 263 te263 :=
  trigWitness_step 262 te262 te263 tv262 (by decide +kernel : trigWitnessStepCheck te262 te263 = true)
def te264 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906020509) 60) (dP (-113006068906014257) 60)), (.Icc (dP (-1147369872436666066) 60) (dP (-1147369872436659804) 60)))
theorem tv264 : TrigWitnessValid 264 te264 :=
  trigWitness_step 263 te263 te264 tv263 (by decide +kernel : trigWitnessStepCheck te263 te264 = true)
def te265 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074354517) 60) (dP (-127077553074348185) 60)), (.Icc (dP (-1145896719294351766) 60) (dP (-1145896719294345425) 60)))
theorem tv265 : TrigWitnessValid 265 te265 :=
  trigWitness_step 264 te264 te265 tv264 (by decide +kernel : trigWitnessStepCheck te264 te265 = true)
def te266 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830623505) 60) (dP (-141129899830617092) 60)), (.Icc (dP (-1144250998321051129) 60) (dP (-1144250998321044707) 60)))
theorem tv266 : TrigWitnessValid 266 te266 :=
  trigWitness_step 265 te265 te266 tv265 (by decide +kernel : trigWitnessStepCheck te265 te266 = true)
def te267 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943094570) 60) (dP (-155160992943088077) 60)), (.Icc (dP (-1142432957356289297) 60) (dP (-1142432957356282793) 60)))
theorem tv267 : TrigWitnessValid 267 te267 :=
  trigWitness_step 266 te266 te267 tv266 (by decide +kernel : trigWitnessStepCheck te266 te267 = true)
def te268 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380755393) 60) (dP (-169168719380748818) 60)), (.Icc (dP (-1140442870190348282) 60) (dP (-1140442870190341696) 60)))
theorem tv268 : TrigWitnessValid 268 te268 :=
  trigWitness_step 267 te267 te268 tv267 (by decide +kernel : trigWitnessStepCheck te267 te268 = true)
def te269 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631528928) 60) (dP (-183150969631522271) 60)), (.Icc (dP (-1138281036523035159) 60) (dP (-1138281036523028490) 60)))
theorem tv269 : TrigWitnessValid 269 te269 :=
  trigWitness_step 268 te268 te269 tv268 (by decide +kernel : trigWitnessStepCheck te268 te269 = true)
def te270 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638019958168) 60) (dP (-197105638019951427) 60)), (.Icc (dP (-1135947781918548378) 60) (dP (-1135947781918541624) 60)))
theorem tv270 : TrigWitnessValid 270 te270 :=
  trigWitness_step 269 te269 te270 tv269 (by decide +kernel : trigWitnessStepCheck te269 te270 = true)
def te271 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024313120) 60) (dP (-211030623024306293) 60)), (.Icc (dP (-1133443457756448988) 60) (dP (-1133443457756442148) 60)))
theorem tv271 : TrigWitnessValid 271 te271 :=
  trigWitness_step 270 te270 te271 tv270 (by decide +kernel : trigWitnessStepCheck te270 te271 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te272 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593072248) 60) (dP (-224923827593065334) 60)), (.Icc (dP (-1130768441178744173) 60) (dP (-1130768441178737246) 60)))
theorem tv272 : TrigWitnessValid 272 te272 :=
  trigWitness_step 271 te271 te272 tv271 (by decide +kernel : trigWitnessStepCheck te271 te272 = true)
def te273 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460730720) 60) (dP (-238783159460723718) 60)), (.Icc (dP (-1127923135033091051) 60) (dP (-1127923135033084037) 60)))
theorem tv273 : TrigWitnessValid 273 te273 :=
  trigWitness_step 272 te272 te273 tv272 (by decide +kernel : trigWitnessStepCheck te272 te273 = true)
def te274 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462887896) 60) (dP (-252606531462880805) 60)), (.Icc (dP (-1124907967812129299) 60) (dP (-1124907967812122197) 60)))
theorem tv274 : TrigWitnessValid 274 te274 :=
  trigWitness_step 273 te273 te274 tv273 (by decide +kernel : trigWitnessStepCheck te273 te274 = true)
def te275 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850566608) 60) (dP (-266391861850559428) 60)), (.Icc (dP (-1121723393588951738) 60) (dP (-1121723393588944547) 60)))
theorem tv275 : TrigWitnessValid 275 te275 :=
  trigWitness_step 274 te274 te275 tv274 (by decide +kernel : trigWitnessStepCheck te274 te275 = true)
def te276 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603716902) 60) (dP (-280137074603709632) 60)), (.Icc (dP (-1118369891948722593) 60) (dP (-1118369891948715312) 60)))
theorem tv276 : TrigWitnessValid 276 te276 :=
  trigWitness_step 275 te275 te276 tv275 (by decide +kernel : trigWitnessStepCheck te275 te276 = true)
def te277 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743857021) 60) (dP (-293840099743849659) 60)), (.Icc (dP (-1114847967916453735) 60) (dP (-1114847967916446362) 60)))
theorem tv277 : TrigWitnessValid 277 te277 :=
  trigWitness_step 276 te276 te277 tv276 (by decide +kernel : trigWitnessStepCheck te276 te277 = true)
def te278 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645804547) 60) (dP (-307498873645797092) 60)), (.Icc (dP (-1111158151880949769) 60) (dP (-1111158151880942303) 60)))
theorem tv278 : TrigWitnessValid 278 te278 :=
  trigWitness_step 277 te277 te278 tv277 (by decide +kernel : trigWitnessStepCheck te277 te278 = true)
def te279 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348450765) 60) (dP (-321111339348443217) 60)), (.Icc (dP (-1107300999514933431) 60) (dP (-1107300999514925871) 60)))
theorem tv279 : TrigWitnessValid 279 te279 :=
  trigWitness_step 278 te278 te279 tv278 (by decide +kernel : trigWitnessStepCheck te278 te279 = true)
def te280 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864531442) 60) (dP (-334675446864523798) 60)), (.Icc (dP (-1103277091691363322) 60) (dP (-1103277091691355666) 60)))
theorem tv280 : TrigWitnessValid 280 te280 :=
  trigWitness_step 279 te279 te280 tv279 (by decide +kernel : trigWitnessStepCheck te279 te280 = true)
def te281 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489347363) 60) (dP (-348189153489339623) 60)), (.Icc (dP (-1099087034395956575) 60) (dP (-1099087034395948823) 60)))
theorem tv281 : TrigWitnessValid 281 te281 :=
  trigWitness_step 280 te280 te281 tv280 (by decide +kernel : trigWitnessStepCheck te280 te281 = true)
def te282 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108388152) 60) (dP (-361650424108380314) 60)), (.Icc (dP (-1094731458635929638) 60) (dP (-1094731458635921787) 60)))
theorem tv282 : TrigWitnessValid 282 te282 :=
  trigWitness_step 281 te281 te282 tv281 (by decide +kernel : trigWitnessStepCheck te281 te282 = true)
def te283 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503813025) 60) (dP (-375057231503805088) 60)), (.Icc (dP (-1090211020344970902) 60) (dP (-1090211020344962953) 60)))
theorem tv283 : TrigWitnessValid 283 te283 :=
  trigWitness_step 282 te282 te283 tv282 (by decide +kernel : trigWitnessStepCheck te282 te283 = true)
def te284 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659742344) 60) (dP (-388407556659734308) 60)), (.Icc (dP (-1085526400284459508) 60) (dP (-1085526400284451459) 60)))
theorem tv284 : TrigWitnessValid 284 te284 :=
  trigWitness_step 283 te283 te284 tv283 (by decide +kernel : trigWitnessStepCheck te283 te284 = true)
def te285 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066313982) 60) (dP (-401699389066305845) 60)), (.Icc (dP (-1080678303940945182) 60) (dP (-1080678303940937032) 60)))
theorem tv285 : TrigWitnessValid 285 te285 :=
  trigWitness_step 284 te284 te285 tv284 (by decide +kernel : trigWitnessStepCheck te284 te285 = true)
def te286 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022458712) 60) (dP (-414930727022450472) 60)), (.Icc (dP (-1075667461419904557) 60) (dP (-1075667461419896304) 60)))
theorem tv286 : TrigWitnessValid 286 te286 :=
  trigWitness_step 285 te285 te286 tv285 (by decide +kernel : trigWitnessStepCheck te285 te286 = true)
def te287 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937349024) 60) (dP (-428099577937340680) 60)), (.Icc (dP (-1070494627335789974) 60) (dP (-1070494627335781618) 60)))
theorem tv287 : TrigWitnessValid 287 te287 :=
  trigWitness_step 286 te286 te287 tv286 (by decide +kernel : trigWitnessStepCheck te286 te287 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te288 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630475976) 60) (dP (-441203958630467526) 60)), (.Icc (dP (-1065160580698387323) 60) (dP (-1065160580698378861) 60)))
theorem tv288 : TrigWitnessValid 288 te288 :=
  trigWitness_step 287 te287 te288 tv287 (by decide +kernel : trigWitnessStepCheck te287 te288 = true)
def te289 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630308884) 60) (dP (-454241895630300327) 60)), (.Icc (dP (-1059666124795500030) 60) (dP (-1059666124795491462) 60)))
theorem tv289 : TrigWitnessValid 289 te289 :=
  trigWitness_step 288 te288 te289 tv288 (by decide +kernel : trigWitnessStepCheck te288 te289 = true)
def te290 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471492873) 60) (dP (-467211425471484208) 60)), (.Icc (dP (-1054012087071976874) 60) (dP (-1054012087071968198) 60)))
theorem tv290 : TrigWitnessValid 290 te290 :=
  trigWitness_step 289 te289 te290 tv289 (by decide +kernel : trigWitnessStepCheck te289 te290 = true)
def te291 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990539542) 60) (dP (-480110594990530768) 60)), (.Icc (dP (-1048199319005101831) 60) (dP (-1048199319005093047) 60)))
theorem tv291 : TrigWitnessValid 291 te291 :=
  trigWitness_step 290 te290 te291 tv290 (by decide +kernel : trigWitnessStepCheck te290 te291 = true)
def te292 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461619966197) 60) (dP (-492937461619957312) 60)), (.Icc (dP (-1042228695976364732) 60) (dP (-1042228695976355838) 60)))
theorem tv292 : TrigWitnessValid 292 te292 :=
  trigWitness_step 291 te291 te292 tv291 (by decide +kernel : trigWitnessStepCheck te291 te292 = true)
def te293 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680839370) 60) (dP (-505690093680830373) 60)), (.Icc (dP (-1036101117139632027) 60) (dP (-1036101117139623022) 60)))
theorem tv293 : TrigWitnessValid 293 te293 :=
  trigWitness_step 292 te292 te293 tv292 (by decide +kernel : trigWitnessStepCheck te292 te293 = true)
def te294 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673678560) 60) (dP (-518366570673669450) 60)), (.Icc (dP (-1029817505285737522) 60) (dP (-1029817505285728404) 60)))
theorem tv294 : TrigWitnessValid 294 te294 :=
  trigWitness_step 293 te293 te294 tv293 (by decide +kernel : trigWitnessStepCheck te293 te294 = true)
def te295 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567676392) 60) (dP (-530964983567667168) 60)), (.Icc (dP (-1023378806703513472) 60) (dP (-1023378806703504239) 60)))
theorem tv295 : TrigWitnessValid 295 te295 :=
  trigWitness_step 294 te294 te295 tv294 (by decide +kernel : trigWitnessStepCheck te294 te295 = true)
def te296 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088191636) 60) (dP (-543483435088182296) 60)), (.Icc (dP (-1016785991037282966) 60) (dP (-1016785991037273617) 60)))
theorem tv296 : TrigWitnessValid 296 te296 :=
  trigWitness_step 295 te295 te296 tv295 (by decide +kernel : trigWitnessStepCheck te295 te296 = true)
def te297 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002471785) 60) (dP (-555920040002462328) 60)), (.Icc (dP (-1010040051140835056) 60) (dP (-1010040051140825589) 60)))
theorem tv297 : TrigWitnessValid 297 te297 :=
  trigWitness_step 296 te296 te297 tv296 (by decide +kernel : trigWitnessStepCheck te296 te297 = true)
def te298 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403562176) 60) (dP (-568272925403552600) 60)), (.Icc (dP (-1003142002927904630) 60) (dP (-1003142002927895044) 60)))
theorem tv298 : TrigWitnessValid 298 te298 :=
  trigWitness_step 297 te297 te298 tv297 (by decide +kernel : trigWitnessStepCheck te297 te298 = true)
def te299 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992358890) 60) (dP (-580540230992349193) 60)), (.Icc (dP (-996092885219179540) 60) (dP (-996092885219169834) 60)))
theorem tv299 : TrigWitnessValid 299 te299 :=
  trigWitness_step 298 te298 te299 tv298 (by decide +kernel : trigWitnessStepCheck te298 te299 = true)
def te300 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357762949) 60) (dP (-592720109357753130) 60)), (.Icc (dP (-988893759585858027) 60) (dP (-988893759585848199) 60)))
theorem tv300 : TrigWitnessValid 300 te300 :=
  trigWitness_step 299 te299 te300 tv299 (by decide +kernel : trigWitnessStepCheck te299 te300 = true)
def te301 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254893638) 60) (dP (-604810726254883695) 60)), (.Icc (dP (-981545710189780004) 60) (dP (-981545710189770053) 60)))
theorem tv301 : TrigWitnessValid 301 te301 :=
  trigWitness_step 300 te300 te301 tv300 (by decide +kernel : trigWitnessStepCheck te300 te301 = true)
def te302 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881319032) 60) (dP (-616810260881308964) 60)), (.Icc (dP (-974049843620156271) 60) (dP (-974049843620146195) 60)))
theorem tv302 : TrigWitnessValid 302 te302 :=
  trigWitness_step 301 te301 te302 tv301 (by decide +kernel : trigWitnessStepCheck te301 te302 = true)
def te303 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151262148) 60) (dP (-628716906151251955) 60)), (.Icc (dP (-966407288726920248) 60) (dP (-966407288726910046) 60)))
theorem tv303 : TrigWitnessValid 303 te303 :=
  trigWitness_step 302 te302 te303 tv302 (by decide +kernel : trigWitnessStepCheck te302 te303 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te304 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967741417) 60) (dP (-640528868967731097) 60)), (.Icc (dP (-958619196450727332) 60) (dP (-958619196450717002) 60)))
theorem tv304 : TrigWitnessValid 304 te304 :=
  trigWitness_step 303 te303 te304 tv303 (by decide +kernel : trigWitnessStepCheck te303 te304 = true)
def te305 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492604491) 60) (dP (-652244370492594043) 60)), (.Icc (dP (-950686739649627462) 60) (dP (-950686739649617003) 60)))
theorem tv305 : TrigWitnessValid 305 te305 :=
  trigWitness_step 304 te304 te305 tv304 (by decide +kernel : trigWitnessStepCheck te304 te305 = true)
def te306 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414414728) 60) (dP (-663861646414404149) 60)), (.Icc (dP (-942611112922437014) 60) (dP (-942611112922426424) 60)))
theorem tv306 : TrigWitnessValid 306 te306 :=
  trigWitness_step 305 te305 te306 tv305 (by decide +kernel : trigWitnessStepCheck te305 te306 = true)
def te307 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214150001) 60) (dP (-675378947214139289) 60)), (.Icc (dP (-934393532428836614) 60) (dP (-934393532428825892) 60)))
theorem tv307 : TrigWitnessValid 307 te307 :=
  trigWitness_step 306 te306 te307 tv306 (by decide +kernel : trigWitnessStepCheck te306 te307 = true)
def te308 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428673832) 60) (dP (-686794538428662986) 60)), (.Icc (dP (-926035235706221962) 60) (dP (-926035235706211106) 60)))
theorem tv308 : TrigWitnessValid 308 te308 :=
  trigWitness_step 307 te307 te308 tv307 (by decide +kernel : trigWitnessStepCheck te307 te308 = true)
def te309 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911939159) 60) (dP (-698106700911928177) 60)), (.Icc (dP (-917537481483335251) 60) (dP (-917537481483324259) 60)))
theorem tv309 : TrigWitnessValid 309 te309 :=
  trigWitness_step 308 te308 te309 tv308 (by decide +kernel : trigWitnessStepCheck te308 te309 = true)
def te310 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093885406) 60) (dP (-709313731093874286) 60)), (.Icc (dP (-908901549490705252) 60) (dP (-908901549490694122) 60)))
theorem tv310 : TrigWitnessValid 310 te310 :=
  trigWitness_step 309 te309 te310 tv309 (by decide +kernel : trigWitnessStepCheck te309 te310 = true)
def te311 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941236989867) 60) (dP (-720413941236978609) 60)), (.Icc (dP (-900128740267924600) 60) (dP (-900128740267913331) 60)))
theorem tv311 : TrigWitnessValid 311 te311 :=
  trigWitness_step 310 te310 te311 tv310 (by decide +kernel : trigWitnessStepCheck te310 te311 = true)
def te312 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690434775) 60) (dP (-731405659690423376) 60)), (.Icc (dP (-891220374967793318) 60) (dP (-891220374967781908) 60)))
theorem tv312 : TrigWitnessValid 312 te312 :=
  trigWitness_step 311 te311 te312 tv311 (by decide +kernel : trigWitnessStepCheck te311 te312 = true)
def te313 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141851757) 60) (dP (-742287231141840215) 60)), (.Icc (dP (-882177795157358062) 60) (dP (-882177795157346510) 60)))
theorem tv313 : TrigWitnessValid 313 te313 :=
  trigWitness_step 312 te312 te313 tv312 (by decide +kernel : trigWitnessStepCheck te312 te313 = true)
def te314 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866605796) 60) (dP (-753057016866594109) 60)), (.Icc (dP (-873002362615877063) 60) (dP (-873002362615865366) 60)))
theorem tv314 : TrigWitnessValid 314 te314 :=
  trigWitness_step 313 te313 te314 tv313 (by decide +kernel : trigWitnessStepCheck te313 te314 = true)
def te315 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974581129) 60) (dP (-763713394974569296) 60)), (.Icc (dP (-863695459129741173) 60) (dP (-863695459129729330) 60)))
theorem tv315 : TrigWitnessValid 315 te315 :=
  trigWitness_step 314 te314 te315 tv314 (by decide +kernel : trigWitnessStepCheck te314 te315 = true)
def te316 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654431934) 60) (dP (-774254760654419953) 60)), (.Icc (dP (-854258486284381923) 60) (dP (-854258486284369932) 60)))
theorem tv316 : TrigWitnessValid 316 te316 :=
  trigWitness_step 315 te315 te316 tv315 (by decide +kernel : trigWitnessStepCheck te315 te316 = true)
def te317 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415261016) 60) (dP (-784679526415248886) 60)), (.Icc (dP (-844692865253197910) 60) (dP (-844692865253185769) 60)))
theorem tv317 : TrigWitnessValid 317 te317 :=
  trigWitness_step 316 te316 te317 tv316 (by decide +kernel : trigWitnessStepCheck te316 te317 = true)
def te318 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325690096) 60) (dP (-794986122325677815) 60)), (.Icc (dP (-835000036583531311) 60) (dP (-835000036583519019) 60)))
theorem tv318 : TrigWitnessValid 318 te318 :=
  trigWitness_step 317 te317 te318 tv317 (by decide +kernel : trigWitnessStepCheck te317 te318 = true)
def te319 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250285703) 60) (dP (-805172996250273268) 60)), (.Icc (dP (-825181459979726752) 60) (dP (-825181459979714307) 60)))
theorem tv319 : TrigWitnessValid 319 te319 :=
  trigWitness_step 318 te318 te319 tv318 (by decide +kernel : trigWitnessStepCheck te318 te319 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te320 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083305060) 60) (dP (-815238614083292470) 60)), (.Icc (dP (-815238614083305203) 60) (dP (-815238614083292603) 60)))
theorem tv320 : TrigWitnessValid 320 te320 :=
  trigWitness_step 319 te319 te320 tv319 (by decide +kernel : trigWitnessStepCheck te319 te320 = true)
def te321 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979726766) 60) (dP (-825181459979714020) 60)), (.Icc (dP (-805172996250286003) 60) (dP (-805172996250273247) 60)))
theorem tv321 : TrigWitnessValid 321 te321 :=
  trigWitness_step 320 te320 te321 tv320 (by decide +kernel : trigWitnessStepCheck te320 te321 = true)
def te322 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583531483) 60) (dP (-835000036583518578) 60)), (.Icc (dP (-794986122325690553) 60) (dP (-794986122325677638) 60)))
theorem tv322 : TrigWitnessValid 322 te322 :=
  trigWitness_step 321 te321 te322 tv321 (by decide +kernel : trigWitnessStepCheck te321 te322 = true)
def te323 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253198240) 60) (dP (-844692865253185174) 60)), (.Icc (dP (-784679526415261630) 60) (dP (-784679526415248554) 60)))
theorem tv323 : TrigWitnessValid 323 te323 :=
  trigWitness_step 322 te322 te323 tv322 (by decide +kernel : trigWitnessStepCheck te322 te323 = true)
def te324 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284382411) 60) (dP (-854258486284369182) 60)), (.Icc (dP (-774254760654432706) 60) (dP (-774254760654419467) 60)))
theorem tv324 : TrigWitnessValid 324 te324 :=
  trigWitness_step 323 te323 te324 tv323 (by decide +kernel : trigWitnessStepCheck te323 te324 = true)
def te325 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129741818) 60) (dP (-863695459129728425) 60)), (.Icc (dP (-763713394974582058) 60) (dP (-763713394974568655) 60)))
theorem tv325 : TrigWitnessValid 325 te325 :=
  trigWitness_step 324 te324 te325 tv324 (by decide +kernel : trigWitnessStepCheck te324 te325 = true)
def te326 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615877866) 60) (dP (-873002362615864306) 60)), (.Icc (dP (-753057016866606883) 60) (dP (-753057016866593313) 60)))
theorem tv326 : TrigWitnessValid 326 te326 :=
  trigWitness_step 325 te325 te326 tv325 (by decide +kernel : trigWitnessStepCheck te325 te326 = true)
def te327 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157359024) 60) (dP (-882177795157345295) 60)), (.Icc (dP (-742287231141853002) 60) (dP (-742287231141839263) 60)))
theorem tv327 : TrigWitnessValid 327 te327 :=
  trigWitness_step 326 te326 te327 tv326 (by decide +kernel : trigWitnessStepCheck te326 te327 = true)
def te328 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967794438) 60) (dP (-891220374967780538) 60)), (.Icc (dP (-731405659690436178) 60) (dP (-731405659690422268) 60)))
theorem tv328 : TrigWitnessValid 328 te328 :=
  trigWitness_step 327 te327 te328 tv327 (by decide +kernel : trigWitnessStepCheck te327 te328 = true)
def te329 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267925878) 60) (dP (-900128740267911805) 60)), (.Icc (dP (-720413941236991429) 60) (dP (-720413941236977345) 60)))
theorem tv329 : TrigWitnessValid 329 te329 :=
  trigWitness_step 328 te328 te329 tv328 (by decide +kernel : trigWitnessStepCheck te328 te329 = true)
def te330 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490706689) 60) (dP (-908901549490692441) 60)), (.Icc (dP (-709313731093887125) 60) (dP (-709313731093872867) 60)))
theorem tv330 : TrigWitnessValid 330 te330 :=
  trigWitness_step 329 te329 te330 tv329 (by decide +kernel : trigWitnessStepCheck te329 te330 = true)
def te331 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483336847) 60) (dP (-917537481483322422) 60)), (.Icc (dP (-698106700911941037) 60) (dP (-698106700911926602) 60)))
theorem tv331 : TrigWitnessValid 331 te331 :=
  trigWitness_step 330 te330 te331 tv330 (by decide +kernel : trigWitnessStepCheck te330 te331 = true)
def te332 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706223718) 60) (dP (-926035235706209113) 60)), (.Icc (dP (-686794538428675868) 60) (dP (-686794538428661254) 60)))
theorem tv332 : TrigWitnessValid 332 te332 :=
  trigWitness_step 331 te331 te332 tv331 (by decide +kernel : trigWitnessStepCheck te331 te332 = true)
def te333 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428838531) 60) (dP (-934393532428823744) 60)), (.Icc (dP (-675378947214152195) 60) (dP (-675378947214137400) 60)))
theorem tv333 : TrigWitnessValid 333 te333 :=
  trigWitness_step 332 te332 te333 tv332 (by decide +kernel : trigWitnessStepCheck te332 te333 = true)
def te334 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922439090) 60) (dP (-942611112922424120) 60)), (.Icc (dP (-663861646414417081) 60) (dP (-663861646414402102) 60)))
theorem tv334 : TrigWitnessValid 334 te334 :=
  trigWitness_step 333 te333 te334 tv333 (by decide +kernel : trigWitnessStepCheck te333 te334 = true)
def te335 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649629698) 60) (dP (-950686739649614542) 60)), (.Icc (dP (-652244370492607004) 60) (dP (-652244370492591839) 60)))
theorem tv335 : TrigWitnessValid 335 te335 :=
  trigWitness_step 334 te334 te335 tv334 (by decide +kernel : trigWitnessStepCheck te334 te335 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te336 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450729729) 60) (dP (-958619196450714384) 60)), (.Icc (dP (-640528868967744090) 60) (dP (-640528868967728736) 60)))
theorem tv336 : TrigWitnessValid 336 te336 :=
  trigWitness_step 335 te335 te336 tv335 (by decide +kernel : trigWitnessStepCheck te335 te336 = true)
def te337 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726922806) 60) (dP (-966407288726907270) 60)), (.Icc (dP (-628716906151264981) 60) (dP (-628716906151249436) 60)))
theorem tv337 : TrigWitnessValid 337 te337 :=
  trigWitness_step 336 te336 te337 tv336 (by decide +kernel : trigWitnessStepCheck te336 te337 = true)
def te338 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620158990) 60) (dP (-974049843620143260) 60)), (.Icc (dP (-616810260881322025) 60) (dP (-616810260881306287) 60)))
theorem tv338 : TrigWitnessValid 338 te338 :=
  trigWitness_step 337 te337 te338 tv337 (by decide +kernel : trigWitnessStepCheck te337 te338 = true)
def te339 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189782884) 60) (dP (-981545710189766960) 60)), (.Icc (dP (-604810726254896792) 60) (dP (-604810726254880859) 60)))
theorem tv339 : TrigWitnessValid 339 te339 :=
  trigWitness_step 338 te338 te339 tv338 (by decide +kernel : trigWitnessStepCheck te338 te339 = true)
def te340 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585861069) 60) (dP (-988893759585844947) 60)), (.Icc (dP (-592720109357766265) 60) (dP (-592720109357750135) 60)))
theorem tv340 : TrigWitnessValid 340 te340 :=
  trigWitness_step 339 te339 te340 tv339 (by decide +kernel : trigWitnessStepCheck te339 te340 = true)
def te341 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219182745) 60) (dP (-996092885219166422) 60)), (.Icc (dP (-580540230992362368) 60) (dP (-580540230992346038) 60)))
theorem tv341 : TrigWitnessValid 341 te341 :=
  trigWitness_step 340 te340 te341 tv340 (by decide +kernel : trigWitnessStepCheck te340 te341 = true)
def te342 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927907998) 60) (dP (-1003142002927891473) 60)), (.Icc (dP (-568272925403565817) 60) (dP (-568272925403549284) 60)))
theorem tv342 : TrigWitnessValid 342 te342 :=
  trigWitness_step 341 te341 te342 tv341 (by decide +kernel : trigWitnessStepCheck te341 te342 = true)
def te343 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140838588) 60) (dP (-1010040051140821858) 60)), (.Icc (dP (-555920040002475589) 60) (dP (-555920040002458850) 60)))
theorem tv343 : TrigWitnessValid 343 te343 :=
  trigWitness_step 342 te342 te343 tv342 (by decide +kernel : trigWitnessStepCheck te342 te343 = true)
def te344 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037286663) 60) (dP (-1016785991037269725) 60)), (.Icc (dP (-543483435088195604) 60) (dP (-543483435088178657) 60)))
theorem tv344 : TrigWitnessValid 344 te344 :=
  trigWitness_step 343 te343 te344 tv343 (by decide +kernel : trigWitnessStepCheck te343 te344 = true)
def te345 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703517334) 60) (dP (-1023378806703500186) 60)), (.Icc (dP (-530964983567680524) 60) (dP (-530964983567663367) 60)))
theorem tv345 : TrigWitnessValid 345 te345 :=
  trigWitness_step 344 te344 te345 tv344 (by decide +kernel : trigWitnessStepCheck te344 te345 = true)
def te346 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285741550) 60) (dP (-1029817505285724189) 60)), (.Icc (dP (-518366570673682856) 60) (dP (-518366570673665487) 60)))
theorem tv346 : TrigWitnessValid 346 te346 :=
  trigWitness_step 345 te345 te346 tv345 (by decide +kernel : trigWitnessStepCheck te345 te346 = true)
def te347 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139636221) 60) (dP (-1036101117139618645) 60)), (.Icc (dP (-505690093680843831) 60) (dP (-505690093680826248) 60)))
theorem tv347 : TrigWitnessValid 347 te347 :=
  trigWitness_step 346 te346 te347 tv346 (by decide +kernel : trigWitnessStepCheck te346 te347 = true)
def te348 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976369093) 60) (dP (-1042228695976351299) 60)), (.Icc (dP (-492937461619970824) 60) (dP (-492937461619953024) 60)))
theorem tv348 : TrigWitnessValid 348 te348 :=
  trigWitness_step 347 te347 te348 tv347 (by decide +kernel : trigWitnessStepCheck te347 te348 = true)
def te349 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005106359) 60) (dP (-1048199319005088344) 60)), (.Icc (dP (-480110594990544335) 60) (dP (-480110594990526315) 60)))
theorem tv349 : TrigWitnessValid 349 te349 :=
  trigWitness_step 348 te348 te349 tv348 (by decide +kernel : trigWitnessStepCheck te348 te349 = true)
def te350 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071981570) 60) (dP (-1054012087071963331) 60)), (.Icc (dP (-467211425471497832) 60) (dP (-467211425471479589) 60)))
theorem tv350 : TrigWitnessValid 350 te350 :=
  trigWitness_step 349 te349 te350 tv349 (by decide +kernel : trigWitnessStepCheck te349 te350 = true)
def te351 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795504895) 60) (dP (-1059666124795486430) 60)), (.Icc (dP (-454241895630314010) 60) (dP (-454241895630295541) 60)))
theorem tv351 : TrigWitnessValid 351 te351 :=
  trigWitness_step 350 te350 te351 tv350 (by decide +kernel : trigWitnessStepCheck te350 te351 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te352 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698392357) 60) (dP (-1065160580698373663) 60)), (.Icc (dP (-441203958630481271) 60) (dP (-441203958630462574) 60)))
theorem tv352 : TrigWitnessValid 352 te352 :=
  trigWitness_step 351 te351 te352 tv351 (by decide +kernel : trigWitnessStepCheck te351 te352 = true)
def te353 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335795178) 60) (dP (-1070494627335776252) 60)), (.Icc (dP (-428099577937354488) 60) (dP (-428099577937335560) 60)))
theorem tv353 : TrigWitnessValid 353 te353 :=
  trigWitness_step 352 te352 te353 tv352 (by decide +kernel : trigWitnessStepCheck te352 te353 = true)
def te354 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419909931) 60) (dP (-1075667461419890771) 60)), (.Icc (dP (-414930727022464346) 60) (dP (-414930727022445184) 60)))
theorem tv354 : TrigWitnessValid 354 te354 :=
  trigWitness_step 353 te353 te354 tv353 (by decide +kernel : trigWitnessStepCheck te353 te354 = true)
def te355 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940950727) 60) (dP (-1080678303940931331) 60)), (.Icc (dP (-401699389066319786) 60) (dP (-401699389066300388) 60)))
theorem tv355 : TrigWitnessValid 355 te355 :=
  trigWitness_step 354 te354 te355 tv354 (by decide +kernel : trigWitnessStepCheck te354 te355 = true)
def te356 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284465225) 60) (dP (-1085526400284445590) 60)), (.Icc (dP (-388407556659748319) 60) (dP (-388407556659728681) 60)))
theorem tv356 : TrigWitnessValid 356 te356 :=
  trigWitness_step 355 te355 te356 tv355 (by decide +kernel : trigWitnessStepCheck te355 te356 = true)
def te357 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344976793) 60) (dP (-1090211020344956914) 60)), (.Icc (dP (-375057231503819172) 60) (dP (-375057231503799291) 60)))
theorem tv357 : TrigWitnessValid 357 te357 :=
  trigWitness_step 356 te356 te357 tv356 (by decide +kernel : trigWitnessStepCheck te356 te357 = true)
def te358 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635935703) 60) (dP (-1094731458635915578) 60)), (.Icc (dP (-361650424108394472) 60) (dP (-361650424108374345) 60)))
theorem tv358 : TrigWitnessValid 358 te358 :=
  trigWitness_step 357 te357 te358 tv357 (by decide +kernel : trigWitnessStepCheck te357 te358 = true)
def te359 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395962816) 60) (dP (-1099087034395942442) 60)), (.Icc (dP (-348189153489353858) 60) (dP (-348189153489333482) 60)))
theorem tv359 : TrigWitnessValid 359 te359 :=
  trigWitness_step 358 te358 te359 tv358 (by decide +kernel : trigWitnessStepCheck te358 te359 = true)
def te360 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691369738) 60) (dP (-1103277091691349113) 60)), (.Icc (dP (-334675446864538111) 60) (dP (-334675446864517483) 60)))
theorem tv360 : TrigWitnessValid 360 te360 :=
  trigWitness_step 359 te359 te360 tv359 (by decide +kernel : trigWitnessStepCheck te359 te360 = true)
def te361 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514940024) 60) (dP (-1107300999514919144) 60)), (.Icc (dP (-321111339348457610) 60) (dP (-321111339348436727) 60)))
theorem tv361 : TrigWitnessValid 361 te361 :=
  trigWitness_step 360 te360 te361 tv360 (by decide +kernel : trigWitnessStepCheck te360 te361 = true)
def te362 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880956540) 60) (dP (-1111158151880935402) 60)), (.Icc (dP (-307498873645811569) 60) (dP (-307498873645790428) 60)))
theorem tv362 : TrigWitnessValid 362 te362 :=
  trigWitness_step 361 te361 te362 tv361 (by decide +kernel : trigWitnessStepCheck te361 te362 = true)
def te363 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916460685) 60) (dP (-1114847967916439286) 60)), (.Icc (dP (-293840099743864221) 60) (dP (-293840099743842819) 60)))
theorem tv363 : TrigWitnessValid 363 te363 :=
  trigWitness_step 362 te362 te363 tv362 (by decide +kernel : trigWitnessStepCheck te362 te363 = true)
def te364 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948729722) 60) (dP (-1118369891948708059) 60)), (.Icc (dP (-280137074603724281) 60) (dP (-280137074603702614) 60)))
theorem tv364 : TrigWitnessValid 364 te364 :=
  trigWitness_step 363 te363 te364 tv363 (by decide +kernel : trigWitnessStepCheck te363 te364 = true)
def te365 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588959047) 60) (dP (-1121723393588937117) 60)), (.Icc (dP (-266391861850574166) 60) (dP (-266391861850552232) 60)))
theorem tv365 : TrigWitnessValid 365 te365 :=
  trigWitness_step 364 te364 te365 tv364 (by decide +kernel : trigWitnessStepCheck te364 te365 = true)
def te366 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812136790) 60) (dP (-1124907967812114589) 60)), (.Icc (dP (-252606531462895635) 60) (dP (-252606531462873430) 60)))
theorem tv366 : TrigWitnessValid 366 te366 :=
  trigWitness_step 365 te365 te366 tv365 (by decide +kernel : trigWitnessStepCheck te365 te366 = true)
def te367 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033098724) 60) (dP (-1127923135033076250) 60)), (.Icc (dP (-238783159460738642) 60) (dP (-238783159460716162) 60)))
theorem tv367 : TrigWitnessValid 367 te367 :=
  trigWitness_step 366 te366 te367 tv366 (by decide +kernel : trigWitnessStepCheck te366 te367 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te368 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178752030) 60) (dP (-1130768441178729279) 60)), (.Icc (dP (-224923827593080353) 60) (dP (-224923827593057596) 60)))
theorem tv368 : TrigWitnessValid 368 te368 :=
  trigWitness_step 367 te367 te368 tv367 (by decide +kernel : trigWitnessStepCheck te367 te368 = true)
def te369 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756457030) 60) (dP (-1133443457756433999) 60)), (.Icc (dP (-211030623024321409) 60) (dP (-211030623024298372) 60)))
theorem tv369 : TrigWitnessValid 369 te369 :=
  trigWitness_step 368 te368 te369 tv368 (by decide +kernel : trigWitnessStepCheck te368 te369 = true)
def te370 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918556607) 60) (dP (-1135947781918533292) 60)), (.Icc (dP (-197105638019966642) 60) (dP (-197105638019943321) 60)))
theorem tv370 : TrigWitnessValid 370 te370 :=
  trigWitness_step 369 te369 te370 tv369 (by decide +kernel : trigWitnessStepCheck te369 te370 = true)
def te371 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523043576) 60) (dP (-1138281036523019974) 60)), (.Icc (dP (-183150969631537588) 60) (dP (-183150969631513980) 60)))
theorem tv371 : TrigWitnessValid 371 te371 :=
  trigWitness_step 370 te370 te371 tv370 (by decide +kernel : trigWitnessStepCheck te370 te371 = true)
def te372 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190356888) 60) (dP (-1140442870190332995) 60)), (.Icc (dP (-169168719380764240) 60) (dP (-169168719380740341) 60)))
theorem tv372 : TrigWitnessValid 372 te372 :=
  trigWitness_step 371 te371 te372 tv371 (by decide +kernel : trigWitnessStepCheck te371 te372 = true)
def te373 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356298093) 60) (dP (-1142432957356273906) 60)), (.Icc (dP (-155160992943103606) 60) (dP (-155160992943079412) 60)))
theorem tv373 : TrigWitnessValid 373 te373 :=
  trigWitness_step 372 te372 te373 tv372 (by decide +kernel : trigWitnessStepCheck te372 te373 = true)
def te374 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321060117) 60) (dP (-1144250998321035632) 60)), (.Icc (dP (-141129899830632730) 60) (dP (-141129899830608239) 60)))
theorem tv374 : TrigWitnessValid 374 te374 :=
  trigWitness_step 373 te373 te374 tv373 (by decide +kernel : trigWitnessStepCheck te373 te374 = true)
def te375 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294360947) 60) (dP (-1145896719294336161) 60)), (.Icc (dP (-127077553074363935) 60) (dP (-127077553074339141) 60)))
theorem tv375 : TrigWitnessValid 375 te375 :=
  trigWitness_step 374 te374 te375 tv374 (by decide +kernel : trigWitnessStepCheck te374 te375 = true)
def te376 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436675441) 60) (dP (-1147369872436650350) 60)), (.Icc (dP (-113006068906030120) 60) (dP (-113006068906005021) 60)))
theorem tv376 : TrigWitnessValid 376 te376 :=
  trigWitness_step 375 te375 te376 tv375 (by decide +kernel : trigWitnessStepCheck te375 te376 = true)
def te377 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896559050) 60) (dP (-1148670235896533650) 60)), (.Icc (dP (-98917566439388050) 60) (dP (-98917566439362642) 60)))
theorem tv377 : TrigWitnessValid 377 te377 :=
  trigWitness_step 376 te376 te377 tv376 (by decide +kernel : trigWitnessStepCheck te376 te377 = true)
def te378 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844057829) 60) (dP (-1149797613844032116) 60)), (.Icc (dP (-84814167351087617) 60) (dP (-84814167351061896) 60)))
theorem tv378 : TrigWitnessValid 378 te378 :=
  trigWitness_step 377 te377 te378 tv377 (by decide +kernel : trigWitnessStepCheck te377 te378 = true)
def te379 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500199706) 60) (dP (-1150751836500173676) 60)), (.Icc (dP (-70697995561155139) 60) (dP (-70697995561129101) 60)))
theorem tv379 : TrigWitnessValid 379 te379 :=
  trigWitness_step 378 te378 te379 tv378 (by decide +kernel : trigWitnessStepCheck te378 te379 = true)
def te380 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162562573) 60) (dP (-1151532760162536223) 60)), (.Icc (dP (-56571176913138820) 60) (dP (-56571176913112462) 60)))
theorem tv380 : TrigWitnessValid 380 te380 :=
  trigWitness_step 379 te379 te380 tv379 (by decide +kernel : trigWitnessStepCheck te379 te380 = true)
def te381 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226915341) 60) (dP (-1152140267226888666) 60)), (.Icc (dP (-42435838853964529) 60) (dP (-42435838853937846) 60)))
theorem tv381 : TrigWitnessValid 381 te381 :=
  trigWitness_step 380 te380 te381 tv380 (by decide +kernel : trigWitnessStepCheck te380 te381 = true)
def te382 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204928705) 60) (dP (-1152574266204901702) 60)), (.Icc (dP (-28294110113550117) 60) (dP (-28294110113523106) 60)))
theorem tv382 : TrigWitnessValid 382 te382 :=
  trigWitness_step 381 te381 te382 tv381 (by decide +kernel : trigWitnessStepCheck te381 te382 = true)
def te383 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737952950) 60) (dP (-1152834691737925615) 60)), (.Icc (dP (-14148120384226525) 60) (dP (-14148120384199182) 60)))
theorem tv383 : TrigWitnessValid 383 te383 :=
  trigWitness_step 382 te382 te383 tv382 (by decide +kernel : trigWitnessStepCheck te382 te383 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te384 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152921504606860724) 60) (dP (-1152921504606833052) 60)), (.Icc (dP (-13950) 60) (dP 13729 60)))
theorem tv384 : TrigWitnessValid 384 te384 :=
  trigWitness_step 383 te383 te384 tv383 (by decide +kernel : trigWitnessStepCheck te383 te384 = true)
def te385 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737953291) 60) (dP (-1152834691737925279) 60)), (.Icc (dP 14148120384198624 60) (dP 14148120384226642 60)))
theorem tv385 : TrigWitnessValid 385 te385 :=
  trigWitness_step 384 te384 te385 tv384 (by decide +kernel : trigWitnessStepCheck te384 te385 = true)
def te386 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204929387) 60) (dP (-1152574266204901030) 60)), (.Icc (dP 28294110113522210 60) (dP 28294110113550572 60)))
theorem tv386 : TrigWitnessValid 386 te386 :=
  trigWitness_step 385 te385 te386 tv385 (by decide +kernel : trigWitnessStepCheck te385 te386 = true)
def te387 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226916363) 60) (dP (-1152140267226887657) 60)), (.Icc (dP 42435838853936611 60) (dP 42435838853965322 60)))
theorem tv387 : TrigWitnessValid 387 te387 :=
  trigWitness_step 386 te386 te387 tv386 (by decide +kernel : trigWitnessStepCheck te386 te387 = true)
def te388 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162563936) 60) (dP (-1151532760162534877) 60)), (.Icc (dP 56571176913110887 60) (dP 56571176913139951 60)))
theorem tv388 : TrigWitnessValid 388 te388 :=
  trigWitness_step 387 te387 te388 tv387 (by decide +kernel : trigWitnessStepCheck te387 te388 = true)
def te389 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500201410) 60) (dP (-1150751836500171993) 60)), (.Icc (dP 70697995561127187 60) (dP 70697995561156608 60)))
theorem tv389 : TrigWitnessValid 389 te389 :=
  trigWitness_step 388 te388 te389 tv388 (by decide +kernel : trigWitnessStepCheck te388 te389 = true)
def te390 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844059875) 60) (dP (-1149797613844030096) 60)), (.Icc (dP 84814167351059642 60) (dP 84814167351089425 60)))
theorem tv390 : TrigWitnessValid 390 te390 :=
  trigWitness_step 389 te389 te390 tv389 (by decide +kernel : trigWitnessStepCheck te389 te390 = true)
def te391 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896561438) 60) (dP (-1148670235896531293) 60)), (.Icc (dP 98917566439360049 60) (dP 98917566439390198 60)))
theorem tv391 : TrigWitnessValid 391 te391 :=
  trigWitness_step 390 te390 te391 tv390 (by decide +kernel : trigWitnessStepCheck te390 te391 = true)
def te392 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436678170) 60) (dP (-1147369872436647655) 60)), (.Icc (dP 113006068906002088 60) (dP 113006068906032608 60)))
theorem tv392 : TrigWitnessValid 392 te392 :=
  trigWitness_step 391 te391 te392 tv391 (by decide +kernel : trigWitnessStepCheck te391 te392 = true)
def te393 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294364018) 60) (dP (-1145896719294333128) 60)), (.Icc (dP 127077553074335868 60) (dP 127077553074366764 60)))
theorem tv393 : TrigWitnessValid 393 te393 :=
  trigWitness_step 392 te392 te393 tv392 (by decide +kernel : trigWitnessStepCheck te392 te393 = true)
def te394 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321063531) 60) (dP (-1144250998321032261) 60)), (.Icc (dP 141129899830604625 60) (dP 141129899830635901 60)))
theorem tv394 : TrigWitnessValid 394 te394 :=
  trigWitness_step 393 te393 te394 tv393 (by decide +kernel : trigWitnessStepCheck te393 te394 = true)
def te395 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356301851) 60) (dP (-1142432957356270196) 60)), (.Icc (dP 155160992943075458 60) (dP 155160992943107118 60)))
theorem tv395 : TrigWitnessValid 395 te395 :=
  trigWitness_step 394 te394 te395 tv394 (by decide +kernel : trigWitnessStepCheck te394 te395 = true)
def te396 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190360990) 60) (dP (-1140442870190328946) 60)), (.Icc (dP 169168719380736045 60) (dP 169168719380768095 60)))
theorem tv396 : TrigWitnessValid 396 te396 :=
  trigWitness_step 395 te395 te396 tv395 (by decide +kernel : trigWitnessStepCheck te395 te396 = true)
def te397 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523048024) 60) (dP (-1138281036523015585) 60)), (.Icc (dP 183150969631509342 60) (dP 183150969631541785 60)))
theorem tv397 : TrigWitnessValid 397 te397 :=
  trigWitness_step 396 te396 te397 tv396 (by decide +kernel : trigWitnessStepCheck te396 te397 = true)
def te398 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918561400) 60) (dP (-1135947781918528562) 60)), (.Icc (dP 197105638019938341 60) (dP 197105638019971182 60)))
theorem tv398 : TrigWitnessValid 398 te398 :=
  trigWitness_step 397 te397 te398 tv397 (by decide +kernel : trigWitnessStepCheck te397 te398 = true)
def te399 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756462169) 60) (dP (-1133443457756428927) 60)), (.Icc (dP 211030623024293048 60) (dP 211030623024326293 60)))
theorem tv399 : TrigWitnessValid 399 te399 :=
  trigWitness_step 398 te398 te399 tv398 (by decide +kernel : trigWitnessStepCheck te398 te399 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te400 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178757516) 60) (dP (-1130768441178723864) 60)), (.Icc (dP 224923827593051928 60) (dP 224923827593085582 60)))
theorem tv400 : TrigWitnessValid 400 te400 :=
  trigWitness_step 399 te399 te400 tv399 (by decide +kernel : trigWitnessStepCheck te399 te400 = true)
def te401 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033104558) 60) (dP (-1127923135033070493) 60)), (.Icc (dP 238783159460710149 60) (dP 238783159460744217 60)))
theorem tv401 : TrigWitnessValid 401 te401 :=
  trigWitness_step 400 te400 te401 tv400 (by decide +kernel : trigWitnessStepCheck te400 te401 = true)
def te402 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812142972) 60) (dP (-1124907967812108489) 60)), (.Icc (dP 252606531462867070 60) (dP 252606531462901557 60)))
theorem tv402 : TrigWitnessValid 402 te402 :=
  trigWitness_step 401 te401 te402 tv401 (by decide +kernel : trigWitnessStepCheck te401 te402 = true)
def te403 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588965578) 60) (dP (-1121723393588930672) 60)), (.Icc (dP 266391861850545525 60) (dP 266391861850580435 60)))
theorem tv403 : TrigWitnessValid 403 te403 :=
  trigWitness_step 402 te402 te403 tv402 (by decide +kernel : trigWitnessStepCheck te402 te403 = true)
def te404 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948736603) 60) (dP (-1118369891948701268) 60)), (.Icc (dP 280137074603695560 60) (dP 280137074603730898 60)))
theorem tv404 : TrigWitnessValid 404 te404 :=
  trigWitness_step 403 te403 te404 tv403 (by decide +kernel : trigWitnessStepCheck te403 te404 = true)
def te405 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916467916) 60) (dP (-1114847967916432148) 60)), (.Icc (dP 293840099743835416 60) (dP 293840099743871188 60)))
theorem tv405 : TrigWitnessValid 405 te405 :=
  trigWitness_step 404 te404 te405 tv404 (by decide +kernel : trigWitnessStepCheck te404 te405 = true)
def te406 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880964124) 60) (dP (-1111158151880927916) 60)), (.Icc (dP 307498873645782676 60) (dP 307498873645818887 60)))
theorem tv406 : TrigWitnessValid 406 te406 :=
  trigWitness_step 405 te405 te406 tv405 (by decide +kernel : trigWitnessStepCheck te405 te406 = true)
def te407 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514947962) 60) (dP (-1107300999514911309) 60)), (.Icc (dP 321111339348428625 60) (dP 321111339348465280 60)))
theorem tv407 : TrigWitnessValid 407 te407 :=
  trigWitness_step 406 te406 te407 tv406 (by decide +kernel : trigWitnessStepCheck te406 te407 = true)
def te408 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691378031) 60) (dP (-1103277091691340927) 60)), (.Icc (dP 334675446864509028 60) (dP 334675446864546134 60)))
theorem tv408 : TrigWitnessValid 408 te408 :=
  trigWitness_step 407 te407 te408 tv407 (by decide +kernel : trigWitnessStepCheck te407 te408 = true)
def te409 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395971464) 60) (dP (-1099087034395933905) 60)), (.Icc (dP 348189153489324673 60) (dP 348189153489362235 60)))
theorem tv409 : TrigWitnessValid 409 te409 :=
  trigWitness_step 408 te408 te409 tv408 (by decide +kernel : trigWitnessStepCheck te408 te409 = true)
def te410 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635944708) 60) (dP (-1094731458635906688) 60)), (.Icc (dP 361650424108365182 60) (dP 361650424108403205 60)))
theorem tv410 : TrigWitnessValid 410 te410 :=
  trigWitness_step 409 te409 te410 tv409 (by decide +kernel : trigWitnessStepCheck te409 te410 = true)
def te411 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344986157) 60) (dP (-1090211020344947670) 60)), (.Icc (dP 375057231503789772 60) (dP 375057231503828262 60)))
theorem tv411 : TrigWitnessValid 411 te411 :=
  trigWitness_step 410 te410 te411 tv410 (by decide +kernel : trigWitnessStepCheck te410 te411 = true)
def te412 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284474950) 60) (dP (-1085526400284435990) 60)), (.Icc (dP 388407556659718805 60) (dP 388407556659757768 60)))
theorem tv412 : TrigWitnessValid 412 te412 :=
  trigWitness_step 411 te411 te412 tv411 (by decide +kernel : trigWitnessStepCheck te411 te412 = true)
def te413 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940960813) 60) (dP (-1080678303940921375) 60)), (.Icc (dP 401699389066290154 60) (dP 401699389066329595 60)))
theorem tv413 : TrigWitnessValid 413 te413 :=
  trigWitness_step 412 te412 te413 tv412 (by decide +kernel : trigWitnessStepCheck te412 te413 = true)
def te414 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419920380) 60) (dP (-1075667461419880458) 60)), (.Icc (dP 414930727022434590 60) (dP 414930727022474515 60)))
theorem tv414 : TrigWitnessValid 414 te414 :=
  trigWitness_step 413 te413 te414 tv413 (by decide +kernel : trigWitnessStepCheck te413 te414 = true)
def te415 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335805991) 60) (dP (-1070494627335765579) 60)), (.Icc (dP 428099577937324604 60) (dP 428099577937365020 60)))
theorem tv415 : TrigWitnessValid 415 te415 :=
  trigWitness_step 414 te414 te415 tv414 (by decide +kernel : trigWitnessStepCheck te414 te415 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te416 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698403537) 60) (dP (-1065160580698362628) 60)), (.Icc (dP 441203958630451255 60) (dP 441203958630492167 60)))
theorem tv416 : TrigWitnessValid 416 te416 :=
  trigWitness_step 415 te415 te416 tv415 (by decide +kernel : trigWitnessStepCheck te415 te416 = true)
def te417 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795516443) 60) (dP (-1059666124795475031) 60)), (.Icc (dP 454241895630283858 60) (dP 454241895630325272 60)))
theorem tv417 : TrigWitnessValid 417 te417 :=
  trigWitness_step 416 te416 te417 tv416 (by decide +kernel : trigWitnessStepCheck te416 te417 = true)
def te418 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071993488) 60) (dP (-1054012087071951567) 60)), (.Icc (dP 467211425471467539 60) (dP 467211425471509462 60)))
theorem tv418 : TrigWitnessValid 418 te418 :=
  trigWitness_step 417 te417 te418 tv417 (by decide +kernel : trigWitnessStepCheck te417 te418 = true)
def te419 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005118649) 60) (dP (-1048199319005076213) 60)), (.Icc (dP 480110594990513896 60) (dP 480110594990556334 60)))
theorem tv419 : TrigWitnessValid 419 te419 :=
  trigWitness_step 418 te418 te419 tv418 (by decide +kernel : trigWitnessStepCheck te418 te419 = true)
def te420 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976381756) 60) (dP (-1042228695976338799) 60)), (.Icc (dP 492937461619940235 60) (dP 492937461619983194 60)))
theorem tv420 : TrigWitnessValid 420 te420 :=
  trigWitness_step 419 te419 te420 tv419 (by decide +kernel : trigWitnessStepCheck te419 te420 = true)
def te421 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139649260) 60) (dP (-1036101117139605775) 60)), (.Icc (dP 505690093680813087 60) (dP 505690093680856573 60)))
theorem tv421 : TrigWitnessValid 421 te421 :=
  trigWitness_step 420 te420 te421 tv420 (by decide +kernel : trigWitnessStepCheck te420 te421 = true)
def te422 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285754966) 60) (dP (-1029817505285710947) 60)), (.Icc (dP 518366570673651953 60) (dP 518366570673695972 60)))
theorem tv422 : TrigWitnessValid 422 te422 :=
  trigWitness_step 421 te421 te422 tv421 (by decide +kernel : trigWitnessStepCheck te421 te422 = true)
def te423 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703531129) 60) (dP (-1023378806703486570) 60)), (.Icc (dP 530964983567649458 60) (dP 530964983567694017 60)))
theorem tv423 : TrigWitnessValid 423 te423 :=
  trigWitness_step 422 te422 te423 tv422 (by decide +kernel : trigWitnessStepCheck te422 te423 = true)
def te424 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037300838) 60) (dP (-1016785991037255733) 60)), (.Icc (dP 543483435088164370 60) (dP 543483435088209476 60)))
theorem tv424 : TrigWitnessValid 424 te424 :=
  trigWitness_step 423 te423 te424 tv423 (by decide +kernel : trigWitnessStepCheck te423 te424 = true)
def te425 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140853147) 60) (dP (-1010040051140807488) 60)), (.Icc (dP 555920040002444183 60) (dP 555920040002489843 60)))
theorem tv425 : TrigWitnessValid 425 te425 :=
  trigWitness_step 424 te424 te425 tv424 (by decide +kernel : trigWitnessStepCheck te424 te425 = true)
def te426 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927922942) 60) (dP (-1003142002927876722) 60)), (.Icc (dP 568272925403534235 60) (dP 568272925403580455 60)))
theorem tv426 : TrigWitnessValid 426 te426 :=
  trigWitness_step 425 te425 te426 tv425 (by decide +kernel : trigWitnessStepCheck te425 te426 = true)
def te427 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219198076) 60) (dP (-996092885219151288) 60)), (.Icc (dP 580540230992330605 60) (dP 580540230992377392 60)))
theorem tv427 : TrigWitnessValid 427 te427 :=
  trigWitness_step 426 te426 te427 tv426 (by decide +kernel : trigWitnessStepCheck te426 te427 = true)
def te428 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585876789) 60) (dP (-988893759585829428) 60)), (.Icc (dP 592720109357734316 60) (dP 592720109357781677 60)))
theorem tv428 : TrigWitnessValid 428 te428 :=
  trigWitness_step 427 te427 te428 tv427 (by decide +kernel : trigWitnessStepCheck te427 te428 = true)
def te429 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189798996) 60) (dP (-981545710189751053) 60)), (.Icc (dP 604810726254864652 60) (dP 604810726254912594 60)))
theorem tv429 : TrigWitnessValid 429 te429 :=
  trigWitness_step 428 te428 te429 tv428 (by decide +kernel : trigWitnessStepCheck te428 te429 = true)
def te430 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620175495) 60) (dP (-974049843620126964) 60)), (.Icc (dP 616810260881289689 60) (dP 616810260881338219 60)))
theorem tv430 : TrigWitnessValid 430 te430 :=
  trigWitness_step 429 te429 te430 tv429 (by decide +kernel : trigWitnessStepCheck te429 te430 = true)
def te431 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726939708) 60) (dP (-966407288726890582) 60)), (.Icc (dP 628716906151232445 60) (dP 628716906151281570 60)))
theorem tv431 : TrigWitnessValid 431 te431 :=
  trigWitness_step 430 te430 te431 tv430 (by decide +kernel : trigWitnessStepCheck te430 te431 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te432 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450747030) 60) (dP (-958619196450697301) 60)), (.Icc (dP 640528868967711349 60) (dP 640528868967761077 60)))
theorem tv432 : TrigWitnessValid 432 te432 :=
  trigWitness_step 431 te431 te432 tv431 (by decide +kernel : trigWitnessStepCheck te431 te432 = true)
def te433 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649647400) 60) (dP (-950686739649597061) 60)), (.Icc (dP 652244370492574054 60) (dP 652244370492624392 60)))
theorem tv433 : TrigWitnessValid 433 te433 :=
  trigWitness_step 432 te432 te433 tv432 (by decide +kernel : trigWitnessStepCheck te432 te433 = true)
def te434 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922457196) 60) (dP (-942611112922406240) 60)), (.Icc (dP 663861646414383917 60) (dP 663861646414434871 60)))
theorem tv434 : TrigWitnessValid 434 te434 :=
  trigWitness_step 433 te433 te434 tv433 (by decide +kernel : trigWitnessStepCheck te433 te434 = true)
def te435 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428857042) 60) (dP (-934393532428805462) 60)), (.Icc (dP 675378947214118812 60) (dP 675378947214170391 60)))
theorem tv435 : TrigWitnessValid 435 te435 :=
  trigWitness_step 434 te434 te435 tv434 (by decide +kernel : trigWitnessStepCheck te434 te435 = true)
def te436 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706242639) 60) (dP (-926035235706190426) 60)), (.Icc (dP 686794538428642260 60) (dP 686794538428694471 60)))
theorem tv436 : TrigWitnessValid 436 te436 :=
  trigWitness_step 435 te435 te436 tv435 (by decide +kernel : trigWitnessStepCheck te435 te436 = true)
def te437 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483356180) 60) (dP (-917537481483303327) 60)), (.Icc (dP 698106700911907199 60) (dP 698106700911960050 60)))
theorem tv437 : TrigWitnessValid 437 te437 :=
  trigWitness_step 436 te436 te437 tv436 (by decide +kernel : trigWitnessStepCheck te436 te437 = true)
def te438 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490726436) 60) (dP (-908901549490672935) 60)), (.Icc (dP 709313731093853052 60) (dP 709313731093906552 60)))
theorem tv438 : TrigWitnessValid 438 te438 :=
  trigWitness_step 437 te437 te438 tv437 (by decide +kernel : trigWitnessStepCheck te437 te438 = true)
def te439 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267946043) 60) (dP (-900128740267891886) 60)), (.Icc (dP 720413941236957116 60) (dP 720413941237011272 60)))
theorem tv439 : TrigWitnessValid 439 te439 :=
  trigWitness_step 438 te438 te439 tv438 (by decide +kernel : trigWitnessStepCheck te438 te439 = true)
def te440 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967815023) 60) (dP (-891220374967760202) 60)), (.Icc (dP 731405659690401620 60) (dP 731405659690456441 60)))
theorem tv440 : TrigWitnessValid 440 te440 :=
  trigWitness_step 439 te439 te440 tv439 (by decide +kernel : trigWitnessStepCheck te439 te440 = true)
def te441 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157380033) 60) (dP (-882177795157324540) 60)), (.Icc (dP 742287231141818195 60) (dP 742287231141873688 60)))
theorem tv441 : TrigWitnessValid 441 te441 :=
  trigWitness_step 440 te440 te441 tv440 (by decide +kernel : trigWitnessStepCheck te440 te441 = true)
def te442 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615899302) 60) (dP (-873002362615843128) 60)), (.Icc (dP 753057016866571821 60) (dP 753057016866627995 60)))
theorem tv442 : TrigWitnessValid 442 te442 :=
  trigWitness_step 441 te441 te442 tv441 (by decide +kernel : trigWitnessStepCheck te441 te442 = true)
def te443 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129763684) 60) (dP (-863695459129706821) 60)), (.Icc (dP 763713394974546737 60) (dP 763713394974603599 60)))
theorem tv443 : TrigWitnessValid 443 te443 :=
  trigWitness_step 442 te442 te443 tv442 (by decide +kernel : trigWitnessStepCheck te442 te443 = true)
def te444 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284404709) 60) (dP (-854258486284347150) 60)), (.Icc (dP 774254760654397120 60) (dP 774254760654454678 60)))
theorem tv444 : TrigWitnessValid 444 te444 :=
  trigWitness_step 443 te443 te444 tv443 (by decide +kernel : trigWitnessStepCheck te443 te444 = true)
def te445 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253220975) 60) (dP (-844692865253162710) 60)), (.Icc (dP 784679526415225774 60) (dP 784679526415284038 60)))
theorem tv445 : TrigWitnessValid 445 te445 :=
  trigWitness_step 444 te444 te445 tv444 (by decide +kernel : trigWitnessStepCheck te444 te445 = true)
def te446 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583554658) 60) (dP (-835000036583495679) 60)), (.Icc (dP 794986122325654422 60) (dP 794986122325713399 60)))
theorem tv446 : TrigWitnessValid 446 te446 :=
  trigWitness_step 445 te445 te446 tv445 (by decide +kernel : trigWitnessStepCheck te445 te446 = true)
def te447 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979750384) 60) (dP (-825181459979690683) 60)), (.Icc (dP 805172996250249591 60) (dP 805172996250309291 60)))
theorem tv447 : TrigWitnessValid 447 te447 :=
  trigWitness_step 446 te446 te447 tv446 (by decide +kernel : trigWitnessStepCheck te446 te447 = true)
end EHP.TrigTable
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)
end EHP
end
section
namespace EHP
def quarticR (t : ℝ) : ℝ := Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2)
def quarticU (t : ℝ) : ℝ := Real.sqrt (2 * quarticR t + 3 - t ^ 2)
def quarticV (t : ℝ) : ℝ := Real.sqrt 3 * (1 - t ^ 2) / quarticU t
end EHP
end
section
open Polynomial
namespace EHP
def quarticG (ζ : ℂ) : ℂ[X] :=
  X ^ 4 - C ((4 / 3 : ℂ) * ζ) * X ^ 3 - C 2 * X ^ 2 + C (4 * ζ) * X
end EHP
end
section
open Inclusion
namespace EHP
def quarticRInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  let S := (DInterval.singleton 1).sub (T.pow 2)
  sqrtDyadicInterval (((DInterval.singleton 1).add S).add (S.pow 2)) prec
def quarticUInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval
    ((((DInterval.singleton 2).mul (quarticRInterval T prec)).add (DInterval.singleton 3)).sub (T.pow 2)) prec
def quarticVInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  ((sqrtDyadicInterval (DInterval.singleton 3) prec).mul
    ((DInterval.singleton 1).sub (T.pow 2))).mul
      (positiveInverseInterval (quarticUInterval T prec) prec)
theorem quarticRInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticR t ∈ quarticRInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have hS := IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.add_mem h1 hS) (IntervalDyadicReal.pow_mem 2 hS))
theorem quarticUInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticU t ∈ quarticUInterval T prec := by
  have h2 : (2 : ℝ) ∈ DInterval.singleton (2 : Dyadic) := IntervalDyadicReal.natCast_mem 2
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.sub_mem
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem h2 (quarticRInterval_correct T prec t ht)) h3)
      (IntervalDyadicReal.pow_mem 2 ht))
theorem quarticVInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticV t ∈ quarticVInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  have H := IntervalDyadicReal.mul_mem
    (IntervalDyadicReal.mul_mem (sqrtDyadicInterval_correct _ prec _ h3)
      (IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)))
    (positiveInverseInterval_correct _ prec _ (quarticUInterval_correct T prec t ht))
  simpa only [quarticV, div_eq_mul_inv, quarticVInterval] using H
noncomputable def quarticChartValue (sheet : Fin 4) (t : ℝ) : ℂ :=
  match sheet.val with
  | 0 => (t : ℂ) + quarticU t
  | 1 => (t : ℂ) - quarticU t
  | 2 => -(t : ℂ) + Complex.I * (quarticV t : ℂ)
  | _ => -(t : ℂ) - Complex.I * (quarticV t : ℂ)
def quarticChartBox (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ) : ComplexDyadicInterval :=
  match sheet.val with
  | 0 => ComplexDyadicInterval.real (T.add (quarticUInterval T prec))
  | 1 => ComplexDyadicInterval.real (T.sub (quarticUInterval T prec))
  | 2 => ⟨T.neg, quarticVInterval T prec⟩
  | _ => ⟨T.neg, (quarticVInterval T prec).neg⟩
theorem quarticChartBox_correct (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ)
    (t : ℝ) (ht : t ∈ T) : (quarticChartBox sheet T prec).Contains (quarticChartValue sheet t) := by
  have hu := quarticUInterval_correct T prec t ht
  have hv := quarticVInterval_correct T prec t ht
  fin_cases sheet
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_add] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.add_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_sub] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.sub_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (quarticV t) (IntervalDyadicReal.neg_mem ht) hv
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (-quarticV t)
        (IntervalDyadicReal.neg_mem ht) (IntervalDyadicReal.neg_mem hv)
def quarticParameterCell (j : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((j : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat (((j : ℚ) + 1) / 128) 60).ub
theorem quarticParameterCell_correct (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((j : ℝ) / 128) (((j : ℝ) + 1) / 128)) : t ∈ quarticParameterCell j := by
  have hl := IntervalDyadicReal.ratCast_mem ((j : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem (((j : ℚ) + 1) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Polynomial
namespace EHP
def quarticCentered (ζ : ℂ) : ℂ[X] :=
  (quarticG ζ).comp (X + C (ζ / 3)) - C ((quarticG ζ).eval (-1))
theorem quarticCentered_expansion (ζ : ℂ) :
    quarticCentered ζ = X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) := by
  apply Polynomial.funext
  intro z
  simp only [quarticCentered, quarticG, eval_comp, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  ring
theorem quarticCentered_normalization (ζ : ℂ) :
    (quarticCentered ζ).Monic ∧ (quarticCentered ζ).natDegree = 4 ∧
      IsCentered (quarticCentered ζ) := by
  have hlow : (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).degree < 4 := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    constructor
    · apply (degree_add_le _ _).trans_lt
      apply max_lt_iff.mpr
      constructor
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
      · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have he : quarticCentered ζ = X ^ 4 +
      (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)) := by
    rw [quarticCentered_expansion]
    ring
  have hm : (quarticCentered ζ).Monic := by
    rw [he]
    exact (monic_X_pow 4).add_of_left (by simpa using hlow)
  have hd : (quarticCentered ζ).natDegree = 4 := by
    rw [he, natDegree_add_eq_left_of_degree_lt (by simpa using hlow), natDegree_X_pow]
  refine ⟨hm, hd, ?_⟩
  unfold IsCentered
  rw [hd, quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num
theorem quarticCentered_coefficients (ζ : ℂ) :
    3 * (quarticCentered ζ).coeff 2 / (Nat.choose 4 2 : ℂ) = -1 - ζ ^ 2 / 3 ∧
      (quarticCentered ζ).coeff 1 / (Nat.choose 4 3 : ℂ) = 2 * ζ / 3 - 2 * ζ ^ 3 / 27 := by
  rw [quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num [Nat.choose]
  constructor <;> ring
end EHP
end
section
open Inclusion
namespace EHP
def quarticABox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  ((ComplexDyadicInterval.real (IntervalDyadicReal.rat 1 prec)).add
    ((Z.mul Z).scale (IntervalDyadicReal.rat (1 / 3) prec))).neg
def quarticBBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  (Z.scale (IntervalDyadicReal.rat (2 / 3) prec)).sub
    (((Z.mul Z).mul Z).scale (IntervalDyadicReal.rat (2 / 27) prec))
def quarticUnitBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  Z.conjugate.scale (positiveInverseInterval (Z.norm prec) prec)
theorem quarticABox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticABox Z prec).Contains (-1 - ζ ^ 2 / 3) := by
  have H := ComplexDyadicInterval.neg_correct _ _
    (ComplexDyadicInterval.add_correct _ _ _ _
      (ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.ratCast_mem 1 prec))
      (ComplexDyadicInterval.scale_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ)
        (IntervalDyadicReal.ratCast_mem (1 / 3) prec)))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticBBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticBBox Z prec).Contains (2 * ζ / 3 - 2 * ζ ^ 3 / 27) := by
  have H := ComplexDyadicInterval.sub_correct _ _ _ _
    (ComplexDyadicInterval.scale_correct _ _ _ _ hζ
      (IntervalDyadicReal.ratCast_mem (2 / 3) prec))
    (ComplexDyadicInterval.scale_correct _ _ _ _
      (ComplexDyadicInterval.mul_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ) hζ)
      (IntervalDyadicReal.ratCast_mem (2 / 27) prec))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticUnitBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticUnitBox Z prec).Contains ((‖ζ‖⁻¹ : ℝ) * star ζ) := by
  exact ComplexDyadicInterval.scale_correct _ _ _ _
    (ComplexDyadicInterval.conjugate_correct Z ζ hζ)
    (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))
theorem quartic_unit_inverse (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  constructor
  · simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg ζ), hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn))
    exact inv_eq_of_mul_eq_one_right H
theorem quartic_coefficient_boxes_correct (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    (quarticUnitBox Z prec).Contains u⁻¹ ∧
    ((quarticUnitBox Z prec).mul (quarticABox Z prec)).Contains (u⁻¹ * A) ∧
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec)).Contains (u⁻¹ * B) ∧
    (quarticABox Z prec).conjugate.Contains (star A) := by
  dsimp only
  have hA := quarticABox_correct Z prec ζ hζ
  have hB := quarticBBox_correct Z prec ζ hζ
  have hE := quarticUnitBox_correct Z prec ζ hζ
  rw [← (quartic_unit_inverse ζ hζ0).2] at hE
  exact ⟨hE, ComplexDyadicInterval.mul_correct _ _ _ _ hE hA,
    ComplexDyadicInterval.mul_correct _ _ _ _ hE hB,
    ComplexDyadicInterval.conjugate_correct _ _ hA⟩
end EHP
end
section
open Inclusion
namespace EHP
def scaledCubicInterval (er ei ji zr zi c h : DInterval Dyadic) : DInterval Dyadic :=
  let nat (k : ℕ) := DInterval.singleton (k : Dyadic)
  ((nat 27).mul (((h.mul zi).add (ei.mul c)).pow 2)).add
    (((nat 4).mul ei).mul (ji.pow 3)) |>.add
      ((h.pow 2).mul
        (((((nat 108).mul h).mul er).mul c).sub ((nat 36).mul (ji.pow 2)) |>.add
          (((nat 108).mul (h.pow 2)).mul (zr.sub (h.pow 2)))))
theorem scaledCubicInterval_correct (E J : ℂ) (c h : ℝ)
    (er ei ji zr zi ci hi : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) :
    27 * cubicSliceTest E J c h ∈ scaledCubicInterval er ei ji zr zi ci hi := by
  have hnat (k : ℕ) := IntervalDyadicReal.natCast_mem k
  have hmain := IntervalDyadicReal.add_mem
    (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem (hnat 27)
        (IntervalDyadicReal.pow_mem 2 (IntervalDyadicReal.add_mem
          (IntervalDyadicReal.mul_mem hh hzi) (IntervalDyadicReal.mul_mem hei hc))))
      (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 4) hei)
        (IntervalDyadicReal.pow_mem 3 hji)))
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.pow_mem 2 hh)
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.sub_mem
          (IntervalDyadicReal.mul_mem
            (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 108) hh) her) hc)
          (IntervalDyadicReal.mul_mem (hnat 36) (IntervalDyadicReal.pow_mem 2 hji)))
        (IntervalDyadicReal.mul_mem
          (IntervalDyadicReal.mul_mem (hnat 108) (IntervalDyadicReal.pow_mem 2 hh))
          (IntervalDyadicReal.sub_mem hzr (IntervalDyadicReal.pow_mem 2 hh)))))
  convert hmain using 1 <;> first | rfl | (norm_num [cubicSliceTest]; ring)
def cubicVertexCheck (er ei ji zr zi c h bound : DInterval Dyadic) : Bool :=
  (bound.lt (scaledCubicInterval er ei ji zr zi c h)).isTrue
theorem cubicVertexCheck_sound (E J : ℂ) (c h m : ℝ)
    (er ei ji zr zi ci hi bound : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) (hm : 27 * m ∈ bound)
    (hcheck : cubicVertexCheck er ei ji zr zi ci hi bound = true) :
    m < cubicSliceTest E J c h := by
  have hD := scaledCubicInterval_correct E J c h er ei ji zr zi ci hi her hei hji hzr hzi hc hh
  have hlt : 27 * m < 27 * cubicSliceTest E J c h :=
    true_of_mem_intervalBool_eq_true (IntervalDyadicReal.lt_mem hm hD)
      (IntervalBool.eq_true_of_isTrue_eq_true hcheck)
  linarith
end EHP
end
section
open Polynomial MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h
end EHP
end
section
open MeasureTheory Polynomial
open scoped ENNReal NNReal
namespace EHP
def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0
theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (sliceRectangleIndicator a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : sliceRectangleIndicator a b c d θ = fun _ => 0 := by
      funext h
      simp [sliceRectangleIndicator, ht]
    rw [heq]
    exact measurable_const
theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [sliceRectangleIndicator, ht]
theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]
theorem rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [sliceRectangleIndicator, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact Set.disjoint_left.mp (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [sliceRectangleIndicator, if_pos htj, if_neg hhj]
        · simp [sliceRectangleIndicator, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [sliceRectangleIndicator, hθ, hh]
        · simp [sliceRectangleIndicator, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [lintegral_sliceRectangleIndicator_inner]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply Finset.sum_congr rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def cubicCoordinateTest (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  cubicSliceTest (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
theorem polar_rotated_coefficient (k : ℕ) (z u : ℂ) (hu : ‖u‖ = 1) (θ a : ℝ) :
    u⁻¹ * z * Complex.exp ((((θ + a : ℝ) : ℂ)) * Complex.I) ^ k =
      (‖z‖ : ℂ) * Complex.exp
        ((((k : ℝ) * θ + (k : ℝ) * a + z.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    simpa only [hu, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
  conv_lhs => rw [hu', ← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  rw [show Complex.exp (-((u.arg : ℂ) * Complex.I)) *
      ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-((u.arg : ℂ) * Complex.I)) *
        Complex.exp ((z.arg : ℂ) * Complex.I)) from by ring]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem cubicCoordinate_phase (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (θ h : ℝ) :
    cubicCoordinateTest n A B u (θ + A.arg / 2) h =
      cubicPhaseTest n ((n : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h := by
  let a := A.arg / 2
  let α := (n : ℝ) * a - u.arg
  let β := B.arg - 3 * a
  have hnat₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hnat₃ : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; norm_num
  have hE := polar_rotated_coefficient n 1 u hu θ a
  have hJ := polar_rotated_coefficient (n - 2) A u hu θ a
  have hB := polar_rotated_coefficient (n - 3) B u hu θ a
  simp only [mul_one, norm_one, Complex.ofReal_one, one_mul, Complex.arg_one, add_zero] at hE
  rw [hnat₂] at hJ
  rw [hnat₃] at hB
  have he : (n : ℝ) * θ + n * a - u.arg = n * θ + α := by dsimp [α]; ring
  have hj : ((n : ℝ) - 2) * θ + (n - 2) * a + A.arg - u.arg = (n - 2) * θ + α := by
    dsimp [a, α]; ring
  have hb : ((n : ℝ) - 3) * θ + (n - 3) * a + B.arg - u.arg = (n - 3) * θ + α + β := by
    dsimp [α, β]; ring
  rw [he] at hE
  rw [hj] at hJ
  rw [hb] at hB
  change cubicSliceTest _ _ _ h = cubicPhaseTest n α β ‖A‖ ‖B‖ θ h
  rw [hE, hJ, hB]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact cubicSliceTest_phase_expansion n α β ‖A‖ ‖B‖ θ h
end EHP
end
section
namespace EHP
theorem cubicCoordinate_product (n : ℕ) (hn : 2 ≤ n) (A u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 := by
  have hu' : u⁻¹ * star (u⁻¹) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_inv, hu]
    norm_num
  have hv' : v ^ (n - 2) * star (v ^ (n - 2)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hv]
    norm_num
  have hp : v ^ n = v ^ (n - 2) * v ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (u⁻¹ * star (u⁻¹)) * (v ^ (n - 2) * star (v ^ (n - 2))) *
        star A * v ^ 2 := by simp only [hp, star_mul]; ring
    _ = _ := by rw [hu', hv', one_mul, one_mul]
end EHP
end
section
open MeasureTheory
open scoped ENNReal
namespace EHP
def gridAngle (k : ℕ) : ℝ := (k : ℝ) * Real.pi / 256
def gridHeight (j : ℕ) : ℝ := -3 + 3 * (j : ℝ) / 128
end EHP
end
section
namespace EHP
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x| ≤ A ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ C
theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩
theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩
theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩
theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩
theorem HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _ ≤ (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring
theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩
theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)
theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring
theorem hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, Real.sin_two_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0 ≤ 2 * k ^ 2 by positivity)
theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8 ≤ f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)
end EHP
end
section
namespace EHP
def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4
theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) :
    0 ≤ cubicAngularError n f g r := by unfold cubicAngularError; positivity
theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hF : f ≤ F) (hG : g ≤ G) (hR : r ≤ R) :
    cubicAngularError n f g r ≤ cubicAngularError n F G R := by
  have hF0 : 0 ≤ F := hf.trans hF
  have hG0 : 0 ≤ G := hg.trans hG
  have hR0 : 0 ≤ R := hr.trans hR
  unfold cubicAngularError
  gcongr
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩
theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G)
    (hr : |h| ≤ r) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht
end EHP
end
section
namespace EHP
theorem sexticDeficit_interpolation (a₀ a₁ a₂ a₃ a₄ f g r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * sexticDeficit a₀ a₁ a₂ a₃ a₄ a + t * sexticDeficit a₀ a₁ a₂ a₃ a₄ b -
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    sexticDeficit a₀ a₁ a₂ a₃ a₄ ((1 - t) * a + t * b) := by
  apply interpolation_lower_bound _ (sexticDeficitFirst a₁ a₂ a₃ a₄)
    (sexticDeficitSecond a₂ a₃ a₄) a b _ t hab (le_max_left _ _) ht
  · exact (show Continuous (sexticDeficit a₀ a₁ a₂ a₃ a₄) from
      continuous_iff_continuousAt.mpr (fun h => (sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h).continuousAt)).continuousOn
  · exact fun h _ => sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h
  · exact fun h _ => sexticDeficitFirst_hasDerivAt a₁ a₂ a₃ a₄ h
  · intro h hh
    exact sexticDeficitSecond_upper_bound a₂ a₃ a₄ f g r v h hf hg hv h₂ h₃ h₄
      (hcell h ⟨hh.1.le, hh.2.le⟩).1 (hcell h ⟨hh.1.le, hh.2.le⟩).2
theorem cubicPhase_height_interpolation (n α β f g F G θ r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * cubicPhaseTest n α β f g θ a + t * cubicPhaseTest n α β f g θ b -
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g θ ((1 - t) * a + t * b) := by
  have hc := cubicPhase_height_coeff_bounds n α β f g θ hf hg
  rw [cubicPhaseTest_as_sextic]
  apply sexticDeficit_interpolation _ _ _ _ _ F G r v a b t (hf.trans hF) (hg.trans hG) hv
  · exact hc.1.trans (by nlinarith)
  · exact hc.2.1.trans (by linarith)
  · exact hc.2.2.trans (by linarith)
  · exact hab
  · exact ht
  · exact hcell
end EHP
end
section
namespace EHP
theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a ≤ b) (hE : 0 ≤ E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E ≤ f ((1 - t) * a + t * b))
    (ha : m ≤ f a) (hb : m ≤ f b) :
    ∀ x ∈ Set.Icc a b, m - E ≤ f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
end EHP
end
section
namespace EHP
theorem rectangle_lower_bound (F : ℝ → ℝ → ℝ) (a b c d Eθ Eh m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hEθ : 0 ≤ Eθ) (hEh : 0 ≤ Eh)
    (hθ : ∀ h ∈ Set.Icc c d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F a h + t * F b h - Eθ ≤ F ((1 - t) * a + t * b) h)
    (hh : ∀ θ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F θ c + t * F θ d - Eh ≤ F θ ((1 - t) * c + t * d))
    (hac : m ≤ F a c) (had : m ≤ F a d) (hbc : m ≤ F b c) (hbd : m ≤ F b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, m - Eh - Eθ ≤ F θ h := by
  intro θ hθmem h hhmem
  have hleft : m - Eh ≤ F a h := interval_lower_bound_from_interpolation
    (F a) c d Eh m hcd hEh (hh a ⟨le_rfl, hab⟩) hac had h hhmem
  have hright : m - Eh ≤ F b h := interval_lower_bound_from_interpolation
    (F b) c d Eh m hcd hEh (hh b ⟨hab, le_rfl⟩) hbc hbd h hhmem
  exact interval_lower_bound_from_interpolation (fun θ => F θ h) a b Eθ (m - Eh)
    hab hEθ (hθ h hhmem) hleft hright θ hθmem
theorem cubicPhase_positive_on_rectangle
    (n α β f g F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicPhaseTest n α β f g a c) (had : m ≤ cubicPhaseTest n α β f g a d)
    (hbc : m ≤ cubicPhaseTest n α β f g b c) (hbd : m ≤ cubicPhaseTest n α β f g b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicPhaseTest n α β f g θ h := by
  have hr : 0 ≤ r := (abs_nonneg c).trans (hcell c ⟨le_rfl, hcd⟩).2
  have haerr := cubicAngularError_nonneg n F G r (hf.trans hF) (hg.trans hG) hr
  have H := rectangle_lower_bound (cubicPhaseTest n α β f g) a b c d
    (cubicAngularError n F G r * (b - a) ^ 2 / 8)
    (max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2 / 8) m
    hab hcd (by positivity) (by positivity)
    (fun h hh t ht => cubicPhase_angular_interpolation n α β f g F G h r a b t
      hn hf hg hF hG (hcell h hh).2 hab ht)
    (fun θ _ t ht => cubicPhase_height_interpolation n α β f g F G θ r v c d t
      hf hg hF hG hv hcd ht hcell) hac had hbc hbd
  intro θ hθ h hh
  have H' := H θ hθ h hh
  linarith
end EHP
end
section
namespace EHP
theorem cubicCoordinate_positive_on_rectangle
    (n : ℕ) (A B u : ℂ) (F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicCoordinateTest n A B u a c)
    (had : m ≤ cubicCoordinateTest n A B u a d)
    (hbc : m ≤ cubicCoordinateTest n A B u b c)
    (hbd : m ≤ cubicCoordinateTest n A B u b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let s := A.arg / 2
  let α := (n : ℝ) * s - u.arg
  let β := B.arg - 3 * s
  have he (x h : ℝ) : cubicCoordinateTest n A B u x h =
      cubicPhaseTest n α β ‖A‖ ‖B‖ (x - s) h := by
    simpa only [s, α, β, sub_add_cancel] using cubicCoordinate_phase n (by omega) A B u hu (x - s) h
  rw [he] at hac had hbc hbd
  have herror : (cubicAngularError n F G r * ((b - s) - (a - s)) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m := by
    simpa only [sub_sub_sub_cancel_right] using hm
  have H := cubicPhase_positive_on_rectangle n α β ‖A‖ ‖B‖ F G r v
    (a - s) (b - s) c d m (by exact_mod_cast hn) (norm_nonneg _) (norm_nonneg _)
    hF hG hv (sub_le_sub_right hab s) hcd hcell hac had hbc hbd herror
  intro θ hθ h hh
  rw [he]
  exact H (θ - s) ⟨sub_le_sub_right hθ.1 s, sub_le_sub_right hθ.2 s⟩ h hh
theorem cubicCoordinate_positive_of_strict_vertices
    (n : ℕ) (A B u : ℂ) (F G r v a b c d e : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (he : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 ≤ e)
    (hac : e < cubicCoordinateTest n A B u a c)
    (had : e < cubicCoordinateTest n A B u a d)
    (hbc : e < cubicCoordinateTest n A B u b c)
    (hbd : e < cubicCoordinateTest n A B u b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let m := min (min (cubicCoordinateTest n A B u a c) (cubicCoordinateTest n A B u a d))
    (min (cubicCoordinateTest n A B u b c) (cubicCoordinateTest n A B u b d))
  have hm : e < m := lt_min (lt_min hac had) (lt_min hbc hbd)
  exact cubicCoordinate_positive_on_rectangle n A B u F G r v a b c d m
    hn hu hF hG hv hab hcd hcell
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (he.trans_lt hm)
end EHP
end
section
open Inclusion
namespace EHP
def rationalGridHeight (j : ℕ) : ℚ := -3 + 3 * (j : ℚ) / 128
def rationalAngularError (n : ℕ) (F G r : ℚ) : ℚ :=
  (4 * (n : ℚ) - 6) ^ 2 * (G ^ 2 + 4 * F ^ 3 / 27) +
  2 * (2 * (n : ℚ) - 1) ^ 2 * F * G * r +
  (8 + 8 / 3 * ((n : ℚ) - 2) ^ 2) * F ^ 2 * r ^ 2 +
  (4 * (n : ℚ) - 6) ^ 2 * G * r ^ 3 + 16 * F * r ^ 4
theorem rationalGridHeight_cast (j : ℕ) : (rationalGridHeight j : ℝ) = gridHeight j := by
  norm_num [rationalGridHeight, gridHeight]
theorem rationalAngularError_cast (n : ℕ) (F G r : ℚ) :
    (rationalAngularError n F G r : ℝ) = cubicAngularError n F G r := by
  norm_num [rationalAngularError, cubicAngularError]
def gridHeightEnclosure (j : ℕ) : DInterval Dyadic :=
  IntervalDyadicReal.rat (rationalGridHeight j) 60
theorem gridHeightEnclosure_correct (j : ℕ) : gridHeight j ∈ gridHeightEnclosure j := by
  rw [← rationalGridHeight_cast]
  exact IntervalDyadicReal.ratCast_mem _ _
end EHP
end
section
open Inclusion
open scoped ENNReal
namespace EHP
def quarticGammaBox (Z : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval (sqrtDyadicInterval
    ((IntervalDyadicReal.rat (3 / 8) prec).mul
      (positiveInverseInterval (Z.norm prec) prec)) prec) prec
theorem quarticGammaBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) :
    Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∈ quarticGammaBox Z prec := by
  have H := sqrtDyadicInterval_correct _ prec _ (sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.ratCast_mem (3 / 8) prec)
      (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))))
  have he : (3 : ℝ) / (8 * ‖ζ‖) = (3 / 8 : ℝ) * ‖ζ‖⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at H
  simpa only [he, quarticGammaBox] using H
end EHP
end
section
open Inclusion
namespace EHP
def complexBoxEnclosureCheck (I J : ComplexDyadicInterval) : Bool :=
  intervalEnclosureCheck I.re J.re && intervalEnclosureCheck I.im J.im
theorem complexBoxEnclosureCheck_sound (I J : ComplexDyadicInterval)
    (hcheck : complexBoxEnclosureCheck I J = true) (z : ℂ) (hz : I.Contains z) : J.Contains z := by
  simp only [complexBoxEnclosureCheck, Bool.and_eq_true] at hcheck
  exact ⟨intervalEnclosureCheck_sound I.re J.re hcheck.1 z.re hz.1,
    intervalEnclosureCheck_sound I.im J.im hcheck.2 z.im hz.2⟩
structure QuarticInput where
  E : ComplexDyadicInterval
  J : ComplexDyadicInterval
  C : ComplexDyadicInterval
  Z : ComplexDyadicInterval
  F : ℚ
  G : ℚ
  gamma : ℚ
def intervalLeCheck (I J : DInterval Dyadic) : Bool := (I.le J).isTrue
theorem intervalLeCheck_sound (I J : DInterval Dyadic) (x y : ℝ)
    (hx : x ∈ I) (hy : y ∈ J) (hc : intervalLeCheck I J = true) : x ≤ y :=
  true_of_mem_intervalBool_eq_true (IntervalDyadicReal.le_mem hx hy)
    (IntervalBool.eq_true_of_isTrue_eq_true hc)
def quarticInputCheck (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput) : Bool :=
  complexBoxEnclosureCheck (quarticUnitBox Z prec) a.E &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticABox Z prec)) a.J &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticBBox Z prec)) a.C &&
  complexBoxEnclosureCheck (quarticABox Z prec).conjugate a.Z &&
  intervalLeCheck ((quarticABox Z prec).norm prec) (IntervalDyadicReal.rat a.F prec) &&
  intervalLeCheck ((quarticBBox Z prec).norm prec) (IntervalDyadicReal.rat a.G prec) &&
  intervalLeCheck (IntervalDyadicReal.rat a.gamma prec) (quarticGammaBox Z prec) &&
  decide (0 ≤ a.gamma)
theorem quarticInputCheck_sound (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (hcheck : quarticInputCheck Z prec a = true) (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    a.E.Contains u⁻¹ ∧ a.J.Contains (u⁻¹ * A) ∧ a.C.Contains (u⁻¹ * B) ∧
      a.Z.Contains (star A) ∧ ‖A‖ ≤ (a.F : ℝ) ∧ ‖B‖ ≤ (a.G : ℝ) ∧
      (a.gamma : ℝ) ≤ Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∧ 0 ≤ (a.gamma : ℝ) := by
  dsimp only
  simp only [quarticInputCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hE, hJ⟩, hC⟩, hZ⟩, hF⟩, hG⟩, hgamma⟩, hpos⟩
  obtain ⟨hE', hJ', hC', hZ'⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  exact ⟨complexBoxEnclosureCheck_sound _ _ hE _ hE',
    complexBoxEnclosureCheck_sound _ _ hJ _ hJ',
    complexBoxEnclosureCheck_sound _ _ hC _ hC',
    complexBoxEnclosureCheck_sound _ _ hZ _ hZ',
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticABox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.F prec) hF,
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticBBox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.G prec) hG,
    intervalLeCheck_sound _ _ _ _ (IntervalDyadicReal.ratCast_mem a.gamma prec)
      (quarticGammaBox_correct Z prec ζ hζ) hgamma,
    Rat.cast_nonneg.mpr hpos⟩
end EHP
end
section
open Inclusion
namespace EHP
def gridRectangleRadius (j₀ j₁ : ℕ) : ℚ :=
  max |rationalGridHeight j₀| |rationalGridHeight j₁|
def gridRectangleDistance (j₀ j₁ : ℕ) : ℚ :=
  max 0 (max (rationalGridHeight j₀) (-rationalGridHeight j₁))
def gridRectangleError (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) : ℚ :=
  let r := gridRectangleRadius j₀ j₁
  let v := gridRectangleDistance j₀ j₁
  (10 * rationalAngularError n F G r * (((k₁ : ℚ) - k₀) / 256) ^ 2 +
    max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
      (rationalGridHeight j₁ - rationalGridHeight j₀) ^ 2) / 8
theorem gridRectangle_height_bounds (j₀ j₁ : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁)) :
    (gridRectangleDistance j₀ j₁ : ℝ) ≤ |h| ∧ |h| ≤ (gridRectangleRadius j₀ j₁ : ℝ) := by
  simp only [gridRectangleDistance, gridRectangleRadius, Rat.cast_max, Rat.cast_zero,
    Rat.cast_abs, Rat.cast_neg, rationalGridHeight_cast]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gridRectangleError_bounds (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let r : ℝ := gridRectangleRadius j₀ j₁
    let v : ℝ := gridRectangleDistance j₀ j₁
    (cubicAngularError n F G r * (gridAngle k₁ - gridAngle k₀) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
        (gridHeight j₁ - gridHeight j₀) ^ 2) / 8 ≤
      (gridRectangleError n k₀ k₁ j₀ j₁ F G : ℝ) := by
  dsimp only
  have hr : (0 : ℝ) ≤ gridRectangleRadius j₀ j₁ := by
    simp only [gridRectangleRadius, Rat.cast_max, Rat.cast_abs]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hA := cubicAngularError_nonneg n F G (gridRectangleRadius j₀ j₁)
    (Rat.cast_nonneg.mpr hF) (Rat.cast_nonneg.mpr hG) hr
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (sq_nonneg (((k₁ : ℝ) - k₀) / 256)))
  have hw : gridAngle k₁ - gridAngle k₀ = (((k₁ : ℝ) - k₀) / 256) * Real.pi := by
    unfold gridAngle
    ring
  rw [hw]
  simp only [gridRectangleError, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_max, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, rationalAngularError_cast, rationalGridHeight_cast]
  nlinarith
end EHP
end
section
open Inclusion
namespace EHP
def witnessExpGrid (T : ℕ → DInterval Dyadic × DInterval Dyadic) (k : ℕ) : ComplexDyadicInterval :=
  ⟨(T (k % 512)).2, (T (k % 512)).1⟩
theorem witnessExpGrid_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (k : ℕ) :
    (witnessExpGrid T k).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) :=
  complex_exp_from_trigWitness k (T (k % 512)) (hT _ (Nat.mod_lt _ (by norm_num)))
theorem witnessExpGrid_pow_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (j k : ℕ) :
    (witnessExpGrid T (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact witnessExpGrid_correct T hT (j * k)
def witnessGridVertexCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) (height bound : DInterval Dyadic) : Bool :=
  let E := E₀.mul (witnessExpGrid T (n * k))
  let J := J₀.mul (witnessExpGrid T ((n - 2) * k))
  let C := C₀.mul (witnessExpGrid T ((n - 3) * k))
  let Z := Z₀.mul (witnessExpGrid T (2 * k))
  cubicVertexCheck E.re E.im J.im Z.re Z.im C.im height bound
theorem witnessGridVertexCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k : ℕ) (hn : 3 ≤ n)
    (A B u : ℂ) (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : DInterval Dyadic) (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < cubicCoordinateTest n A B u (gridAngle k) h := by
  let θ := gridAngle k
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (witnessExpGrid T (j * k)).Contains (v ^ j) :=
    witnessExpGrid_pow_correct T hT j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
def witnessRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound
theorem witnessRectangleCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : witnessRectangleCheck T n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k₀) (gridAngle k₁),
      ∀ h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁), 0 < cubicCoordinateTest n A B u θ h := by
  let e : ℝ := gridRectangleError n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j)
      (IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j) :=
    witnessGridVertexCheck_sound T hT n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [witnessRectangleCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : gridAngle k₀ ≤ gridAngle k₁ := by
    unfold gridAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : gridHeight j₀ ≤ gridHeight j₁ := by
    unfold gridHeight
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ gridRectangleDistance j₀ j₁ := by
    simp only [gridRectangleDistance, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridRectangleRadius j₀ j₁) (gridRectangleDistance j₀ j₁)
    (gridAngle k₀) (gridAngle k₁) (gridHeight j₀) (gridHeight j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
end
section
open Inclusion MeasureTheory
open scoped ENNReal
namespace EHP
structure GridRectangle where
  k₀ : ℕ
  k₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ
  deriving DecidableEq, Repr
def GridRectangle.valid (r : GridRectangle) : Prop :=
  r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256
instance (r : GridRectangle) : Decidable r.valid := inferInstanceAs (Decidable
  (r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256))
def GridRectangle.separated (r s : GridRectangle) : Prop :=
  r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀
instance (r s : GridRectangle) : Decidable (r.separated s) := inferInstanceAs (Decidable
  (r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀))
def GridRectangle.areaUnits (r : GridRectangle) : ℕ := (r.k₁ - r.k₀) * (r.j₁ - r.j₀)
theorem gridAngle_mono : Monotone gridAngle := by
  intro i j hij
  unfold gridAngle
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) (by norm_num)
theorem gridHeight_mono : Monotone gridHeight := by
  intro i j hij
  unfold gridHeight
  have H : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith
theorem gridRectangle_disjoint (r s : GridRectangle) (h : r.separated s) :
    Disjoint ((Set.Ioo (gridAngle r.k₀) (gridAngle r.k₁)) ×ˢ
      (Set.Ioo (gridHeight r.j₀) (gridHeight r.j₁)))
      ((Set.Ioo (gridAngle s.k₀) (gridAngle s.k₁)) ×ˢ
        (Set.Ioo (gridHeight s.j₀) (gridHeight s.j₁))) := by
  apply Set.disjoint_left.mpr
  rintro ⟨θ, h'⟩ hr hs
  rcases h with h | h | h | h
  · exact (not_lt_of_ge (gridAngle_mono h)) (hs.1.1.trans hr.1.2)
  · exact (not_lt_of_ge (gridAngle_mono h)) (hr.1.1.trans hs.1.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hs.2.1.trans hr.2.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hr.2.1.trans hs.2.2)
theorem gridRectangle_area (r : GridRectangle) (hr : r.valid) :
    ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀) =
        (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
  have hθ : 0 ≤ gridAngle r.k₁ - gridAngle r.k₀ := sub_nonneg.mpr (gridAngle_mono hr.1.le)
  rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r.areaUnits)]
  congr 1
  simp only [gridAngle, gridHeight, GridRectangle.areaUnits, Nat.cast_mul,
    Nat.cast_sub hr.1.le, Nat.cast_sub hr.2.2.1.le]
  ring
theorem gridRectangles_area_le_region (I : Finset GridRectangle)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hF : ∀ r ∈ I, ∀ θ ∈ Set.Icc (gridAngle r.k₀) (gridAngle r.k₁),
      ∀ h ∈ Set.Icc (gridHeight r.j₀) (gridHeight r.j₁), F θ h) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I (fun r => gridAngle r.k₀) (fun r => gridAngle r.k₁)
    (fun r => gridHeight r.j₀) (fun r => gridHeight r.j₁) F
    (fun r hr => ⟨by unfold gridAngle; positivity,
      by simpa only [gridAngle, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (256 : ℝ) ≠ 0)]
        using gridAngle_mono (hvalid r hr).2.1⟩)
    (fun r hr s hs hne => gridRectangle_disjoint r s (hsep r hr s hs hne))
    (fun r hr θ hθ h hh => hF r hr θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have he : (∑ r ∈ I, ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀)) =
      ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
    calc
      _ = ∑ r ∈ I, (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) :=
        Finset.sum_congr rfl (fun r hr => gridRectangle_area r (hvalid r hr))
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  rwa [he] at H
end EHP
end
section
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def quarticRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (a : QuarticInput) (r : GridRectangle) : Bool :=
  witnessRectangleCheck T 4 r.k₀ r.k₁ r.j₀ r.j₁ a.F a.G a.E a.J a.C a.Z
def HA (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 →
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)
def HB (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀
theorem quarticAdaptive_area_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (Δ ζ w₀) := by
  obtain ⟨hE, hJ, hC, hZ, hF, hG, _, _⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hu := (quartic_unit_inverse ζ hζ0).1
  have H := gridRectangles_area_le_region I
    (fun θ h => 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3)
      (2 * ζ / 3 - 2 * ζ ^ 3 / 27) (ζ / (‖ζ‖ : ℂ)) θ h) hvalid hsep
    (fun r hr => witnessRectangleCheck_sound T hT 4 r.k₀ r.k₁ r.j₀ r.j₁ (by norm_num)
      (hvalid r hr).1.le (hvalid r hr).2.2.1.le _ _ _ hu a.F a.G a.E a.J a.C a.Z
      hF hG hE hJ hC hZ (hcheck r hr))
  have H' := hA0 ζ w₀ hζ0
  exact H.trans H'
theorem quarticAdaptive_sound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (harea : (29 / 20 : ℚ) < a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ := by
  obtain ⟨_, _, _, _, _, _, hgamma, hg0⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hδ := hB0 ζ w₀ hζ0
  have H := quarticAdaptive_area_bound Δ hA0 T hT Z prec a ha I hvalid hsep hcheck ζ w₀ hζ hζ0
  have hreal := ENNReal.toReal_mono (by simp) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.pi / 32768)] at hreal
  have hq : (29 / 20 : ℝ) < (a.gamma : ℝ) * (3 * (333 / 106) / 32768) *
      (∑ r ∈ I, r.areaUnits : ℕ) := by
    have H' : (((29 / 20 : ℚ) : ℝ)) <
        ((a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits : ℚ) : ℝ) :=
      Rat.cast_lt.mpr harea
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using H'
  have hpi : (333 / 106 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsmall : (3 * (333 / 106) / 32768 : ℝ) * (∑ r ∈ I, r.areaUnits : ℕ) ≤
      Δ ζ w₀ := by
    calc
      _ ≤ (3 * Real.pi / 32768) * (∑ r ∈ I, r.areaUnits : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using hreal
  calc
    (29 / 20 : ℝ) < (a.gamma : ℝ) *
        ((3 * (333 / 106) / 32768) * (∑ r ∈ I, r.areaUnits : ℕ)) := by
          simpa only [mul_assoc] using hq
    _ ≤ (a.gamma : ℝ) * Δ ζ w₀ :=
      mul_le_mul_of_nonneg_left hsmall hg0
    _ ≤ _ := mul_le_mul_of_nonneg_right hgamma hδ
end EHP
end
section
open Inclusion
namespace EHP
def quarticParameterRange (lo hi : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((lo : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat ((hi : ℚ) / 128) 60).ub
theorem quarticParameterRange_correct (lo hi : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((lo : ℝ) / 128) ((hi : ℝ) / 128)) :
    t ∈ quarticParameterRange lo hi := by
  have hl := IntervalDyadicReal.ratCast_mem ((lo : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem ((hi : ℚ) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te448 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083329124) 60) (dP (-815238614083268691) 60)), (.Icc (dP 815238614083268505 60) (dP 815238614083328936 60)))
theorem tv448 : TrigWitnessValid 448 te448 :=
  trigWitness_step 447 te447 te448 tv447 (by decide +kernel : trigWitnessStepCheck te447 te448 = true)
def te449 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250310217) 60) (dP (-805172996250249043) 60)), (.Icc (dP 825181459979689763 60) (dP 825181459979750935 60)))
theorem tv449 : TrigWitnessValid 449 te449 :=
  trigWitness_step 448 te448 te449 tv448 (by decide +kernel : trigWitnessStepCheck te448 te449 = true)
def te450 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325715063) 60) (dP (-794986122325653140) 60)), (.Icc (dP 835000036583494026 60) (dP 835000036583555947 60)))
theorem tv450 : TrigWitnessValid 450 te450 :=
  trigWitness_step 449 te449 te450 tv449 (by decide +kernel : trigWitnessStepCheck te449 te450 = true)
def te451 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415286439) 60) (dP (-784679526415223758) 60)), (.Icc (dP 844692865253160323 60) (dP 844692865253223003 60)))
theorem tv451 : TrigWitnessValid 451 te451 :=
  trigWitness_step 450 te450 te451 tv450 (by decide +kernel : trigWitnessStepCheck te450 te451 = true)
def te452 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654457818) 60) (dP (-774254760654394369) 60)), (.Icc (dP 854258486284344028 60) (dP 854258486284407476 60)))
theorem tv452 : TrigWitnessValid 452 te452 :=
  trigWitness_step 451 te451 te452 tv451 (by decide +kernel : trigWitnessStepCheck te451 te452 = true)
def te453 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974607477) 60) (dP (-763713394974543251) 60)), (.Icc (dP 863695459129702964 60) (dP 863695459129767190 60)))
theorem tv453 : TrigWitnessValid 453 te453 :=
  trigWitness_step 452 te452 te453 tv452 (by decide +kernel : trigWitnessStepCheck te452 te453 = true)
def te454 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866632613) 60) (dP (-753057016866567600) 60)), (.Icc (dP 873002362615838535 60) (dP 873002362615903548 60)))
theorem tv454 : TrigWitnessValid 454 te454 :=
  trigWitness_step 453 te453 te454 tv453 (by decide +kernel : trigWitnessStepCheck te453 te454 = true)
def te455 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141879047) 60) (dP (-742287231141813237) 60)), (.Icc (dP 882177795157319210 60) (dP 882177795157385020 60)))
theorem tv455 : TrigWitnessValid 455 te455 :=
  trigWitness_step 454 te454 te455 tv454 (by decide +kernel : trigWitnessStepCheck te454 te455 = true)
def te456 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690462541) 60) (dP (-731405659690395925) 60)), (.Icc (dP 891220374967754135 60) (dP 891220374967820752 60)))
theorem tv456 : TrigWitnessValid 456 te456 :=
  trigWitness_step 455 te455 te456 tv455 (by decide +kernel : trigWitnessStepCheck te455 te456 = true)
def te457 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941237018114) 60) (dP (-720413941236950682) 60)), (.Icc (dP 900128740267885081 60) (dP 900128740267952514 60)))
theorem tv457 : TrigWitnessValid 457 te457 :=
  trigWitness_step 456 te456 te457 tv456 (by decide +kernel : trigWitnessStepCheck te456 te457 = true)
def te458 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093914136) 60) (dP (-709313731093845879) 60)), (.Icc (dP 908901549490665391 60) (dP 908901549490733650 60)))
theorem tv458 : TrigWitnessValid 458 te458 :=
  trigWitness_step 457 te457 te458 tv457 (by decide +kernel : trigWitnessStepCheck te457 te458 = true)
def te459 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911968378) 60) (dP (-698106700911899285) 60)), (.Icc (dP 917537481483295043 60) (dP 917537481483364137 60)))
theorem tv459 : TrigWitnessValid 459 te459 :=
  trigWitness_step 458 te458 te459 tv458 (by decide +kernel : trigWitnessStepCheck te458 te459 = true)
def te460 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428703543) 60) (dP (-686794538428633605) 60)), (.Icc (dP 926035235706181401 60) (dP 926035235706251341 60)))
theorem tv460 : TrigWitnessValid 460 te460 :=
  trigWitness_step 459 te459 te460 tv459 (by decide +kernel : trigWitnessStepCheck te459 te460 = true)
def te461 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214180208) 60) (dP (-675378947214109414) 60)), (.Icc (dP 934393532428795694 60) (dP 934393532428866490 60)))
theorem tv461 : TrigWitnessValid 461 te461 :=
  trigWitness_step 460 te460 te461 tv460 (by decide +kernel : trigWitnessStepCheck te460 te461 = true)
def te462 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414445436) 60) (dP (-663861646414373775) 60)), (.Icc (dP 942611112922395729 60) (dP 942611112922467391 60)))
theorem tv462 : TrigWitnessValid 462 te462 :=
  trigWitness_step 461 te461 te462 tv461 (by decide +kernel : trigWitnessStepCheck te461 te462 = true)
def te463 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492635705) 60) (dP (-652244370492563167) 60)), (.Icc (dP 950686739649585805 60) (dP 950686739649658344 60)))
theorem tv463 : TrigWitnessValid 463 te463 :=
  trigWitness_step 462 te462 te463 tv462 (by decide +kernel : trigWitnessStepCheck te462 te463 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te464 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967773141) 60) (dP (-640528868967699714) 60)), (.Icc (dP 958619196450685297 60) (dP 958619196450758725 60)))
theorem tv464 : TrigWitnessValid 464 te464 :=
  trigWitness_step 463 te463 te464 tv463 (by decide +kernel : trigWitnessStepCheck te463 te464 = true)
def te465 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151294386) 60) (dP (-628716906151220061) 60)), (.Icc (dP 966407288726877829 60) (dP 966407288726952157 60)))
theorem tv465 : TrigWitnessValid 465 te465 :=
  trigWitness_step 464 te464 te465 tv464 (by decide +kernel : trigWitnessStepCheck te464 te465 = true)
def te466 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881351789) 60) (dP (-616810260881276554) 60)), (.Icc (dP 974049843620113461 60) (dP 974049843620188699 60)))
theorem tv466 : TrigWitnessValid 466 te466 :=
  trigWitness_step 465 te465 te466 tv465 (by decide +kernel : trigWitnessStepCheck te465 te466 = true)
def te467 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254926920) 60) (dP (-604810726254850764) 60)), (.Icc (dP 981545710189736798 60) (dP 981545710189812957 60)))
theorem tv467 : TrigWitnessValid 467 te467 :=
  trigWitness_step 466 te466 te467 tv466 (by decide +kernel : trigWitnessStepCheck te466 te467 = true)
def te468 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357796761) 60) (dP (-592720109357719673) 60)), (.Icc (dP 988893759585814418 60) (dP 988893759585891509 60)))
theorem tv468 : TrigWitnessValid 468 te468 :=
  trigWitness_step 467 te467 te468 tv467 (by decide +kernel : trigWitnessStepCheck te467 te468 = true)
def te469 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992393236) 60) (dP (-580540230992315205) 60)), (.Icc (dP 996092885219135522 60) (dP 996092885219213557 60)))
theorem tv469 : TrigWitnessValid 469 te469 :=
  trigWitness_step 468 te468 te469 tv468 (by decide +kernel : trigWitnessStepCheck te468 te469 = true)
def te470 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403597062) 60) (dP (-568272925403518075) 60)), (.Icc (dP 1003142002927860197 60) (dP 1003142002927939187 60)))
theorem tv470 : TrigWitnessValid 470 te470 :=
  trigWitness_step 469 te469 te470 tv469 (by decide +kernel : trigWitnessStepCheck te469 te470 = true)
def te471 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002507215) 60) (dP (-555920040002427261) 60)), (.Icc (dP 1010040051140790201 60) (dP 1010040051140870158 60)))
theorem tv471 : TrigWitnessValid 471 te471 :=
  trigWitness_step 470 te470 te471 tv470 (by decide +kernel : trigWitnessStepCheck te470 te471 = true)
def te472 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088227616) 60) (dP (-543483435088146683) 60)), (.Icc (dP 1016785991037237683 60) (dP 1016785991037318618 60)))
theorem tv472 : TrigWitnessValid 472 te472 :=
  trigWitness_step 471 te471 te472 tv471 (by decide +kernel : trigWitnessStepCheck te471 te472 = true)
def te473 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567712927) 60) (dP (-530964983567631003) 60)), (.Icc (dP 1023378806703467754 60) (dP 1023378806703549679 60)))
theorem tv473 : TrigWitnessValid 473 te473 :=
  trigWitness_step 472 te472 te473 tv472 (by decide +kernel : trigWitnessStepCheck te472 te473 = true)
def te474 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673715655) 60) (dP (-518366570673632728) 60)), (.Icc (dP 1029817505285691361 60) (dP 1029817505285774289 60)))
theorem tv474 : TrigWitnessValid 474 te474 :=
  trigWitness_step 473 te473 te474 tv473 (by decide +kernel : trigWitnessStepCheck te473 te474 = true)
def te475 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680877030) 60) (dP (-505690093680793089) 60)), (.Icc (dP 1036101117139585417 60) (dP 1036101117139669360 60)))
theorem tv475 : TrigWitnessValid 475 te475 :=
  trigWitness_step 474 te474 te475 tv474 (by decide +kernel : trigWitnessStepCheck te474 te475 = true)
def te476 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461620004429) 60) (dP (-492937461619919461) 60)), (.Icc (dP 1042228695976317666 60) (dP 1042228695976402636 60)))
theorem tv476 : TrigWitnessValid 476 te476 :=
  trigWitness_step 475 te475 te476 tv475 (by decide +kernel : trigWitnessStepCheck te475 te476 = true)
def te477 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990578351) 60) (dP (-480110594990492343) 60)), (.Icc (dP 1048199319005054302 60) (dP 1048199319005140312 60)))
theorem tv477 : TrigWitnessValid 477 te477 :=
  trigWitness_step 476 te476 te477 tv476 (by decide +kernel : trigWitnessStepCheck te476 te477 = true)
def te478 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471532264) 60) (dP (-467211425471445204) 60)), (.Icc (dP 1054012087071928875 60) (dP 1054012087072015937 60)))
theorem tv478 : TrigWitnessValid 478 te478 :=
  trigWitness_step 477 te477 te478 tv477 (by decide +kernel : trigWitnessStepCheck te477 te478 = true)
def te479 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630348863) 60) (dP (-454241895630260737) 60)), (.Icc (dP 1059666124795451555 60) (dP 1059666124795539682 60)))
theorem tv479 : TrigWitnessValid 479 te479 :=
  trigWitness_step 478 te478 te479 tv478 (by decide +kernel : trigWitnessStepCheck te478 te479 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te480 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630516549) 60) (dP (-441203958630427345) 60)), (.Icc (dP 1065160580698338364 60) (dP 1065160580698427568 60)))
theorem tv480 : TrigWitnessValid 480 te480 :=
  trigWitness_step 479 te479 te480 tv479 (by decide +kernel : trigWitnessStepCheck te479 te480 = true)
def te481 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937390197) 60) (dP (-428099577937299901) 60)), (.Icc (dP 1070494627335740524 60) (dP 1070494627335830819 60)))
theorem tv481 : TrigWitnessValid 481 te481 :=
  trigWitness_step 480 te480 te481 tv480 (by decide +kernel : trigWitnessStepCheck te480 te481 = true)
def te482 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022500491) 60) (dP (-414930727022409090) 60)), (.Icc (dP 1075667461419854608 60) (dP 1075667461419946008 60)))
theorem tv482 : TrigWitnessValid 482 te482 :=
  trigWitness_step 481 te481 te482 tv481 (by decide +kernel : trigWitnessStepCheck te481 te482 = true)
def te483 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066356373) 60) (dP (-401699389066263853) 60)), (.Icc (dP 1080678303940894727 60) (dP 1080678303940987245 60)))
theorem tv483 : TrigWitnessValid 483 te483 :=
  trigWitness_step 482 te482 te483 tv482 (by decide +kernel : trigWitnessStepCheck te482 te483 = true)
def te484 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659785352) 60) (dP (-388407556659691700) 60)), (.Icc (dP 1085526400284408540 60) (dP 1085526400284502190 60)))
theorem tv484 : TrigWitnessValid 484 te484 :=
  trigWitness_step 483 te483 te484 tv483 (by decide +kernel : trigWitnessStepCheck te483 te484 = true)
def te485 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503856656) 60) (dP (-375057231503761859) 60)), (.Icc (dP 1090211020344919413 60) (dP 1090211020345014209 60)))
theorem tv485 : TrigWitnessValid 485 te485 :=
  trigWitness_step 484 te484 te485 tv484 (by decide +kernel : trigWitnessStepCheck te484 te485 = true)
def te486 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108432413) 60) (dP (-361650424108336457) 60)), (.Icc (dP 1094731458635877620 60) (dP 1094731458635973576 60)))
theorem tv486 : TrigWitnessValid 486 te486 :=
  trigWitness_step 485 te485 te486 tv485 (by decide +kernel : trigWitnessStepCheck te485 te486 = true)
def te487 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489392261) 60) (dP (-348189153489295132) 60)), (.Icc (dP 1099087034395904022 60) (dP 1099087034396001151 60)))
theorem tv487 : TrigWitnessValid 487 te487 :=
  trigWitness_step 486 te486 te487 tv486 (by decide +kernel : trigWitnessStepCheck te486 te487 = true)
def te488 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864576983) 60) (dP (-334675446864478666) 60)), (.Icc (dP 1103277091691310225 60) (dP 1103277091691408541 60)))
theorem tv488 : TrigWitnessValid 488 te488 :=
  trigWitness_step 487 te487 te488 tv487 (by decide +kernel : trigWitnessStepCheck te487 te488 = true)
def te489 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348496956) 60) (dP (-321111339348397437) 60)), (.Icc (dP 1107300999514879782 60) (dP 1107300999514979301 60)))
theorem tv489 : TrigWitnessValid 489 te489 :=
  trigWitness_step 488 te488 te489 tv488 (by decide +kernel : trigWitnessStepCheck te488 te489 = true)
def te490 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645851395) 60) (dP (-307498873645750659) 60)), (.Icc (dP 1111158151880895561 60) (dP 1111158151880996296 60)))
theorem tv490 : TrigWitnessValid 490 te490 :=
  trigWitness_step 489 te489 te490 tv489 (by decide +kernel : trigWitnessStepCheck te489 te490 = true)
def te491 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743904533) 60) (dP (-293840099743802565) 60)), (.Icc (dP 1114847967916398959 60) (dP 1114847967916500927 60)))
theorem tv491 : TrigWitnessValid 491 te491 :=
  trigWitness_step 490 te490 te491 tv490 (by decide +kernel : trigWitnessStepCheck te490 te491 = true)
def te492 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603765085) 60) (dP (-280137074603661869) 60)), (.Icc (dP 1118369891948667241 60) (dP 1118369891948770456 60)))
theorem tv492 : TrigWitnessValid 492 te492 :=
  trigWitness_step 491 te491 te492 tv491 (by decide +kernel : trigWitnessStepCheck te491 te492 = true)
def te493 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850615468) 60) (dP (-266391861850510990) 60)), (.Icc (dP 1121723393588895802 60) (dP 1121723393589000279 60)))
theorem tv493 : TrigWitnessValid 493 te493 :=
  trigWitness_step 492 te492 te493 tv492 (by decide +kernel : trigWitnessStepCheck te492 te493 = true)
def te494 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462937441) 60) (dP (-252606531462831685) 60)), (.Icc (dP 1124907967812072771 60) (dP 1124907967812178526 60)))
theorem tv494 : TrigWitnessValid 494 te494 :=
  trigWitness_step 493 te493 te494 tv493 (by decide +kernel : trigWitnessStepCheck te493 te494 = true)
def te495 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460780958) 60) (dP (-238783159460673908) 60)), (.Icc (dP 1127923135033033922 60) (dP 1127923135033140970 60)))
theorem tv495 : TrigWitnessValid 495 te495 :=
  trigWitness_step 494 te494 te495 tv494 (by decide +kernel : trigWitnessStepCheck te494 te495 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te496 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593123185) 60) (dP (-224923827593014827) 60)), (.Icc (dP 1130768441178686435 60) (dP 1130768441178794792 60)))
theorem tv496 : TrigWitnessValid 496 te496 :=
  trigWitness_step 495 te495 te496 tv495 (by decide +kernel : trigWitnessStepCheck te495 te496 = true)
def te497 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024364763) 60) (dP (-211030623024255081) 60)), (.Icc (dP 1133443457756390633 60) (dP 1133443457756500315 60)))
theorem tv497 : TrigWitnessValid 497 te497 :=
  trigWitness_step 496 te496 te497 tv496 (by decide +kernel : trigWitnessStepCheck te496 te497 = true)
def te498 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638020010525) 60) (dP (-197105638019899502) 60)), (.Icc (dP 1135947781918489398 60) (dP 1135947781918600421 60)))
theorem tv498 : TrigWitnessValid 498 te498 :=
  trigWitness_step 497 te497 te498 tv497 (by decide +kernel : trigWitnessStepCheck te497 te498 = true)
def te499 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631582006) 60) (dP (-183150969631469626) 60)), (.Icc (dP 1138281036522975545 60) (dP 1138281036523087926 60)))
theorem tv499 : TrigWitnessValid 499 te499 :=
  trigWitness_step 498 te498 te499 tv498 (by decide +kernel : trigWitnessStepCheck te498 te499 = true)
def te500 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380809199) 60) (dP (-169168719380695446) 60)), (.Icc (dP 1140442870190288024 60) (dP 1140442870190401780 60)))
theorem tv500 : TrigWitnessValid 500 te500 :=
  trigWitness_step 499 te499 te500 tv499 (by decide +kernel : trigWitnessStepCheck te499 te500 = true)
def te501 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943149113) 60) (dP (-155160992943033970) 60)), (.Icc (dP 1142432957356228387 60) (dP 1142432957356343533 60)))
theorem tv501 : TrigWitnessValid 501 te501 :=
  trigWitness_step 500 te500 te501 tv500 (by decide +kernel : trigWitnessStepCheck te500 te501 = true)
def te502 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830678793) 60) (dP (-141129899830562242) 60)), (.Icc (dP 1144250998320989559 60) (dP 1144250998321106112 60)))
theorem tv502 : TrigWitnessValid 502 te502 :=
  trigWitness_step 501 te501 te502 tv501 (by decide +kernel : trigWitnessStepCheck te501 te502 = true)
def te503 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074410559) 60) (dP (-127077553074292584) 60)), (.Icc (dP 1145896719294289526 60) (dP 1145896719294407503 60)))
theorem tv503 : TrigWitnessValid 503 te503 :=
  trigWitness_step 502 te502 te503 tv502 (by decide +kernel : trigWitnessStepCheck te502 te503 = true)
def te504 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906077312) 60) (dP (-113006068905957896) 60)), (.Icc (dP 1147369872436603148 60) (dP 1147369872436722567 60)))
theorem tv504 : TrigWitnessValid 504 te504 :=
  trigWitness_step 503 te503 te504 tv503 (by decide +kernel : trigWitnessStepCheck te503 te504 = true)
def te505 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439435818) 60) (dP (-98917566439314943) 60)), (.Icc (dP 1148670235896485874 60) (dP 1148670235896606752 60)))
theorem tv505 : TrigWitnessValid 505 te505 :=
  trigWitness_step 504 te504 te505 tv504 (by decide +kernel : trigWitnessStepCheck te504 te505 = true)
def te506 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351135967) 60) (dP (-84814167351013615) 60)), (.Icc (dP 1149797613843983758 60) (dP 1149797613844106114 60)))
theorem tv506 : TrigWitnessValid 506 te506 :=
  trigWitness_step 505 te505 te506 tv505 (by decide +kernel : trigWitnessStepCheck te505 te506 = true)
def te507 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561204079) 60) (dP (-70697995561080232) 60)), (.Icc (dP 1150751836500124729 60) (dP 1150751836500248581 60)))
theorem tv507 : TrigWitnessValid 507 te507 :=
  trigWitness_step 506 te506 te507 tv506 (by decide +kernel : trigWitnessStepCheck te506 te507 = true)
def te508 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913188357) 60) (dP (-56571176913062997) 60)), (.Icc (dP 1151532760162486679 60) (dP 1151532760162612045 60)))
theorem tv508 : TrigWitnessValid 508 te508 :=
  trigWitness_step 507 te507 te508 tv507 (by decide +kernel : trigWitnessStepCheck te507 te508 = true)
def te509 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838854014671) 60) (dP (-42435838853887778) 60)), (.Icc (dP 1152140267226838519 60) (dP 1152140267226965418 60)))
theorem tv509 : TrigWitnessValid 509 te509 :=
  trigWitness_step 508 te508 te509 tv508 (by decide +kernel : trigWitnessStepCheck te508 te509 = true)
def te510 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113600872) 60) (dP (-28294110113472428) 60)), (.Icc (dP 1152574266204850945 60) (dP 1152574266204979394 60)))
theorem tv510 : TrigWitnessValid 510 te510 :=
  trigWitness_step 509 te509 te510 tv509 (by decide +kernel : trigWitnessStepCheck te509 te510 = true)
def te511 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384277900) 60) (dP (-14148120384147886) 60)), (.Icc (dP 1152834691737874240 60) (dP 1152834691738004259 60)))
theorem tv511 : TrigWitnessValid 511 te511 :=
  trigWitness_step 510 te510 te511 tv510 (by decide +kernel : trigWitnessStepCheck te510 te511 = true)
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def entry : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => te000
  | 1 => te001
  | 2 => te002
  | 3 => te003
  | 4 => te004
  | 5 => te005
  | 6 => te006
  | 7 => te007
  | 8 => te008
  | 9 => te009
  | 10 => te010
  | 11 => te011
  | 12 => te012
  | 13 => te013
  | 14 => te014
  | 15 => te015
  | 16 => te016
  | 17 => te017
  | 18 => te018
  | 19 => te019
  | 20 => te020
  | 21 => te021
  | 22 => te022
  | 23 => te023
  | 24 => te024
  | 25 => te025
  | 26 => te026
  | 27 => te027
  | 28 => te028
  | 29 => te029
  | 30 => te030
  | 31 => te031
  | 32 => te032
  | 33 => te033
  | 34 => te034
  | 35 => te035
  | 36 => te036
  | 37 => te037
  | 38 => te038
  | 39 => te039
  | 40 => te040
  | 41 => te041
  | 42 => te042
  | 43 => te043
  | 44 => te044
  | 45 => te045
  | 46 => te046
  | 47 => te047
  | 48 => te048
  | 49 => te049
  | 50 => te050
  | 51 => te051
  | 52 => te052
  | 53 => te053
  | 54 => te054
  | 55 => te055
  | 56 => te056
  | 57 => te057
  | 58 => te058
  | 59 => te059
  | 60 => te060
  | 61 => te061
  | 62 => te062
  | 63 => te063
  | 64 => te064
  | 65 => te065
  | 66 => te066
  | 67 => te067
  | 68 => te068
  | 69 => te069
  | 70 => te070
  | 71 => te071
  | 72 => te072
  | 73 => te073
  | 74 => te074
  | 75 => te075
  | 76 => te076
  | 77 => te077
  | 78 => te078
  | 79 => te079
  | 80 => te080
  | 81 => te081
  | 82 => te082
  | 83 => te083
  | 84 => te084
  | 85 => te085
  | 86 => te086
  | 87 => te087
  | 88 => te088
  | 89 => te089
  | 90 => te090
  | 91 => te091
  | 92 => te092
  | 93 => te093
  | 94 => te094
  | 95 => te095
  | 96 => te096
  | 97 => te097
  | 98 => te098
  | 99 => te099
  | 100 => te100
  | 101 => te101
  | 102 => te102
  | 103 => te103
  | 104 => te104
  | 105 => te105
  | 106 => te106
  | 107 => te107
  | 108 => te108
  | 109 => te109
  | 110 => te110
  | 111 => te111
  | 112 => te112
  | 113 => te113
  | 114 => te114
  | 115 => te115
  | 116 => te116
  | 117 => te117
  | 118 => te118
  | 119 => te119
  | 120 => te120
  | 121 => te121
  | 122 => te122
  | 123 => te123
  | 124 => te124
  | 125 => te125
  | 126 => te126
  | 127 => te127
  | 128 => te128
  | 129 => te129
  | 130 => te130
  | 131 => te131
  | 132 => te132
  | 133 => te133
  | 134 => te134
  | 135 => te135
  | 136 => te136
  | 137 => te137
  | 138 => te138
  | 139 => te139
  | 140 => te140
  | 141 => te141
  | 142 => te142
  | 143 => te143
  | 144 => te144
  | 145 => te145
  | 146 => te146
  | 147 => te147
  | 148 => te148
  | 149 => te149
  | 150 => te150
  | 151 => te151
  | 152 => te152
  | 153 => te153
  | 154 => te154
  | 155 => te155
  | 156 => te156
  | 157 => te157
  | 158 => te158
  | 159 => te159
  | 160 => te160
  | 161 => te161
  | 162 => te162
  | 163 => te163
  | 164 => te164
  | 165 => te165
  | 166 => te166
  | 167 => te167
  | 168 => te168
  | 169 => te169
  | 170 => te170
  | 171 => te171
  | 172 => te172
  | 173 => te173
  | 174 => te174
  | 175 => te175
  | 176 => te176
  | 177 => te177
  | 178 => te178
  | 179 => te179
  | 180 => te180
  | 181 => te181
  | 182 => te182
  | 183 => te183
  | 184 => te184
  | 185 => te185
  | 186 => te186
  | 187 => te187
  | 188 => te188
  | 189 => te189
  | 190 => te190
  | 191 => te191
  | 192 => te192
  | 193 => te193
  | 194 => te194
  | 195 => te195
  | 196 => te196
  | 197 => te197
  | 198 => te198
  | 199 => te199
  | 200 => te200
  | 201 => te201
  | 202 => te202
  | 203 => te203
  | 204 => te204
  | 205 => te205
  | 206 => te206
  | 207 => te207
  | 208 => te208
  | 209 => te209
  | 210 => te210
  | 211 => te211
  | 212 => te212
  | 213 => te213
  | 214 => te214
  | 215 => te215
  | 216 => te216
  | 217 => te217
  | 218 => te218
  | 219 => te219
  | 220 => te220
  | 221 => te221
  | 222 => te222
  | 223 => te223
  | 224 => te224
  | 225 => te225
  | 226 => te226
  | 227 => te227
  | 228 => te228
  | 229 => te229
  | 230 => te230
  | 231 => te231
  | 232 => te232
  | 233 => te233
  | 234 => te234
  | 235 => te235
  | 236 => te236
  | 237 => te237
  | 238 => te238
  | 239 => te239
  | 240 => te240
  | 241 => te241
  | 242 => te242
  | 243 => te243
  | 244 => te244
  | 245 => te245
  | 246 => te246
  | 247 => te247
  | 248 => te248
  | 249 => te249
  | 250 => te250
  | 251 => te251
  | 252 => te252
  | 253 => te253
  | 254 => te254
  | 255 => te255
  | 256 => te256
  | 257 => te257
  | 258 => te258
  | 259 => te259
  | 260 => te260
  | 261 => te261
  | 262 => te262
  | 263 => te263
  | 264 => te264
  | 265 => te265
  | 266 => te266
  | 267 => te267
  | 268 => te268
  | 269 => te269
  | 270 => te270
  | 271 => te271
  | 272 => te272
  | 273 => te273
  | 274 => te274
  | 275 => te275
  | 276 => te276
  | 277 => te277
  | 278 => te278
  | 279 => te279
  | 280 => te280
  | 281 => te281
  | 282 => te282
  | 283 => te283
  | 284 => te284
  | 285 => te285
  | 286 => te286
  | 287 => te287
  | 288 => te288
  | 289 => te289
  | 290 => te290
  | 291 => te291
  | 292 => te292
  | 293 => te293
  | 294 => te294
  | 295 => te295
  | 296 => te296
  | 297 => te297
  | 298 => te298
  | 299 => te299
  | 300 => te300
  | 301 => te301
  | 302 => te302
  | 303 => te303
  | 304 => te304
  | 305 => te305
  | 306 => te306
  | 307 => te307
  | 308 => te308
  | 309 => te309
  | 310 => te310
  | 311 => te311
  | 312 => te312
  | 313 => te313
  | 314 => te314
  | 315 => te315
  | 316 => te316
  | 317 => te317
  | 318 => te318
  | 319 => te319
  | 320 => te320
  | 321 => te321
  | 322 => te322
  | 323 => te323
  | 324 => te324
  | 325 => te325
  | 326 => te326
  | 327 => te327
  | 328 => te328
  | 329 => te329
  | 330 => te330
  | 331 => te331
  | 332 => te332
  | 333 => te333
  | 334 => te334
  | 335 => te335
  | 336 => te336
  | 337 => te337
  | 338 => te338
  | 339 => te339
  | 340 => te340
  | 341 => te341
  | 342 => te342
  | 343 => te343
  | 344 => te344
  | 345 => te345
  | 346 => te346
  | 347 => te347
  | 348 => te348
  | 349 => te349
  | 350 => te350
  | 351 => te351
  | 352 => te352
  | 353 => te353
  | 354 => te354
  | 355 => te355
  | 356 => te356
  | 357 => te357
  | 358 => te358
  | 359 => te359
  | 360 => te360
  | 361 => te361
  | 362 => te362
  | 363 => te363
  | 364 => te364
  | 365 => te365
  | 366 => te366
  | 367 => te367
  | 368 => te368
  | 369 => te369
  | 370 => te370
  | 371 => te371
  | 372 => te372
  | 373 => te373
  | 374 => te374
  | 375 => te375
  | 376 => te376
  | 377 => te377
  | 378 => te378
  | 379 => te379
  | 380 => te380
  | 381 => te381
  | 382 => te382
  | 383 => te383
  | 384 => te384
  | 385 => te385
  | 386 => te386
  | 387 => te387
  | 388 => te388
  | 389 => te389
  | 390 => te390
  | 391 => te391
  | 392 => te392
  | 393 => te393
  | 394 => te394
  | 395 => te395
  | 396 => te396
  | 397 => te397
  | 398 => te398
  | 399 => te399
  | 400 => te400
  | 401 => te401
  | 402 => te402
  | 403 => te403
  | 404 => te404
  | 405 => te405
  | 406 => te406
  | 407 => te407
  | 408 => te408
  | 409 => te409
  | 410 => te410
  | 411 => te411
  | 412 => te412
  | 413 => te413
  | 414 => te414
  | 415 => te415
  | 416 => te416
  | 417 => te417
  | 418 => te418
  | 419 => te419
  | 420 => te420
  | 421 => te421
  | 422 => te422
  | 423 => te423
  | 424 => te424
  | 425 => te425
  | 426 => te426
  | 427 => te427
  | 428 => te428
  | 429 => te429
  | 430 => te430
  | 431 => te431
  | 432 => te432
  | 433 => te433
  | 434 => te434
  | 435 => te435
  | 436 => te436
  | 437 => te437
  | 438 => te438
  | 439 => te439
  | 440 => te440
  | 441 => te441
  | 442 => te442
  | 443 => te443
  | 444 => te444
  | 445 => te445
  | 446 => te446
  | 447 => te447
  | 448 => te448
  | 449 => te449
  | 450 => te450
  | 451 => te451
  | 452 => te452
  | 453 => te453
  | 454 => te454
  | 455 => te455
  | 456 => te456
  | 457 => te457
  | 458 => te458
  | 459 => te459
  | 460 => te460
  | 461 => te461
  | 462 => te462
  | 463 => te463
  | 464 => te464
  | 465 => te465
  | 466 => te466
  | 467 => te467
  | 468 => te468
  | 469 => te469
  | 470 => te470
  | 471 => te471
  | 472 => te472
  | 473 => te473
  | 474 => te474
  | 475 => te475
  | 476 => te476
  | 477 => te477
  | 478 => te478
  | 479 => te479
  | 480 => te480
  | 481 => te481
  | 482 => te482
  | 483 => te483
  | 484 => te484
  | 485 => te485
  | 486 => te486
  | 487 => te487
  | 488 => te488
  | 489 => te489
  | 490 => te490
  | 491 => te491
  | 492 => te492
  | 493 => te493
  | 494 => te494
  | 495 => te495
  | 496 => te496
  | 497 => te497
  | 498 => te498
  | 499 => te499
  | 500 => te500
  | 501 => te501
  | 502 => te502
  | 503 => te503
  | 504 => te504
  | 505 => te505
  | 506 => te506
  | 507 => te507
  | 508 => te508
  | 509 => te509
  | 510 => te510
  | 511 => te511
  | _ => te000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem valid (k : ℕ) (hk : k < 512) : TrigWitnessValid k (entry k) := by
  interval_cases k
  · exact tv000
  · exact tv001
  · exact tv002
  · exact tv003
  · exact tv004
  · exact tv005
  · exact tv006
  · exact tv007
  · exact tv008
  · exact tv009
  · exact tv010
  · exact tv011
  · exact tv012
  · exact tv013
  · exact tv014
  · exact tv015
  · exact tv016
  · exact tv017
  · exact tv018
  · exact tv019
  · exact tv020
  · exact tv021
  · exact tv022
  · exact tv023
  · exact tv024
  · exact tv025
  · exact tv026
  · exact tv027
  · exact tv028
  · exact tv029
  · exact tv030
  · exact tv031
  · exact tv032
  · exact tv033
  · exact tv034
  · exact tv035
  · exact tv036
  · exact tv037
  · exact tv038
  · exact tv039
  · exact tv040
  · exact tv041
  · exact tv042
  · exact tv043
  · exact tv044
  · exact tv045
  · exact tv046
  · exact tv047
  · exact tv048
  · exact tv049
  · exact tv050
  · exact tv051
  · exact tv052
  · exact tv053
  · exact tv054
  · exact tv055
  · exact tv056
  · exact tv057
  · exact tv058
  · exact tv059
  · exact tv060
  · exact tv061
  · exact tv062
  · exact tv063
  · exact tv064
  · exact tv065
  · exact tv066
  · exact tv067
  · exact tv068
  · exact tv069
  · exact tv070
  · exact tv071
  · exact tv072
  · exact tv073
  · exact tv074
  · exact tv075
  · exact tv076
  · exact tv077
  · exact tv078
  · exact tv079
  · exact tv080
  · exact tv081
  · exact tv082
  · exact tv083
  · exact tv084
  · exact tv085
  · exact tv086
  · exact tv087
  · exact tv088
  · exact tv089
  · exact tv090
  · exact tv091
  · exact tv092
  · exact tv093
  · exact tv094
  · exact tv095
  · exact tv096
  · exact tv097
  · exact tv098
  · exact tv099
  · exact tv100
  · exact tv101
  · exact tv102
  · exact tv103
  · exact tv104
  · exact tv105
  · exact tv106
  · exact tv107
  · exact tv108
  · exact tv109
  · exact tv110
  · exact tv111
  · exact tv112
  · exact tv113
  · exact tv114
  · exact tv115
  · exact tv116
  · exact tv117
  · exact tv118
  · exact tv119
  · exact tv120
  · exact tv121
  · exact tv122
  · exact tv123
  · exact tv124
  · exact tv125
  · exact tv126
  · exact tv127
  · exact tv128
  · exact tv129
  · exact tv130
  · exact tv131
  · exact tv132
  · exact tv133
  · exact tv134
  · exact tv135
  · exact tv136
  · exact tv137
  · exact tv138
  · exact tv139
  · exact tv140
  · exact tv141
  · exact tv142
  · exact tv143
  · exact tv144
  · exact tv145
  · exact tv146
  · exact tv147
  · exact tv148
  · exact tv149
  · exact tv150
  · exact tv151
  · exact tv152
  · exact tv153
  · exact tv154
  · exact tv155
  · exact tv156
  · exact tv157
  · exact tv158
  · exact tv159
  · exact tv160
  · exact tv161
  · exact tv162
  · exact tv163
  · exact tv164
  · exact tv165
  · exact tv166
  · exact tv167
  · exact tv168
  · exact tv169
  · exact tv170
  · exact tv171
  · exact tv172
  · exact tv173
  · exact tv174
  · exact tv175
  · exact tv176
  · exact tv177
  · exact tv178
  · exact tv179
  · exact tv180
  · exact tv181
  · exact tv182
  · exact tv183
  · exact tv184
  · exact tv185
  · exact tv186
  · exact tv187
  · exact tv188
  · exact tv189
  · exact tv190
  · exact tv191
  · exact tv192
  · exact tv193
  · exact tv194
  · exact tv195
  · exact tv196
  · exact tv197
  · exact tv198
  · exact tv199
  · exact tv200
  · exact tv201
  · exact tv202
  · exact tv203
  · exact tv204
  · exact tv205
  · exact tv206
  · exact tv207
  · exact tv208
  · exact tv209
  · exact tv210
  · exact tv211
  · exact tv212
  · exact tv213
  · exact tv214
  · exact tv215
  · exact tv216
  · exact tv217
  · exact tv218
  · exact tv219
  · exact tv220
  · exact tv221
  · exact tv222
  · exact tv223
  · exact tv224
  · exact tv225
  · exact tv226
  · exact tv227
  · exact tv228
  · exact tv229
  · exact tv230
  · exact tv231
  · exact tv232
  · exact tv233
  · exact tv234
  · exact tv235
  · exact tv236
  · exact tv237
  · exact tv238
  · exact tv239
  · exact tv240
  · exact tv241
  · exact tv242
  · exact tv243
  · exact tv244
  · exact tv245
  · exact tv246
  · exact tv247
  · exact tv248
  · exact tv249
  · exact tv250
  · exact tv251
  · exact tv252
  · exact tv253
  · exact tv254
  · exact tv255
  · exact tv256
  · exact tv257
  · exact tv258
  · exact tv259
  · exact tv260
  · exact tv261
  · exact tv262
  · exact tv263
  · exact tv264
  · exact tv265
  · exact tv266
  · exact tv267
  · exact tv268
  · exact tv269
  · exact tv270
  · exact tv271
  · exact tv272
  · exact tv273
  · exact tv274
  · exact tv275
  · exact tv276
  · exact tv277
  · exact tv278
  · exact tv279
  · exact tv280
  · exact tv281
  · exact tv282
  · exact tv283
  · exact tv284
  · exact tv285
  · exact tv286
  · exact tv287
  · exact tv288
  · exact tv289
  · exact tv290
  · exact tv291
  · exact tv292
  · exact tv293
  · exact tv294
  · exact tv295
  · exact tv296
  · exact tv297
  · exact tv298
  · exact tv299
  · exact tv300
  · exact tv301
  · exact tv302
  · exact tv303
  · exact tv304
  · exact tv305
  · exact tv306
  · exact tv307
  · exact tv308
  · exact tv309
  · exact tv310
  · exact tv311
  · exact tv312
  · exact tv313
  · exact tv314
  · exact tv315
  · exact tv316
  · exact tv317
  · exact tv318
  · exact tv319
  · exact tv320
  · exact tv321
  · exact tv322
  · exact tv323
  · exact tv324
  · exact tv325
  · exact tv326
  · exact tv327
  · exact tv328
  · exact tv329
  · exact tv330
  · exact tv331
  · exact tv332
  · exact tv333
  · exact tv334
  · exact tv335
  · exact tv336
  · exact tv337
  · exact tv338
  · exact tv339
  · exact tv340
  · exact tv341
  · exact tv342
  · exact tv343
  · exact tv344
  · exact tv345
  · exact tv346
  · exact tv347
  · exact tv348
  · exact tv349
  · exact tv350
  · exact tv351
  · exact tv352
  · exact tv353
  · exact tv354
  · exact tv355
  · exact tv356
  · exact tv357
  · exact tv358
  · exact tv359
  · exact tv360
  · exact tv361
  · exact tv362
  · exact tv363
  · exact tv364
  · exact tv365
  · exact tv366
  · exact tv367
  · exact tv368
  · exact tv369
  · exact tv370
  · exact tv371
  · exact tv372
  · exact tv373
  · exact tv374
  · exact tv375
  · exact tv376
  · exact tv377
  · exact tv378
  · exact tv379
  · exact tv380
  · exact tv381
  · exact tv382
  · exact tv383
  · exact tv384
  · exact tv385
  · exact tv386
  · exact tv387
  · exact tv388
  · exact tv389
  · exact tv390
  · exact tv391
  · exact tv392
  · exact tv393
  · exact tv394
  · exact tv395
  · exact tv396
  · exact tv397
  · exact tv398
  · exact tv399
  · exact tv400
  · exact tv401
  · exact tv402
  · exact tv403
  · exact tv404
  · exact tv405
  · exact tv406
  · exact tv407
  · exact tv408
  · exact tv409
  · exact tv410
  · exact tv411
  · exact tv412
  · exact tv413
  · exact tv414
  · exact tv415
  · exact tv416
  · exact tv417
  · exact tv418
  · exact tv419
  · exact tv420
  · exact tv421
  · exact tv422
  · exact tv423
  · exact tv424
  · exact tv425
  · exact tv426
  · exact tv427
  · exact tv428
  · exact tv429
  · exact tv430
  · exact tv431
  · exact tv432
  · exact tv433
  · exact tv434
  · exact tv435
  · exact tv436
  · exact tv437
  · exact tv438
  · exact tv439
  · exact tv440
  · exact tv441
  · exact tv442
  · exact tv443
  · exact tv444
  · exact tv445
  · exact tv446
  · exact tv447
  · exact tv448
  · exact tv449
  · exact tv450
  · exact tv451
  · exact tv452
  · exact tv453
  · exact tv454
  · exact tv455
  · exact tv456
  · exact tv457
  · exact tv458
  · exact tv459
  · exact tv460
  · exact tv461
  · exact tv462
  · exact tv463
  · exact tv464
  · exact tv465
  · exact tv466
  · exact tv467
  · exact tv468
  · exact tv469
  · exact tv470
  · exact tv471
  · exact tv472
  · exact tv473
  · exact tv474
  · exact tv475
  · exact tv476
  · exact tv477
  · exact tv478
  · exact tv479
  · exact tv480
  · exact tv481
  · exact tv482
  · exact tv483
  · exact tv484
  · exact tv485
  · exact tv486
  · exact tv487
  · exact tv488
  · exact tv489
  · exact tv490
  · exact tv491
  · exact tv492
  · exact tv493
  · exact tv494
  · exact tv495
  · exact tv496
  · exact tv497
  · exact tv498
  · exact tv499
  · exact tv500
  · exact tv501
  · exact tv502
  · exact tv503
  · exact tv504
  · exact tv505
  · exact tv506
  · exact tv507
  · exact tv508
  · exact tv509
  · exact tv510
  · exact tv511
end EHP.TrigTable
end
section
namespace EHP
instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (List.mem_toFinset.mp hr)
theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs) hne
theorem rectangleList_checked (T : ℕ → Inclusion.DInterval Dyadic × Inclusion.DInterval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, quarticRectangleCheck T a r = true) :
    ∀ r ∈ rs.toFinset, quarticRectangleCheck T a r = true := by
  intro r hr
  exact hc r (List.mem_toFinset.mp hr)
theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn
end EHP
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 107) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (dP (-16321639) 24) (dP (-15975363) 24)), (.Icc (dP (-4690185) 24) (dP (-4417011) 24))⟩
  J := ⟨(.Icc (dP 19952401 24) (dP 20543871 24)), (.Icc (dP 3133310 24) (dP 3661956 24))⟩
  C := ⟨(.Icc (dP 8866549 24) (dP 9248540 24)), (.Icc (dP 240145 24) (dP 622713 24))⟩
  Z := ⟨(.Icc (dP (-20459784) 24) (dP (-20356379) 24)), (.Icc (dP (-2288140) 24) (dP (-2160995) 24))⟩
  F := (20587335 / 16777216)
  G := (9146255 / 16777216)
  gamma := (3390837 / 4194304)
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc000 : GridRectangle := ⟨112, 120, 80, 96⟩
def rc001 : GridRectangle := ⟨120, 128, 80, 96⟩
def rc002 : GridRectangle := ⟨128, 136, 80, 96⟩
def rc003 : GridRectangle := ⟨88, 96, 88, 96⟩
def rc004 : GridRectangle := ⟨72, 80, 112, 120⟩
def rc005 : GridRectangle := ⟨72, 80, 120, 128⟩
def rc006 : GridRectangle := ⟨80, 88, 104, 112⟩
def rc007 : GridRectangle := ⟨88, 96, 96, 104⟩
def rc008 : GridRectangle := ⟨88, 96, 104, 112⟩
def rc009 : GridRectangle := ⟨80, 88, 112, 120⟩
def rc010 : GridRectangle := ⟨80, 88, 120, 128⟩
def rc011 : GridRectangle := ⟨88, 96, 112, 120⟩
def rc012 : GridRectangle := ⟨88, 96, 120, 128⟩
def rc013 : GridRectangle := ⟨96, 104, 88, 96⟩
def rc014 : GridRectangle := ⟨104, 112, 80, 88⟩
def rc015 : GridRectangle := ⟨104, 112, 88, 96⟩
def rc016 : GridRectangle := ⟨96, 104, 96, 104⟩
def rc017 : GridRectangle := ⟨96, 104, 104, 112⟩
def rc018 : GridRectangle := ⟨104, 112, 96, 104⟩
def rc019 : GridRectangle := ⟨104, 112, 104, 112⟩
def rc020 : GridRectangle := ⟨96, 104, 112, 120⟩
def rc021 : GridRectangle := ⟨96, 104, 120, 128⟩
def rc022 : GridRectangle := ⟨112, 120, 96, 104⟩
def rc023 : GridRectangle := ⟨120, 128, 96, 104⟩
def rc024 : GridRectangle := ⟨80, 88, 128, 136⟩
def rc025 : GridRectangle := ⟨88, 96, 128, 136⟩
def rc026 : GridRectangle := ⟨136, 144, 80, 88⟩
def rc027 : GridRectangle := ⟨136, 144, 88, 96⟩
def rc028 : GridRectangle := ⟨144, 152, 88, 96⟩
def rc029 : GridRectangle := ⟨128, 136, 96, 104⟩
def rc030 : GridRectangle := ⟨136, 144, 96, 104⟩
def rc031 : GridRectangle := ⟨136, 144, 104, 112⟩
def rc032 : GridRectangle := ⟨144, 152, 96, 104⟩
def rc033 : GridRectangle := ⟨144, 152, 104, 112⟩
def rc034 : GridRectangle := ⟨152, 160, 96, 104⟩
def rc035 : GridRectangle := ⟨152, 160, 104, 112⟩
def rc036 : GridRectangle := ⟨144, 152, 112, 120⟩
def rc037 : GridRectangle := ⟨144, 152, 120, 128⟩
def rc038 : GridRectangle := ⟨152, 160, 112, 120⟩
def rc039 : GridRectangle := ⟨152, 160, 120, 128⟩
def rc040 : GridRectangle := ⟨160, 168, 104, 112⟩
def rc041 : GridRectangle := ⟨160, 168, 112, 120⟩
def rc042 : GridRectangle := ⟨160, 168, 120, 128⟩
def rc043 : GridRectangle := ⟨168, 176, 120, 128⟩
def rc044 : GridRectangle := ⟨152, 160, 128, 136⟩
def rc045 : GridRectangle := ⟨76, 80, 104, 112⟩
def rc046 : GridRectangle := ⟨68, 72, 112, 120⟩
def rc047 : GridRectangle := ⟨64, 68, 120, 128⟩
def rc048 : GridRectangle := ⟨68, 72, 120, 128⟩
def rc049 : GridRectangle := ⟨80, 84, 96, 104⟩
def rc050 : GridRectangle := ⟨84, 88, 96, 104⟩
def rc051 : GridRectangle := ⟨100, 104, 80, 88⟩
def rc052 : GridRectangle := ⟨104, 108, 112, 120⟩
def rc053 : GridRectangle := ⟨108, 112, 112, 120⟩
def rc054 : GridRectangle := ⟨104, 108, 120, 128⟩
def rc055 : GridRectangle := ⟨108, 112, 120, 128⟩
def rc056 : GridRectangle := ⟨112, 116, 104, 112⟩
def rc057 : GridRectangle := ⟨116, 120, 104, 112⟩
def rc058 : GridRectangle := ⟨120, 124, 104, 112⟩
def rc059 : GridRectangle := ⟨124, 128, 104, 112⟩
def rc060 : GridRectangle := ⟨72, 76, 128, 136⟩
def rc061 : GridRectangle := ⟨76, 80, 128, 136⟩
def rc062 : GridRectangle := ⟨96, 100, 128, 136⟩
def rc063 : GridRectangle := ⟨100, 104, 128, 136⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc064 : GridRectangle := ⟨152, 156, 88, 96⟩
def rc065 : GridRectangle := ⟨128, 132, 104, 112⟩
def rc066 : GridRectangle := ⟨132, 136, 104, 112⟩
def rc067 : GridRectangle := ⟨132, 136, 120, 128⟩
def rc068 : GridRectangle := ⟨136, 140, 112, 120⟩
def rc069 : GridRectangle := ⟨140, 144, 112, 120⟩
def rc070 : GridRectangle := ⟨136, 140, 120, 128⟩
def rc071 : GridRectangle := ⟨140, 144, 120, 128⟩
def rc072 : GridRectangle := ⟨160, 164, 96, 104⟩
def rc073 : GridRectangle := ⟨168, 172, 104, 112⟩
def rc074 : GridRectangle := ⟨168, 172, 112, 120⟩
def rc075 : GridRectangle := ⟨172, 176, 112, 120⟩
def rc076 : GridRectangle := ⟨176, 180, 120, 128⟩
def rc077 : GridRectangle := ⟨140, 144, 128, 136⟩
def rc078 : GridRectangle := ⟨144, 148, 128, 136⟩
def rc079 : GridRectangle := ⟨148, 152, 128, 136⟩
def rc080 : GridRectangle := ⟨160, 164, 128, 136⟩
def rc081 : GridRectangle := ⟨164, 168, 128, 136⟩
def rc082 : GridRectangle := ⟨168, 172, 128, 136⟩
def rc083 : GridRectangle := ⟨172, 176, 128, 136⟩
def rc084 : GridRectangle := ⟨84, 88, 92, 96⟩
def rc085 : GridRectangle := ⟨92, 96, 84, 88⟩
def rc086 : GridRectangle := ⟨68, 72, 108, 112⟩
def rc087 : GridRectangle := ⟨76, 80, 100, 104⟩
def rc088 : GridRectangle := ⟨72, 76, 104, 108⟩
def rc089 : GridRectangle := ⟨72, 76, 108, 112⟩
def rc090 : GridRectangle := ⟨64, 68, 116, 120⟩
def rc091 : GridRectangle := ⟨108, 112, 76, 80⟩
def rc092 : GridRectangle := ⟨96, 100, 84, 88⟩
def rc093 : GridRectangle := ⟨112, 116, 76, 80⟩
def rc094 : GridRectangle := ⟨116, 120, 76, 80⟩
def rc095 : GridRectangle := ⟨120, 124, 76, 80⟩
def rc096 : GridRectangle := ⟨124, 128, 76, 80⟩
def rc097 : GridRectangle := ⟨112, 116, 112, 116⟩
def rc098 : GridRectangle := ⟨112, 116, 116, 120⟩
def rc099 : GridRectangle := ⟨116, 120, 112, 116⟩
def rc100 : GridRectangle := ⟨112, 116, 120, 124⟩
def rc101 : GridRectangle := ⟨120, 124, 112, 116⟩
def rc102 : GridRectangle := ⟨124, 128, 112, 116⟩
def rc103 : GridRectangle := ⟨64, 68, 128, 132⟩
def rc104 : GridRectangle := ⟨68, 72, 128, 132⟩
def rc105 : GridRectangle := ⟨68, 72, 132, 136⟩
def rc106 : GridRectangle := ⟨76, 80, 136, 140⟩
def rc107 : GridRectangle := ⟨80, 84, 136, 140⟩
def rc108 : GridRectangle := ⟨84, 88, 136, 140⟩
def rc109 : GridRectangle := ⟨88, 92, 136, 140⟩
def rc110 : GridRectangle := ⟨92, 96, 136, 140⟩
def rc111 : GridRectangle := ⟨96, 100, 136, 140⟩
def rc112 : GridRectangle := ⟨104, 108, 128, 132⟩
def rc113 : GridRectangle := ⟨104, 108, 132, 136⟩
def rc114 : GridRectangle := ⟨108, 112, 128, 132⟩
def rc115 : GridRectangle := ⟨128, 132, 76, 80⟩
def rc116 : GridRectangle := ⟨132, 136, 76, 80⟩
def rc117 : GridRectangle := ⟨144, 148, 84, 88⟩
def rc118 : GridRectangle := ⟨148, 152, 84, 88⟩
def rc119 : GridRectangle := ⟨156, 160, 92, 96⟩
def rc120 : GridRectangle := ⟨128, 132, 112, 116⟩
def rc121 : GridRectangle := ⟨128, 132, 116, 120⟩
def rc122 : GridRectangle := ⟨132, 136, 112, 116⟩
def rc123 : GridRectangle := ⟨132, 136, 116, 120⟩
def rc124 : GridRectangle := ⟨164, 168, 100, 104⟩
def rc125 : GridRectangle := ⟨172, 176, 108, 112⟩
def rc126 : GridRectangle := ⟨176, 180, 116, 120⟩
def rc127 : GridRectangle := ⟨180, 184, 124, 128⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc128 : GridRectangle := ⟨132, 136, 128, 132⟩
def rc129 : GridRectangle := ⟨136, 140, 128, 132⟩
def rc130 : GridRectangle := ⟨136, 140, 132, 136⟩
def rc131 : GridRectangle := ⟨140, 144, 136, 140⟩
def rc132 : GridRectangle := ⟨144, 148, 136, 140⟩
def rc133 : GridRectangle := ⟨148, 152, 136, 140⟩
def rc134 : GridRectangle := ⟨152, 156, 136, 140⟩
def rc135 : GridRectangle := ⟨156, 160, 136, 140⟩
def rc136 : GridRectangle := ⟨160, 164, 136, 140⟩
def rc137 : GridRectangle := ⟨164, 168, 136, 140⟩
def rc138 : GridRectangle := ⟨176, 180, 128, 132⟩
def rc139 : GridRectangle := ⟨62, 64, 120, 124⟩
def rc140 : GridRectangle := ⟨60, 62, 124, 128⟩
def rc141 : GridRectangle := ⟨62, 64, 124, 128⟩
def rc142 : GridRectangle := ⟨82, 84, 92, 96⟩
def rc143 : GridRectangle := ⟨86, 88, 88, 92⟩
def rc144 : GridRectangle := ⟨74, 76, 100, 104⟩
def rc145 : GridRectangle := ⟨78, 80, 96, 100⟩
def rc146 : GridRectangle := ⟨66, 68, 112, 116⟩
def rc147 : GridRectangle := ⟨98, 100, 80, 84⟩
def rc148 : GridRectangle := ⟨116, 118, 116, 120⟩
def rc149 : GridRectangle := ⟨118, 120, 116, 120⟩
def rc150 : GridRectangle := ⟨112, 114, 124, 128⟩
def rc151 : GridRectangle := ⟨114, 116, 124, 128⟩
def rc152 : GridRectangle := ⟨116, 118, 120, 124⟩
def rc153 : GridRectangle := ⟨116, 118, 124, 128⟩
def rc154 : GridRectangle := ⟨120, 122, 116, 120⟩
def rc155 : GridRectangle := ⟨122, 124, 116, 120⟩
def rc156 : GridRectangle := ⟨124, 126, 116, 120⟩
def rc157 : GridRectangle := ⟨126, 128, 116, 120⟩
def rc158 : GridRectangle := ⟨62, 64, 128, 132⟩
def rc159 : GridRectangle := ⟨64, 66, 132, 136⟩
def rc160 : GridRectangle := ⟨66, 68, 132, 136⟩
def rc161 : GridRectangle := ⟨72, 74, 136, 140⟩
def rc162 : GridRectangle := ⟨74, 76, 136, 140⟩
def rc163 : GridRectangle := ⟨100, 102, 136, 140⟩
def rc164 : GridRectangle := ⟨102, 104, 136, 140⟩
def rc165 : GridRectangle := ⟨108, 110, 132, 136⟩
def rc166 : GridRectangle := ⟨110, 112, 132, 136⟩
def rc167 : GridRectangle := ⟨104, 106, 136, 140⟩
def rc168 : GridRectangle := ⟨112, 114, 128, 132⟩
def rc169 : GridRectangle := ⟨114, 116, 128, 132⟩
def rc170 : GridRectangle := ⟨144, 146, 80, 84⟩
def rc171 : GridRectangle := ⟨156, 158, 88, 92⟩
def rc172 : GridRectangle := ⟨128, 130, 120, 124⟩
def rc173 : GridRectangle := ⟨130, 132, 120, 124⟩
def rc174 : GridRectangle := ⟨128, 130, 124, 128⟩
def rc175 : GridRectangle := ⟨130, 132, 124, 128⟩
def rc176 : GridRectangle := ⟨160, 162, 92, 96⟩
def rc177 : GridRectangle := ⟨164, 166, 96, 100⟩
def rc178 : GridRectangle := ⟨168, 170, 100, 104⟩
def rc179 : GridRectangle := ⟨172, 174, 104, 108⟩
def rc180 : GridRectangle := ⟨176, 178, 112, 116⟩
def rc181 : GridRectangle := ⟨178, 180, 112, 116⟩
def rc182 : GridRectangle := ⟨180, 182, 116, 120⟩
def rc183 : GridRectangle := ⟨180, 182, 120, 124⟩
def rc184 : GridRectangle := ⟨182, 184, 120, 124⟩
def rc185 : GridRectangle := ⟨128, 130, 128, 132⟩
def rc186 : GridRectangle := ⟨130, 132, 128, 132⟩
def rc187 : GridRectangle := ⟨132, 134, 132, 136⟩
def rc188 : GridRectangle := ⟨134, 136, 132, 136⟩
def rc189 : GridRectangle := ⟨136, 138, 136, 140⟩
def rc190 : GridRectangle := ⟨138, 140, 136, 140⟩
def rc191 : GridRectangle := ⟨168, 170, 136, 140⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc192 : GridRectangle := ⟨170, 172, 136, 140⟩
def rc193 : GridRectangle := ⟨176, 178, 132, 136⟩
def rc194 : GridRectangle := ⟨178, 180, 132, 136⟩
def rc195 : GridRectangle := ⟨180, 182, 128, 132⟩
def rc196 : GridRectangle := ⟨182, 184, 128, 132⟩
def rc197 : GridRectangle := ⟨62, 64, 116, 118⟩
def rc198 : GridRectangle := ⟨62, 64, 118, 120⟩
def rc199 : GridRectangle := ⟨60, 62, 122, 124⟩
def rc200 : GridRectangle := ⟨80, 82, 94, 96⟩
def rc201 : GridRectangle := ⟨84, 86, 90, 92⟩
def rc202 : GridRectangle := ⟨90, 92, 86, 88⟩
def rc203 : GridRectangle := ⟨66, 68, 110, 112⟩
def rc204 : GridRectangle := ⟨70, 72, 104, 106⟩
def rc205 : GridRectangle := ⟨70, 72, 106, 108⟩
def rc206 : GridRectangle := ⟨72, 74, 102, 104⟩
def rc207 : GridRectangle := ⟨76, 78, 98, 100⟩
def rc208 : GridRectangle := ⟨64, 66, 114, 116⟩
def rc209 : GridRectangle := ⟨104, 106, 78, 80⟩
def rc210 : GridRectangle := ⟨106, 108, 78, 80⟩
def rc211 : GridRectangle := ⟨96, 98, 82, 84⟩
def rc212 : GridRectangle := ⟨118, 120, 74, 76⟩
def rc213 : GridRectangle := ⟨120, 122, 74, 76⟩
def rc214 : GridRectangle := ⟨122, 124, 74, 76⟩
def rc215 : GridRectangle := ⟨124, 126, 74, 76⟩
def rc216 : GridRectangle := ⟨126, 128, 74, 76⟩
def rc217 : GridRectangle := ⟨118, 120, 120, 122⟩
def rc218 : GridRectangle := ⟨120, 122, 120, 122⟩
def rc219 : GridRectangle := ⟨122, 124, 120, 122⟩
def rc220 : GridRectangle := ⟨124, 126, 120, 122⟩
def rc221 : GridRectangle := ⟨126, 128, 120, 122⟩
def rc222 : GridRectangle := ⟨126, 128, 122, 124⟩
def rc223 : GridRectangle := ⟨126, 128, 124, 126⟩
def rc224 : GridRectangle := ⟨126, 128, 126, 128⟩
def rc225 : GridRectangle := ⟨60, 62, 128, 130⟩
def rc226 : GridRectangle := ⟨60, 62, 130, 132⟩
def rc227 : GridRectangle := ⟨62, 64, 132, 134⟩
def rc228 : GridRectangle := ⟨66, 68, 136, 138⟩
def rc229 : GridRectangle := ⟨68, 70, 136, 138⟩
def rc230 : GridRectangle := ⟨70, 72, 136, 138⟩
def rc231 : GridRectangle := ⟨70, 72, 138, 140⟩
def rc232 : GridRectangle := ⟨76, 78, 140, 142⟩
def rc233 : GridRectangle := ⟨78, 80, 140, 142⟩
def rc234 : GridRectangle := ⟨80, 82, 140, 142⟩
def rc235 : GridRectangle := ⟨82, 84, 140, 142⟩
def rc236 : GridRectangle := ⟨84, 86, 140, 142⟩
def rc237 : GridRectangle := ⟨86, 88, 140, 142⟩
def rc238 : GridRectangle := ⟨88, 90, 140, 142⟩
def rc239 : GridRectangle := ⟨88, 90, 142, 144⟩
def rc240 : GridRectangle := ⟨90, 92, 140, 142⟩
def rc241 : GridRectangle := ⟨90, 92, 142, 144⟩
def rc242 : GridRectangle := ⟨92, 94, 140, 142⟩
def rc243 : GridRectangle := ⟨92, 94, 142, 144⟩
def rc244 : GridRectangle := ⟨94, 96, 140, 142⟩
def rc245 : GridRectangle := ⟨96, 98, 140, 142⟩
def rc246 : GridRectangle := ⟨98, 100, 140, 142⟩
def rc247 : GridRectangle := ⟨100, 102, 140, 142⟩
def rc248 : GridRectangle := ⟨102, 104, 140, 142⟩
def rc249 : GridRectangle := ⟨106, 108, 136, 138⟩
def rc250 : GridRectangle := ⟨106, 108, 138, 140⟩
def rc251 : GridRectangle := ⟨108, 110, 136, 138⟩
def rc252 : GridRectangle := ⟨110, 112, 136, 138⟩
def rc253 : GridRectangle := ⟨112, 114, 132, 134⟩
def rc254 : GridRectangle := ⟨112, 114, 134, 136⟩
def rc255 : GridRectangle := ⟨114, 116, 132, 134⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc256 : GridRectangle := ⟨116, 118, 128, 130⟩
def rc257 : GridRectangle := ⟨116, 118, 130, 132⟩
def rc258 : GridRectangle := ⟨126, 128, 128, 130⟩
def rc259 : GridRectangle := ⟨136, 138, 78, 80⟩
def rc260 : GridRectangle := ⟨138, 140, 78, 80⟩
def rc261 : GridRectangle := ⟨140, 142, 78, 80⟩
def rc262 : GridRectangle := ⟨146, 148, 82, 84⟩
def rc263 : GridRectangle := ⟨148, 150, 82, 84⟩
def rc264 : GridRectangle := ⟨152, 154, 86, 88⟩
def rc265 : GridRectangle := ⟨154, 156, 86, 88⟩
def rc266 : GridRectangle := ⟨158, 160, 90, 92⟩
def rc267 : GridRectangle := ⟨162, 164, 94, 96⟩
def rc268 : GridRectangle := ⟨166, 168, 98, 100⟩
def rc269 : GridRectangle := ⟨170, 172, 102, 104⟩
def rc270 : GridRectangle := ⟨174, 176, 106, 108⟩
def rc271 : GridRectangle := ⟨176, 178, 110, 112⟩
def rc272 : GridRectangle := ⟨128, 130, 132, 134⟩
def rc273 : GridRectangle := ⟨130, 132, 132, 134⟩
def rc274 : GridRectangle := ⟨130, 132, 134, 136⟩
def rc275 : GridRectangle := ⟨132, 134, 136, 138⟩
def rc276 : GridRectangle := ⟨134, 136, 136, 138⟩
def rc277 : GridRectangle := ⟨138, 140, 140, 142⟩
def rc278 : GridRectangle := ⟨140, 142, 140, 142⟩
def rc279 : GridRectangle := ⟨142, 144, 140, 142⟩
def rc280 : GridRectangle := ⟨144, 146, 140, 142⟩
def rc281 : GridRectangle := ⟨146, 148, 140, 142⟩
def rc282 : GridRectangle := ⟨146, 148, 142, 144⟩
def rc283 : GridRectangle := ⟨148, 150, 140, 142⟩
def rc284 : GridRectangle := ⟨148, 150, 142, 144⟩
def rc285 : GridRectangle := ⟨150, 152, 140, 142⟩
def rc286 : GridRectangle := ⟨150, 152, 142, 144⟩
def rc287 : GridRectangle := ⟨152, 154, 140, 142⟩
def rc288 : GridRectangle := ⟨152, 154, 142, 144⟩
def rc289 : GridRectangle := ⟨154, 156, 140, 142⟩
def rc290 : GridRectangle := ⟨154, 156, 142, 144⟩
def rc291 : GridRectangle := ⟨156, 158, 140, 142⟩
def rc292 : GridRectangle := ⟨156, 158, 142, 144⟩
def rc293 : GridRectangle := ⟨158, 160, 140, 142⟩
def rc294 : GridRectangle := ⟨158, 160, 142, 144⟩
def rc295 : GridRectangle := ⟨160, 162, 140, 142⟩
def rc296 : GridRectangle := ⟨160, 162, 142, 144⟩
def rc297 : GridRectangle := ⟨162, 164, 140, 142⟩
def rc298 : GridRectangle := ⟨164, 166, 140, 142⟩
def rc299 : GridRectangle := ⟨166, 168, 140, 142⟩
def rc300 : GridRectangle := ⟨168, 170, 140, 142⟩
def rc301 : GridRectangle := ⟨172, 174, 136, 138⟩
def rc302 : GridRectangle := ⟨172, 174, 138, 140⟩
def rc303 : GridRectangle := ⟨174, 176, 136, 138⟩
def rc304 : GridRectangle := ⟨180, 182, 132, 134⟩
def rc305 : GridRectangle := ⟨176, 178, 136, 138⟩
def rc306 : GridRectangle := ⟨63, 64, 114, 116⟩
def rc307 : GridRectangle := ⟨61, 62, 118, 120⟩
def rc308 : GridRectangle := ⟨59, 60, 126, 128⟩
def rc309 : GridRectangle := ⟨61, 62, 120, 122⟩
def rc310 : GridRectangle := ⟨79, 80, 94, 96⟩
def rc311 : GridRectangle := ⟨81, 82, 92, 94⟩
def rc312 : GridRectangle := ⟨89, 90, 86, 88⟩
def rc313 : GridRectangle := ⟨91, 92, 84, 86⟩
def rc314 : GridRectangle := ⟨95, 96, 82, 84⟩
def rc315 : GridRectangle := ⟨67, 68, 108, 110⟩
def rc316 : GridRectangle := ⟨69, 70, 106, 108⟩
def rc317 : GridRectangle := ⟨75, 76, 98, 100⟩
def rc318 : GridRectangle := ⟨77, 78, 96, 98⟩
def rc319 : GridRectangle := ⟨64, 65, 112, 114⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc320 : GridRectangle := ⟨65, 66, 112, 114⟩
def rc321 : GridRectangle := ⟨103, 104, 78, 80⟩
def rc322 : GridRectangle := ⟨117, 118, 74, 76⟩
def rc323 : GridRectangle := ⟨118, 119, 122, 124⟩
def rc324 : GridRectangle := ⟨119, 120, 122, 124⟩
def rc325 : GridRectangle := ⟨118, 119, 124, 126⟩
def rc326 : GridRectangle := ⟨119, 120, 124, 126⟩
def rc327 : GridRectangle := ⟨118, 119, 126, 128⟩
def rc328 : GridRectangle := ⟨119, 120, 126, 128⟩
def rc329 : GridRectangle := ⟨120, 121, 122, 124⟩
def rc330 : GridRectangle := ⟨124, 125, 122, 124⟩
def rc331 : GridRectangle := ⟨125, 126, 122, 124⟩
def rc332 : GridRectangle := ⟨125, 126, 124, 126⟩
def rc333 : GridRectangle := ⟨125, 126, 126, 128⟩
def rc334 : GridRectangle := ⟨59, 60, 128, 130⟩
def rc335 : GridRectangle := ⟨61, 62, 132, 134⟩
def rc336 : GridRectangle := ⟨62, 63, 134, 136⟩
def rc337 : GridRectangle := ⟨63, 64, 134, 136⟩
def rc338 : GridRectangle := ⟨65, 66, 136, 138⟩
def rc339 : GridRectangle := ⟨68, 69, 138, 140⟩
def rc340 : GridRectangle := ⟨69, 70, 138, 140⟩
def rc341 : GridRectangle := ⟨74, 75, 140, 142⟩
def rc342 : GridRectangle := ⟨75, 76, 140, 142⟩
def rc343 : GridRectangle := ⟨83, 84, 142, 144⟩
def rc344 : GridRectangle := ⟨84, 85, 142, 144⟩
def rc345 : GridRectangle := ⟨85, 86, 142, 144⟩
def rc346 : GridRectangle := ⟨86, 87, 142, 144⟩
def rc347 : GridRectangle := ⟨87, 88, 142, 144⟩
def rc348 : GridRectangle := ⟨94, 95, 142, 144⟩
def rc349 : GridRectangle := ⟨95, 96, 142, 144⟩
def rc350 : GridRectangle := ⟨96, 97, 142, 144⟩
def rc351 : GridRectangle := ⟨97, 98, 142, 144⟩
def rc352 : GridRectangle := ⟨98, 99, 142, 144⟩
def rc353 : GridRectangle := ⟨104, 105, 140, 142⟩
def rc354 : GridRectangle := ⟨105, 106, 140, 142⟩
def rc355 : GridRectangle := ⟨108, 109, 138, 140⟩
def rc356 : GridRectangle := ⟨109, 110, 138, 140⟩
def rc357 : GridRectangle := ⟨114, 115, 134, 136⟩
def rc358 : GridRectangle := ⟨118, 119, 128, 130⟩
def rc359 : GridRectangle := ⟨119, 120, 128, 130⟩
def rc360 : GridRectangle := ⟨118, 119, 130, 132⟩
def rc361 : GridRectangle := ⟨116, 117, 132, 134⟩
def rc362 : GridRectangle := ⟨112, 113, 136, 138⟩
def rc363 : GridRectangle := ⟨125, 126, 128, 130⟩
def rc364 : GridRectangle := ⟨126, 127, 130, 132⟩
def rc365 : GridRectangle := ⟨127, 128, 130, 132⟩
def rc366 : GridRectangle := ⟨127, 128, 132, 134⟩
def rc367 : GridRectangle := ⟨136, 137, 76, 78⟩
def rc368 : GridRectangle := ⟨152, 153, 84, 86⟩
def rc369 : GridRectangle := ⟨158, 159, 88, 90⟩
def rc370 : GridRectangle := ⟨160, 161, 90, 92⟩
def rc371 : GridRectangle := ⟨162, 163, 92, 94⟩
def rc372 : GridRectangle := ⟨164, 165, 94, 96⟩
def rc373 : GridRectangle := ⟨166, 167, 96, 98⟩
def rc374 : GridRectangle := ⟨168, 169, 98, 100⟩
def rc375 : GridRectangle := ⟨170, 171, 100, 102⟩
def rc376 : GridRectangle := ⟨172, 173, 102, 104⟩
def rc377 : GridRectangle := ⟨174, 175, 104, 106⟩
def rc378 : GridRectangle := ⟨176, 177, 108, 110⟩
def rc379 : GridRectangle := ⟨177, 178, 108, 110⟩
def rc380 : GridRectangle := ⟨178, 179, 110, 112⟩
def rc381 : GridRectangle := ⟨180, 181, 114, 116⟩
def rc382 : GridRectangle := ⟨182, 183, 118, 120⟩
def rc383 : GridRectangle := ⟨184, 185, 122, 124⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
def rc384 : GridRectangle := ⟨184, 185, 124, 126⟩
def rc385 : GridRectangle := ⟨184, 185, 126, 128⟩
def rc386 : GridRectangle := ⟨129, 130, 134, 136⟩
def rc387 : GridRectangle := ⟨131, 132, 136, 138⟩
def rc388 : GridRectangle := ⟨134, 135, 138, 140⟩
def rc389 : GridRectangle := ⟨135, 136, 138, 140⟩
def rc390 : GridRectangle := ⟨137, 138, 140, 142⟩
def rc391 : GridRectangle := ⟨143, 144, 142, 144⟩
def rc392 : GridRectangle := ⟨144, 145, 142, 144⟩
def rc393 : GridRectangle := ⟨145, 146, 142, 144⟩
def rc394 : GridRectangle := ⟨162, 163, 142, 144⟩
def rc395 : GridRectangle := ⟨163, 164, 142, 144⟩
def rc396 : GridRectangle := ⟨164, 165, 142, 144⟩
def rc397 : GridRectangle := ⟨170, 171, 140, 142⟩
def rc398 : GridRectangle := ⟨174, 175, 138, 140⟩
def rc399 : GridRectangle := ⟨175, 176, 138, 140⟩
def rc400 : GridRectangle := ⟨180, 181, 134, 136⟩
def rc401 : GridRectangle := ⟨181, 182, 134, 136⟩
def rc402 : GridRectangle := ⟨182, 183, 132, 134⟩
def rc403 : GridRectangle := ⟨183, 184, 132, 134⟩
def rc404 : GridRectangle := ⟨178, 179, 136, 138⟩
def rc405 : GridRectangle := ⟨179, 180, 136, 138⟩
def rc406 : GridRectangle := ⟨184, 185, 128, 130⟩
def rc407 : GridRectangle := ⟨184, 185, 130, 132⟩
def rc408 : GridRectangle := ⟨59, 60, 125, 126⟩
def rc409 : GridRectangle := ⟨60, 61, 121, 122⟩
def rc410 : GridRectangle := ⟨78, 79, 95, 96⟩
def rc411 : GridRectangle := ⟨87, 88, 87, 88⟩
def rc412 : GridRectangle := ⟨83, 84, 91, 92⟩
def rc413 : GridRectangle := ⟨80, 81, 93, 94⟩
def rc414 : GridRectangle := ⟨85, 86, 89, 90⟩
def rc415 : GridRectangle := ⟨88, 89, 87, 88⟩
def rc416 : GridRectangle := ⟨90, 91, 85, 86⟩
def rc417 : GridRectangle := ⟨93, 94, 83, 84⟩
def rc418 : GridRectangle := ⟨94, 95, 83, 84⟩
def rc419 : GridRectangle := ⟨71, 72, 103, 104⟩
def rc420 : GridRectangle := ⟨65, 66, 111, 112⟩
def rc421 : GridRectangle := ⟨66, 67, 109, 110⟩
def rc422 : GridRectangle := ⟨69, 70, 105, 106⟩
def rc423 : GridRectangle := ⟨68, 69, 107, 108⟩
def rc424 : GridRectangle := ⟨74, 75, 99, 100⟩
def rc425 : GridRectangle := ⟨73, 74, 100, 101⟩
def rc426 : GridRectangle := ⟨73, 74, 101, 102⟩
end EHP.QuarticCertificates.S2P107
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P107
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangleList : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211, rc212, rc213, rc214, rc215, rc216, rc217, rc218, rc219, rc220, rc221, rc222, rc223, rc224, rc225, rc226, rc227, rc228, rc229, rc230, rc231, rc232, rc233, rc234, rc235, rc236, rc237, rc238, rc239, rc240, rc241, rc242, rc243, rc244, rc245, rc246, rc247, rc248, rc249, rc250, rc251, rc252, rc253, rc254, rc255, rc256, rc257, rc258, rc259, rc260, rc261, rc262, rc263, rc264, rc265, rc266, rc267, rc268, rc269, rc270, rc271, rc272, rc273, rc274, rc275, rc276, rc277, rc278, rc279, rc280, rc281, rc282, rc283, rc284, rc285, rc286, rc287, rc288, rc289, rc290, rc291, rc292, rc293, rc294, rc295, rc296, rc297, rc298, rc299, rc300, rc301, rc302, rc303, rc304, rc305, rc306, rc307, rc308, rc309, rc310, rc311, rc312, rc313, rc314, rc315, rc316, rc317, rc318, rc319, rc320, rc321, rc322, rc323, rc324, rc325, rc326, rc327, rc328, rc329, rc330, rc331, rc332, rc333, rc334, rc335, rc336, rc337, rc338, rc339, rc340, rc341, rc342, rc343, rc344, rc345, rc346, rc347, rc348, rc349, rc350, rc351, rc352, rc353, rc354, rc355, rc356, rc357, rc358, rc359, rc360, rc361, rc362, rc363, rc364, rc365, rc366, rc367, rc368, rc369, rc370, rc371, rc372, rc373, rc374, rc375, rc376, rc377, rc378, rc379, rc380, rc381, rc382, rc383, rc384, rc385, rc386, rc387, rc388, rc389, rc390, rc391, rc392, rc393, rc394, rc395, rc396, rc397, rc398, rc399, rc400, rc401, rc402, rc403, rc404, rc405, rc406, rc407, rc408, rc409, rc410, rc411, rc412, rc413, rc414, rc415, rc416, rc417, rc418, rc419, rc420, rc421, rc422, rc423, rc424, rc425, rc426]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles : Finset GridRectangle := rectangleList.toFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem list_nodup : rectangleList.Nodup := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList (by decide +kernel : ∀ r ∈ rectangleList, r.valid)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList (by decide +kernel : rectangleList.Pairwise GridRectangle.separated)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), List.forall_mem_cons.mpr ⟨(by decide +kernel), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid parameterBox 60 input (by decide +kernel : quarticInputCheck parameterBox 60 input = true)
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((107 : ℝ) / 128) ((108 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 2 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 2 t‖))) *
      Δ (quarticChartValue 2 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 2 (quarticParameterCell 107) 60 t
    (quarticParameterCell_correct 107 t (by norm_num at ht ⊢; exact ht))) hζ0
end EHP.QuarticCertificates.S2P107
end

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3
  intro Δ hA hB t ht w₀ h0
  exact EHP.QuarticCertificates.S2P107.closed_parameter_bound Δ hA hB t ht w₀ h0
