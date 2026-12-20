import OMAStatements.S_mo_515286

abbrev PlaneCoord := ℝ × ℝ

private structure PrimrecWitness {A B : Type*} [Primcodable A] [Primcodable B]
    (f : A → B) : Prop where
  proof : Primrec f

namespace PrimrecWitness

private theorem comp {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : B → C} {g : A → B} (hf : PrimrecWitness f) (hg : PrimrecWitness g) :
    PrimrecWitness (fun a => f (g a)) :=
  ⟨Primrec.comp hf.proof hg.proof⟩

private theorem pair {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → B} {g : A → C} (hf : PrimrecWitness f) (hg : PrimrecWitness g) :
    PrimrecWitness (fun a => (f a,g a)) :=
  ⟨Primrec.pair hf.proof hg.proof⟩

private theorem fst {A B : Type*} [Primcodable A] [Primcodable B] :
    PrimrecWitness (@Prod.fst A B) := ⟨Primrec.fst⟩

private theorem snd {A B : Type*} [Primcodable A] [Primcodable B] :
    PrimrecWitness (@Prod.snd A B) := ⟨Primrec.snd⟩

private theorem mapList {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {l : A → List B} {f : A × B → C}
    (hl : PrimrecWitness l) (hf : PrimrecWitness f) :
    PrimrecWitness (fun a => (l a).map fun b => f (a,b)) :=
  ⟨Primrec.list_map hl.proof hf.proof.to₂⟩

end PrimrecWitness

namespace PolygonBase.Quadratic

abbrev Coefficients := ℚ × ℚ

noncomputable def value (d : ℕ) (u : Coefficients) : ℝ :=
  u.1 + u.2 * Real.sqrt d

end PolygonBase.Quadratic

section
namespace PolygonBase.Feasibility

structure Bound (K : Type*) where
  value : K
  strict : Bool

variable {K : Type*} [LinearOrder K]

def Holds (a : K) (strict : Bool) (b : K) : Prop :=
  if strict then a < b else a ≤ b

instance (a b : K) (strict : Bool) : Decidable (Holds a strict b) := by
  unfold Holds
  infer_instance

private theorem holdsLe {a b : K} {s : Bool} (h : Holds a s b) : a ≤ b := by
  cases s
  · exact h
  · exact le_of_lt h

private theorem holdsOfLt {a b : K} {s : Bool} (h : a < b) : Holds a s b := by
  cases s
  · exact h.le
  · exact h

private theorem lowerComparable (a b : Bound K) :
    (∀ x, Holds a.value a.strict x → Holds b.value b.strict x) ∨
    (∀ x, Holds b.value b.strict x → Holds a.value a.strict x) := by
  rcases lt_trichotomy a.value b.value with h | h | h
  · exact Or.inr fun _ hx => holdsOfLt (h.trans_le (holdsLe hx))
  · cases hs : a.strict
    · refine Or.inr fun x hx => ?_
      simpa [Holds, hs, h] using holdsLe hx
    · refine Or.inl fun x hx => ?_
      have hl : b.value < x := by simpa [Holds, hs, h] using hx
      exact holdsOfLt hl
  · exact Or.inl fun _ hx => holdsOfLt (h.trans_le (holdsLe hx))

private theorem strongestLower (bounds : List (Bound K)) (hne : bounds ≠ []) :
    ∃ b ∈ bounds, ∀ x, Holds b.value b.strict x ↔
      ∀ a ∈ bounds, Holds a.value a.strict x := by
  induction bounds with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    by_cases hz : bs = []
    · subst bs
      exact ⟨b, by simp, by intro x; simp⟩
    · obtain ⟨c, hc, hcs⟩ := ih hz
      rcases lowerComparable b c with h | h
      · refine ⟨b, by simp, fun x => ?_⟩
        rw [List.forall_mem_cons, ← hcs x]
        exact ⟨fun hx => ⟨hx, h x hx⟩, And.left⟩
      · refine ⟨c, List.mem_cons_of_mem _ hc, fun x => ?_⟩
        rw [List.forall_mem_cons, ← hcs x]
        exact ⟨fun hx => ⟨h x hx, hx⟩, And.right⟩

private theorem strongestUpper (bounds : List (Bound K)) (hne : bounds ≠ []) :
    ∃ b ∈ bounds, ∀ x, Holds x b.strict b.value ↔
      ∀ a ∈ bounds, Holds x a.strict a.value :=
  strongestLower (K := Kᵒᵈ) bounds hne

private theorem betweenHolds [DenselyOrdered K] (a b : K) (s t : Bool) :
    (∃ x, Holds a s x ∧ Holds x t b) ↔ Holds a (s || t) b := by
  constructor
  · rintro ⟨x, hl, hu⟩
    cases s <;> cases t <;> simp [Holds] at hl hu ⊢
    · exact hl.trans hu
    · exact lt_of_le_of_lt hl hu
    · exact lt_of_lt_of_le hl hu
    · exact hl.trans hu
  · intro h
    by_cases hs : s || t
    · have hab : a < b := by simpa [Holds, hs] using h
      obtain ⟨x, hax, hxb⟩ := exists_between hab
      exact ⟨x, holdsOfLt hax, holdsOfLt hxb⟩
    · have hflags : s = false ∧ t = false := by
        cases s <;> cases t <;> simp_all
      obtain ⟨rfl, rfl⟩ := hflags
      exact ⟨a, le_rfl, h⟩

namespace Bound

def compatible (lower upper : Bound K) : Prop :=
  Holds lower.value (lower.strict || upper.strict) upper.value

end Bound

theorem feasible_iff_pairs [DenselyOrdered K] [NoMinOrder K] [NoMaxOrder K] [Nonempty K]
    (lowers uppers : List (Bound K)) :
    (∃ x, (∀ l ∈ lowers, Holds l.value l.strict x) ∧
          (∀ u ∈ uppers, Holds x u.strict u.value)) ↔
      ∀ l ∈ lowers, ∀ u ∈ uppers, l.compatible u := by
  constructor
  · rintro ⟨x, hl, hu⟩ l hlm u hum
    exact (betweenHolds l.value u.value l.strict u.strict).mp ⟨x, hl l hlm, hu u hum⟩
  · intro h
    by_cases hl : lowers = []
    · subst lowers
      by_cases hu : uppers = []
      · subst uppers
        obtain ⟨x⟩ := ‹Nonempty K›
        exact ⟨x, by simp, by simp⟩
      · obtain ⟨u, _, hus⟩ := strongestUpper uppers hu
        obtain ⟨x, hxu⟩ := exists_lt u.value
        exact ⟨x, by simp, (hus x).mp (holdsOfLt hxu)⟩
    · obtain ⟨l, hlm, hls⟩ := strongestLower lowers hl
      by_cases hu : uppers = []
      · subst uppers
        obtain ⟨x, hlx⟩ := exists_gt l.value
        exact ⟨x, (hls x).mp (holdsOfLt hlx), by simp⟩
      · obtain ⟨u, hum, hus⟩ := strongestUpper uppers hu
        obtain ⟨x, hlx, hxu⟩ := (betweenHolds l.value u.value l.strict u.strict).mpr
          (h l hlm u hum)
        exact ⟨x, (hls x).mp hlx, (hus x).mp hxu⟩

end PolygonBase.Feasibility
end

section
namespace PolygonBase.Feasibility

structure Inequality (K : Type*) where
  ax : K
  ay : K
  rhs : K
  strict : Bool

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Inequality

def holds (r : Inequality K) (x y : K) : Prop :=
  Holds (r.ax*x+r.ay*y) r.strict r.rhs

instance holdsDecidable (r : Inequality K) (x y : K) : Decidable (r.holds x y) :=
  inferInstanceAs (Decidable (Holds (r.ax*x+r.ay*y) r.strict r.rhs))

def bound (r : Inequality K) (x : K) : Bound K :=
  ⟨(r.rhs-r.ax*x)/r.ay, r.strict⟩

theorem holds_iff_lower (r : Inequality K) (x y : K) (h : r.ay < 0) :
    r.holds x y ↔ Holds (r.bound x).value r.strict y := by
  cases hs : r.strict
  · simp only [holds,bound,Holds,hs, Bool.false_eq_true, if_false]
    rw [div_le_iff_of_neg h]
    constructor <;> intro hc <;> nlinarith only [hc]
  · simp only [holds,bound,Holds,hs, if_true]
    rw [div_lt_iff_of_neg h]
    constructor <;> intro hc <;> nlinarith only [hc]

theorem holds_iff_upper (r : Inequality K) (x y : K) (h : 0 < r.ay) :
    r.holds x y ↔ Holds y r.strict (r.bound x).value := by
  cases hs : r.strict
  · simp only [holds,bound,Holds,hs, Bool.false_eq_true, if_false]
    rw [le_div_iff₀ h]
    constructor <;> intro hc <;> nlinarith only [hc]
  · simp only [holds,bound,Holds,hs, if_true]
    rw [lt_div_iff₀ h]
    constructor <;> intro hc <;> nlinarith only [hc]

def combine (l u : Inequality K) : Inequality K :=
  ⟨u.ay*l.ax-l.ay*u.ax,0,u.ay*l.rhs-l.ay*u.rhs,l.strict || u.strict⟩

theorem combine_correct (l u : Inequality K) (x : K) (hl : l.ay < 0) (hu : 0 < u.ay) :
    (combine l u).holds x 0 ↔ (l.bound x).compatible (u.bound x) := by
  have hneg : 0 < -l.ay := neg_pos.mpr hl
  have hrewrite : (l.rhs-l.ax*x)/l.ay = (l.ax*x-l.rhs)/(-l.ay) := by
    rw [show l.ax*x-l.rhs = -(l.rhs-l.ax*x) by ring, neg_div_neg_eq]
  unfold holds combine Bound.compatible bound Holds
  simp only [mul_zero,add_zero]
  rw [hrewrite]
  split
  · rw [div_lt_div_iff₀ hneg hu]
    constructor <;> intro h <;> nlinarith only [h]
  · rw [div_le_div_iff₀ hneg hu]
    constructor <;> intro h <;> nlinarith only [h]

end Inequality

end PolygonBase.Feasibility
end

namespace PolygonBase.RationalCode

abbrev Code := ℕ × ℕ × ℕ

def denominator (x : Code) : ℕ := x.2.2 + 1

def value (x : Code) : ℚ := ((x.1 : ℚ) - x.2.1) / denominator x

private theorem denominator_pos (x : Code) : 0 < (denominator x : ℚ) := by
  unfold denominator
  positivity

def add (x y : Code) : Code :=
  (x.1*denominator y+y.1*denominator x,
   x.2.1*denominator y+y.2.1*denominator x,
   denominator x * denominator y - 1)

def multiply (x y : Code) : Code :=
  (x.1*y.1+x.2.1*y.2.1, x.1*y.2.1+x.2.1*y.1,
   denominator x * denominator y - 1)

def negate (x : Code) : Code := (x.2.1,x.1,x.2.2)

def compareLE (x y : Code) : Prop :=
  x.1*denominator y+y.2.1*denominator x ≤ y.1*denominator x+x.2.1*denominator y

instance (x y : Code) : Decidable (compareLE x y) :=
  inferInstanceAs (Decidable (_ ≤ _))

private theorem denominator_product (x y : Code) :
    denominator x * denominator y - 1 + 1 = denominator x * denominator y :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem add_correct (x y : Code) : value (add x y) = value x + value y := by
  have hd : denominator (add x y) = denominator x * denominator y := by
    exact denominator_product x y
  simp only [value]
  rw [hd]
  simp only [add,Nat.cast_add,Nat.cast_mul]
  field_simp [(denominator_pos x).ne', (denominator_pos y).ne']
  ring

theorem multiply_correct (x y : Code) : value (multiply x y) = value x * value y := by
  have hd : denominator (multiply x y) = denominator x * denominator y := by
    exact denominator_product x y
  simp only [value]
  rw [hd]
  simp only [multiply,Nat.cast_add,Nat.cast_mul]
  field_simp [(denominator_pos x).ne', (denominator_pos y).ne']
  ring

theorem negate_correct (x : Code) : value (negate x) = -value x := by
  unfold negate value denominator
  ring

theorem compareLE_correct (x y : Code) : compareLE x y ↔ value x ≤ value y := by
  unfold compareLE value
  rw [div_le_div_iff₀ (denominator_pos x) (denominator_pos y)]
  have hcast : (x.1*denominator y+y.2.1*denominator x ≤ y.1*denominator x+x.2.1*denominator y) ↔
      (x.1 : ℚ)*denominator y+y.2.1*denominator x ≤ y.1*denominator x+x.2.1*denominator y := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor <;> intro h <;> linarith

private theorem prec_denominator : Primrec denominator :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

open Primrec in
theorem add_primrec : Primrec₂ add := by
  have dx : Primrec (fun pair : Code × Code => denominator pair.1) := prec_denominator.comp fst
  have dy : Primrec (fun pair : Code × Code => denominator pair.2) := prec_denominator.comp snd
  change Primrec fun pair : Code × Code => add pair.1 pair.2
  exact pair (nat_add.comp (nat_mul.comp (fst.comp fst) dy) (nat_mul.comp (fst.comp snd) dx))
    (pair (nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) dy)
      (nat_mul.comp (fst.comp (snd.comp snd)) dx))
      (nat_sub.comp (nat_mul.comp dx dy) (const 1)))

open Primrec in
theorem multiply_primrec : Primrec₂ multiply := by
  have dx : Primrec (fun pair : Code × Code => denominator pair.1) := prec_denominator.comp fst
  have dy : Primrec (fun pair : Code × Code => denominator pair.2) := prec_denominator.comp snd
  have xp : Primrec (fun pair : Code × Code => pair.1.1) := fst.comp fst
  have yp : Primrec (fun pair : Code × Code => pair.2.1) := fst.comp snd
  have xn : Primrec (fun pair : Code × Code => pair.1.2.1) := fst.comp (snd.comp fst)
  have yn : Primrec (fun pair : Code × Code => pair.2.2.1) := fst.comp (snd.comp snd)
  change Primrec fun pair : Code × Code => multiply pair.1 pair.2
  exact pair (nat_add.comp (nat_mul.comp xp yp) (nat_mul.comp xn yn))
    (pair (nat_add.comp (nat_mul.comp xp yn) (nat_mul.comp xn yp))
      (nat_sub.comp (nat_mul.comp dx dy) (const 1)))

open Primrec in
theorem compareLE_primrec : PrimrecRel compareLE := by
  have dx : Primrec (fun pair : Code × Code => denominator pair.1) := prec_denominator.comp fst
  have dy : Primrec (fun pair : Code × Code => denominator pair.2) := prec_denominator.comp snd
  change PrimrecPred fun pair : Code × Code => compareLE pair.1 pair.2
  exact nat_le.comp
    (nat_add.comp (nat_mul.comp (fst.comp fst) dy) (nat_mul.comp (fst.comp (snd.comp snd)) dx))
    (nat_add.comp (nat_mul.comp (fst.comp snd) dx) (nat_mul.comp (fst.comp (snd.comp fst)) dy))

open Primrec in
theorem negate_primrec : Primrec negate := pair (fst.comp snd) (pair fst (snd.comp snd))

end PolygonBase.RationalCode

namespace PolygonBase.EffectivePlane

open Feasibility

variable {C K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Model (C K : Type*) [Field K] [LinearOrder K] where
  value : C → K
  zero : C
  add : C → C → C
  mul : C → C → C
  neg : C → C
  le : C → C → Bool
  zero_correct : value zero = 0
  add_correct : ∀ a b, value (add a b) = value a + value b
  mul_correct : ∀ a b, value (mul a b) = value a * value b
  neg_correct : ∀ a, value (neg a) = -value a
  le_correct : ∀ a b, le a b = true ↔ value a ≤ value b

abbrev Row (C : Type*) := C × C × C × Bool

variable (m : Model C K)

def decode (r : Row C) : Inequality K :=
  ⟨m.value r.1,m.value r.2.1,m.value r.2.2.1,r.2.2.2⟩

def swap (r : Row C) : Row C := (r.2.1,r.1,r.2.2)

def combine (l u : Row C) : Row C :=
  let diff := fun a b => m.add (m.mul u.2.1 a) (m.neg (m.mul l.2.1 b))
  (diff l.1 u.1,m.zero,diff l.2.2.1 u.2.2.1,l.2.2.2 || u.2.2.2)

def zeroY (r : Row C) : Bool :=
  m.le m.zero r.2.1 && m.le r.2.1 m.zero

def negativeY (r : Row C) : Bool := !(m.le m.zero r.2.1)

def positiveY (r : Row C) : Bool := !(m.le r.2.1 m.zero)

def eliminate (rows : List (Row C)) : List (Row C) :=
  rows.filter (zeroY m) ++ (rows.filter (negativeY m)).flatMap
    fun l => (rows.filter (positiveY m)).map (combine m l)

def constantHolds (r : Row C) : Bool :=
  if r.2.2.2 then !(m.le r.2.2.1 m.zero) else m.le m.zero r.2.2.1

def check (rows : List (Row C)) : Bool :=
  (eliminate m ((eliminate m rows).map swap)).all (constantHolds m)

omit [IsStrictOrderedRing K] in
private theorem combine_correct (l u : Row C) :
    decode m (combine m l u) = (decode m l).combine (decode m u) := by
  simp only [decode,combine,Inequality.combine,m.zero_correct,m.add_correct,
    m.neg_correct,m.mul_correct,sub_eq_add_neg]

omit [IsStrictOrderedRing K] in
private theorem zeroY_value (r : Row C) : zeroY m r = true ↔ (decode m r).ay = 0 := by
  simp only [zeroY, Bool.and_eq_true, m.le_correct, m.zero_correct, decode]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by simp [h]⟩

omit [IsStrictOrderedRing K] in
private theorem negativeY_value (r : Row C) : negativeY m r = true ↔ (decode m r).ay < 0 := by
  simp [negativeY, Bool.eq_false_iff, m.le_correct, m.zero_correct, decode]

omit [IsStrictOrderedRing K] in
private theorem positiveY_value (r : Row C) : positiveY m r = true ↔ 0 < (decode m r).ay := by
  simp [positiveY, Bool.eq_false_iff, m.le_correct, m.zero_correct, decode]

private theorem eliminate_exists (rows : List (Row C)) (x : K) :
    (∀ r ∈ eliminate m rows, (decode m r).holds x 0) ↔ ∃ y, ∀ r ∈ rows, (decode m r).holds x y := by
  let neg := rows.filter (negativeY m)
  let pos := rows.filter (positiveY m)
  let bound (r : Row C) := (decode m r).bound x
  have lower (r : Row C) : r ∈ neg ↔ r ∈ rows ∧ (decode m r).ay < 0 := by
    simp [neg, List.mem_filter, negativeY_value]
  have upper (r : Row C) : r ∈ pos ↔ r ∈ rows ∧ 0 < (decode m r).ay := by
    simp [pos, List.mem_filter, positiveY_value]
  have zero (r : Row C) (y : K) (h : (decode m r).ay = 0) :
      (decode m r).holds x 0 ↔ (decode m r).holds x y := by
    simp [Inequality.holds, h]
  have pair (l u : Row C) (hl : l ∈ neg) (hu : u ∈ pos) :
      (decode m (combine m l u)).holds x 0 ↔ (bound l).compatible (bound u) := by
    rw [combine_correct]
    exact Inequality.combine_correct _ _ x ((lower l).mp hl).2 ((upper u).mp hu).2
  have bounds y :
      (∀ r ∈ rows, (decode m r).holds x y) ↔
      (∀ r ∈ rows, (decode m r).ay = 0 → (decode m r).holds x 0) ∧
      (∀ l ∈ neg, Holds (bound l).value (bound l).strict y) ∧
      (∀ u ∈ pos, Holds y (bound u).strict (bound u).value) := by
    constructor
    · intro h
      refine ⟨fun r hr h0 => (zero r y h0).mpr (h r hr), ?_, ?_⟩
      · intro l hl
        obtain ⟨hr, hs⟩ := (lower l).mp hl
        exact ((decode m l).holds_iff_lower x y hs).mp (h l hr)
      · intro u hu
        obtain ⟨hr, hs⟩ := (upper u).mp hu
        exact ((decode m u).holds_iff_upper x y hs).mp (h u hr)
    · rintro ⟨h0, hl, hu⟩ r hr
      rcases lt_trichotomy (decode m r).ay 0 with hn | hz | hp
      · exact ((decode m r).holds_iff_lower x y hn).mpr (hl r ((lower r).mpr ⟨hr, hn⟩))
      · exact (zero r y hz).mp (h0 r hr hz)
      · exact ((decode m r).holds_iff_upper x y hp).mpr (hu r ((upper r).mpr ⟨hr, hp⟩))
  simp only [bounds, exists_and_left]
  change (∀ r ∈ rows.filter (zeroY m) ++ neg.flatMap (fun l => pos.map (combine m l)),
    (decode m r).holds x 0) ↔ _
  simp only [List.forall_mem_append, List.forall_mem_filter, zeroY_value,
    List.forall_mem_flatMap, List.forall_mem_map]
  have test := feasible_iff_pairs (neg.map bound) (pos.map bound)
  simp only [List.forall_mem_map] at test
  refine and_congr Iff.rfl (Iff.trans ?_ test.symm)
  exact ⟨fun h l hl u hu => (pair l u hl hu).mp (h l hl u hu),
    fun h l hl u hu => (pair l u hl hu).mpr (h l hl u hu)⟩

omit [IsStrictOrderedRing K] in
private theorem constantHolds_correct (r : Row C) :
    constantHolds m r = true ↔ (decode m r).holds 0 0 := by
  by_cases h : r.2.2.2
  · simp [constantHolds,h,Bool.eq_false_iff,m.le_correct,m.zero_correct,
      decode,Inequality.holds,Holds]
  · simp [constantHolds,h,m.le_correct,m.zero_correct,decode,Inequality.holds,Holds]

omit [IsStrictOrderedRing K] in
private theorem swap_holds (r : Row C) (x y : K) :
    (decode m (swap r)).holds x y ↔ (decode m r).holds y x := by
  simp only [swap, decode, Inequality.holds]
  rw [add_comm]

theorem check_correct (rows : List (Row C)) :
    check m rows = true ↔ ∃ x y : K, ∀ r ∈ rows, (decode m r).holds x y := by
  simp only [check, List.all_eq_true, constantHolds_correct, eliminate_exists,
    List.forall_mem_map, swap_holds]

end PolygonBase.EffectivePlane

namespace PolygonBase.QuadraticCode

open EffectivePlane

abbrev Coefficients := RationalCode.Code × RationalCode.Code

def ratPair (u : Coefficients) : Quadratic.Coefficients :=
  (RationalCode.value u.1,RationalCode.value u.2)

noncomputable def value (d : ℕ) (u : Coefficients) : ℝ := Quadratic.value d (ratPair u)

def zeroRat : RationalCode.Code := (0,0,0)

def natRat (d : ℕ) : RationalCode.Code := (d,0,0)

theorem natRat_correct (d : ℕ) : RationalCode.value (natRat d) = d := by
  simp [natRat,RationalCode.value,RationalCode.denominator]

def add (u v : Coefficients) : Coefficients :=
  (RationalCode.add u.1 v.1,RationalCode.add u.2 v.2)

def negate (u : Coefficients) : Coefficients :=
  (RationalCode.negate u.1,RationalCode.negate u.2)

def multiply (d : ℕ) (u v : Coefficients) : Coefficients :=
  let mul := RationalCode.multiply
  (RationalCode.add (mul u.1 v.1) (mul (mul (natRat d) u.2) v.2),
   RationalCode.add (mul u.1 v.2) (mul u.2 v.1))

def nonnegative (d : ℕ) (u : Coefficients) : Bool :=
  let a2 := RationalCode.multiply u.1 u.1
  let db2 := RationalCode.multiply (natRat d) (RationalCode.multiply u.2 u.2)
  if RationalCode.compareLE zeroRat u.2 then
    if RationalCode.compareLE zeroRat u.1 then true else decide (RationalCode.compareLE a2 db2)
  else
    if RationalCode.compareLE zeroRat u.1 then decide (RationalCode.compareLE db2 a2) else false

def le (d : ℕ) (u v : Coefficients) : Bool := nonnegative d (add v (negate u))

theorem value_add (d : ℕ) (u v : Coefficients) :
    value d (add u v) = value d u + value d v := by
  simp only [value,Quadratic.value,ratPair,add,RationalCode.add_correct,Rat.cast_add]
  ring

theorem value_negate (d : ℕ) (u : Coefficients) :
    value d (negate u) = -value d u := by
  simp only [value,Quadratic.value,ratPair,negate,RationalCode.negate_correct,Rat.cast_neg]
  ring

theorem value_multiply (d : ℕ) (u v : Coefficients) :
    value d (multiply d u v) = value d u * value d v := by
  simp only [value, Quadratic.value, ratPair, multiply, RationalCode.add_correct,
    RationalCode.multiply_correct, natRat_correct, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  linear_combination -((RationalCode.value u.2 : ℝ) * (RationalCode.value v.2 : ℝ)) *
    Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)

theorem nonnegative_correct (d : ℕ) (u : Coefficients) :
    nonnegative d u = true ↔ 0 ≤ value d u := by
  let a : ℝ := RationalCode.value u.1
  let b : ℝ := RationalCode.value u.2
  have root : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have square : (b * Real.sqrt d)^2 = (d : ℝ)*b^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  have order (q r : ℚ) : q ≤ r ↔ (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast Iff.rfl
  have z : RationalCode.value zeroRat = 0 := natRat_correct 0
  simp only [nonnegative, RationalCode.compareLE_correct, RationalCode.multiply_correct,
    order, natRat_correct, z, Rat.cast_zero, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, ← pow_two]
  change (if 0 ≤ b then if 0 ≤ a then true else decide (a^2 ≤ (d : ℝ)*b^2)
    else if 0 ≤ a then decide ((d : ℝ)*b^2 ≤ a^2) else false) = true ↔
      0 ≤ a+b*Real.sqrt d
  split
  next hb =>
    have hs := mul_nonneg hb root
    split
    next ha => simp [add_nonneg ha hs]
    next ha =>
      rw [decide_eq_true_eq, ← square, ← neg_sq a, sq_le_sq₀ (by linarith) hs]
      constructor <;> intro e <;> linarith
  next hb =>
    have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) root
    split
    next ha =>
      rw [decide_eq_true_eq, ← square, ← neg_sq (b*Real.sqrt d), sq_le_sq₀ (neg_nonneg.mpr hs) ha]
      constructor <;> intro e <;> linarith
    next ha => simp [not_le.mpr (add_neg_of_neg_of_nonpos (lt_of_not_ge ha) hs)]

noncomputable def model (d : ℕ) : Model Coefficients ℝ :=
  ⟨value d,(zeroRat,zeroRat),add,multiply d,negate,le d,
    by simp [value,Quadratic.value,ratPair,show zeroRat = natRat 0 by rfl,natRat_correct],
    value_add d,value_multiply d,value_negate d,
    fun u v => by rw [le,nonnegative_correct,value_add,value_negate,← sub_eq_add_neg,sub_nonneg]⟩

open Primrec

end PolygonBase.QuadraticCode

namespace Polygon.CodedMotion

open PolygonBase PolygonBase.EffectivePlane PolygonBase.QuadraticCode Primrec

abbrev Form := Coefficients × Coefficients × Coefficients
abbrev Motion := Form × Form

def dot (d : ℕ) (u v : Coefficients × Coefficients) : Coefficients :=
  add (multiply d u.1 v.1) (multiply d u.2 v.2)

def substitute (d : ℕ) (f : Form) (g : Motion) : Form :=
  let weights := (f.1,f.2.1)
  (dot d weights (g.1.1,g.2.1), dot d weights (g.1.2.1,g.2.2.1),
    add (dot d weights (g.1.2.2,g.2.2.2)) f.2.2)

def composeMotion (d : ℕ) (f g : Motion) : Motion :=
  (substitute d f.1 g,substitute d f.2 g)

def transposeInverse (d : ℕ) (g : Motion) : Motion :=
  let first := (g.1.1,g.2.1)
  let second := (g.1.2.1,g.2.2.1)
  let offset := (g.1.2.2,g.2.2.2)
  ((first.1,first.2,negate (dot d first offset)),
   (second.1,second.2,negate (dot d second offset)))

def zeroCoeff : Coefficients := (zeroRat,zeroRat)
def oneCoeff : Coefficients := (natRat 1,zeroRat)

def identityMotion : Motion :=
  ((oneCoeff,zeroCoeff,zeroCoeff),(zeroCoeff,oneCoeff,zeroCoeff))

def iterateMotion (d : ℕ) (f : Motion) : ℕ → Motion
  | 0 => identityMotion
  | n+1 => composeMotion d f (iterateMotion d f n)

def pullbackRow (d : ℕ) (g : Motion) (r : Row Coefficients) : Row Coefficients :=
  let f := substitute d (r.1,r.2.1,zeroCoeff) g
  (f.1,f.2.1,add r.2.2.1 (negate f.2.2),r.2.2.2)

def pullbackRows (d : ℕ) (g : Motion) (rows : List (Row Coefficients)) :
    List (Row Coefficients) :=
  rows.map (pullbackRow d g)

noncomputable def evalForm (d : ℕ) (f : Form) (z : PlaneCoord) : ℝ :=
  value d f.1 * z.1 + value d f.2.1 * z.2 + value d f.2.2

noncomputable def evalMotion (d : ℕ) (g : Motion) (z : PlaneCoord) : PlaneCoord :=
  (evalForm d g.1 z,evalForm d g.2 z)

private theorem value_zeroCoeff (d : ℕ) : value d zeroCoeff = 0 :=
  (model d).zero_correct

private theorem value_oneCoeff (d : ℕ) : value d oneCoeff = 1 := by
  simp [oneCoeff,value,Quadratic.value,ratPair,show zeroRat = natRat 0 by rfl,natRat_correct]

theorem substitute_correct (d : ℕ) (f : Form) (g : Motion) (z : PlaneCoord) :
    evalForm d (substitute d f g) z = evalForm d f (evalMotion d g z) := by
  simp only [evalForm,evalMotion,substitute,dot,value_add,value_multiply]
  ring

theorem composeMotion_correct (d : ℕ) (f g : Motion) (z : PlaneCoord) :
    evalMotion d (composeMotion d f g) z = evalMotion d f (evalMotion d g z) := by
  simp only [evalMotion,composeMotion,substitute_correct]

theorem transposeInverse_correct (d : ℕ) (g : Motion)
    (hxx : value d g.1.1 ^ 2 + value d g.1.2.1 ^ 2 = 1)
    (hyy : value d g.2.1 ^ 2 + value d g.2.2.1 ^ 2 = 1)
    (hxy : value d g.1.1 * value d g.2.1 + value d g.1.2.1 * value d g.2.2.1 = 0)
    (z : PlaneCoord) :
    evalMotion d g (evalMotion d (transposeInverse d g) z) = z := by
  rcases z with ⟨x,y⟩
  apply Prod.ext <;> simp only [evalMotion,evalForm,transposeInverse,dot,value_add,value_negate,value_multiply]
  · linear_combination (x-value d g.1.2.2)*hxx + (y-value d g.2.2.2)*hxy
  · linear_combination (x-value d g.1.2.2)*hxy + (y-value d g.2.2.2)*hyy

theorem iterateMotion_correct (d : ℕ) (g : Motion) (n : ℕ) (z : PlaneCoord) :
    evalMotion d (iterateMotion d g n) z = (evalMotion d g)^[n] z := by
  induction n with
  | zero =>
    simp [iterateMotion,identityMotion,evalMotion,evalForm,value_zeroCoeff,value_oneCoeff]
  | succ n ih =>
    rw [iterateMotion,composeMotion_correct,ih,Function.iterate_succ_apply']

set_option synthInstance.maxSize 512 in
private theorem codeAddPrimrec : Primrec₂ add :=
  pair (RationalCode.add_primrec.comp (fst.comp fst) (fst.comp snd))
    (RationalCode.add_primrec.comp (snd.comp fst) (snd.comp snd))

set_option synthInstance.maxSize 512 in
private theorem codeNegatePrimrec : Primrec negate :=
  pair (RationalCode.negate_primrec.comp fst) (RationalCode.negate_primrec.comp snd)

set_option synthInstance.maxSize 512 in
private theorem codeMultiplyPrimrec : Primrec (fun z : ℕ × Coefficients × Coefficients =>
    multiply z.1 z.2.1 z.2.2) := by
  let pm := RationalCode.multiply_primrec
  let pa := RationalCode.add_primrec
  have nd : Primrec natRat := pair Primrec.id (const (0,0))
  have a : Primrec (fun z : ℕ × Coefficients × Coefficients => z.2.1.1) := fst.comp (fst.comp snd)
  have b : Primrec (fun z : ℕ × Coefficients × Coefficients => z.2.1.2) := snd.comp (fst.comp snd)
  have c : Primrec (fun z : ℕ × Coefficients × Coefficients => z.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun z : ℕ × Coefficients × Coefficients => z.2.2.2) := snd.comp (snd.comp snd)
  exact pair (pa.comp (pm.comp a c) (pm.comp (pm.comp (nd.comp fst) b) e))
    (pa.comp (pm.comp a e) (pm.comp b c))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem dotPrimrec : Primrec
    (fun z : ℕ × (Coefficients × Coefficients) × (Coefficients × Coefficients) =>
      dot z.1 z.2.1 z.2.2) := by
  unfold dot
  with_reducible
    exact codeAddPrimrec.comp
      (codeMultiplyPrimrec.comp (pair fst (pair (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd)))))
      (codeMultiplyPrimrec.comp (pair fst (pair (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd)))))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem primrec_dot {T : Type*} [Primcodable T]
    {d : T → ℕ} {u v : T → Coefficients × Coefficients} (hd : Primrec d)
    (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun z => dot (d z) (u z) (v z)) := by
  have bundle : Primrec (fun z : T => (d z,u z,v z)) :=
    Primrec.pair hd (Primrec.pair hu hv)
  exact (Primrec.comp dotPrimrec bundle).of_eq fun _ => rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem substitutePrimrec :
    Primrec (fun z : ℕ × Form × Motion => substitute z.1 z.2.1 z.2.2) := by
  let T := ℕ × Form × Motion
  have d : Primrec (fun z : T => z.1) := fst
  have f : Primrec (fun z : T => z.2.1) := fst.comp snd
  have a : Primrec (fun z : T => z.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun z : T => z.2.2.2) := snd.comp (snd.comp snd)
  have weights : Primrec (fun z : T => (z.2.1.1,z.2.1.2.1)) :=
    pair (fst.comp f) (fst.comp (snd.comp f))
  have first : Primrec (fun z : T => (z.2.2.1.1,z.2.2.2.1)) :=
    pair (fst.comp a) (fst.comp b)
  have second : Primrec (fun z : T => (z.2.2.1.2.1,z.2.2.2.2.1)) :=
    pair (fst.comp (snd.comp a)) (fst.comp (snd.comp b))
  have offset : Primrec (fun z : T => (z.2.2.1.2.2,z.2.2.2.2.2)) :=
    pair (snd.comp (snd.comp a)) (snd.comp (snd.comp b))
  have fOffset := snd.comp (snd.comp f)
  have offsetSum := codeAddPrimrec.comp (primrec_dot d weights offset) fOffset
  exact pair (primrec_dot d weights first) (pair (primrec_dot d weights second) offsetSum)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem composeMotion_primrec :
    Primrec (fun z : ℕ × Motion × Motion => composeMotion z.1 z.2.1 z.2.2) := by
  let T := ℕ × Motion × Motion
  have d : Primrec (fun z : T => z.1) := fst
  have f : Primrec (fun z : T => z.2.1) := fst.comp snd
  have g : Primrec (fun z : T => z.2.2) := snd.comp snd
  have s (row : T → Form) (hr : Primrec row) :
      Primrec (fun z : T => substitute z.1 (row z) z.2.2) := by
    have bundle : Primrec (fun z : T => (z.1,row z,z.2.2)) :=
      Primrec.pair d (Primrec.pair hr g)
    exact (Primrec.comp substitutePrimrec bundle).of_eq fun _ => rfl
  exact (Primrec.pair
    (s (fun z => z.2.1.1) (Primrec.comp Primrec.fst f))
    (s (fun z => z.2.1.2) (Primrec.comp Primrec.snd f))).of_eq fun _ => rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem transposeInverse_primrec : Primrec₂ transposeInverse := by
  let T := ℕ × Motion
  have d : Primrec (fun z : T => z.1) := fst
  have row₁ : Primrec (fun z : T => z.2.1) := fst.comp snd
  have row₂ : Primrec (fun z : T => z.2.2) := snd.comp snd
  have off : Primrec (fun z : T => (z.2.1.2.2,z.2.2.2.2)) :=
    pair (snd.comp (snd.comp row₁)) (snd.comp (snd.comp row₂))
  have first : Primrec (fun z : T => (z.2.1.1,z.2.2.1)) :=
    pair (fst.comp row₁) (fst.comp row₂)
  have second : Primrec (fun z : T => (z.2.1.2.1,z.2.2.2.1)) :=
    pair (fst.comp (snd.comp row₁)) (fst.comp (snd.comp row₂))
  have mk {f : T → Coefficients × Coefficients} (hf : Primrec f) :
      Primrec (fun z : T => ((f z).1,(f z).2,negate (dot z.1 (f z) (z.2.1.2.2,z.2.2.2.2)))) :=
    pair (fst.comp hf) (pair (snd.comp hf) (codeNegatePrimrec.comp (primrec_dot d hf off)))
  exact pair (mk first) (mk second)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem iterateMotion_primrec :
    Primrec (fun z : ℕ × Motion × ℕ => iterateMotion z.1 z.2.1 z.2.2) := by
  have step :
      Primrec₂ (fun (g : ℕ × Motion) (p : ℕ × Motion) => composeMotion g.1 g.2 p.2) :=
    (composeMotion_primrec.comp (pair (fst.comp fst) (pair (snd.comp fst) (snd.comp snd)))).to₂
  have h := (Primrec.nat_rec (const identityMotion) step).comp
    (pair (fst : Primrec (fun z : ℕ × Motion × ℕ => z.1)) (fst.comp snd)) (snd.comp snd)
  refine h.of_eq ?_
  rintro ⟨d,g,n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (composeMotion d g) ih

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem pullbackRow_primrec :
    Primrec (fun z : ℕ × Motion × Row Coefficients => pullbackRow z.1 z.2.1 z.2.2) := by
  have row : Primrec (fun z : ℕ × Motion × Row Coefficients => z.2.2) := snd.comp snd
  have tr := substitutePrimrec.comp
    (pair fst (pair (pair (fst.comp row) (pair (fst.comp (snd.comp row)) (const zeroCoeff)))
      (fst.comp snd)))
  exact pair (fst.comp tr) (pair (fst.comp (snd.comp tr))
    (pair (codeAddPrimrec.comp (fst.comp (snd.comp (snd.comp row)))
      (codeNegatePrimrec.comp (snd.comp (snd.comp tr)))) (snd.comp (snd.comp (snd.comp row)))))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem pullbackRows_primrec :
    Primrec (fun z : ℕ × Motion × List (Row Coefficients) => pullbackRows z.1 z.2.1 z.2.2) :=
  list_map (snd.comp snd)
    ((pullbackRow_primrec.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))).to₂)

end Polygon.CodedMotion

namespace Polygon
open Primrec

structure RunAt (occupied : ℤ → Bool) (current : ℤ) where
  left : ℤ
  right : ℤ
  before : left ≤ current
  after : current ≤ right
  priorGap : occupied (left-1) = false
  laterGap : occupied (right+1) = false
  filled : ∀ j, left ≤ j → j ≤ right → occupied j = true

theorem RunAt.same_ends {p : ℤ → Bool} {i : ℤ} (a b : RunAt p i) :
    a.left = b.left ∧ a.right = b.right := by
  have left_le (x y : RunAt p i) : x.left ≤ y.left := by
    by_contra h
    have filled := y.filled (x.left-1) (by omega) (by have := x.before; have := y.after; omega)
    rw [x.priorGap] at filled
    contradiction
  have right_le (x y : RunAt p i) : x.right ≤ y.right := by
    by_contra h
    have filled := x.filled (y.right+1) (by have := x.before; have := y.after; omega) (by omega)
    rw [y.laterGap] at filled
    contradiction
  exact ⟨le_antisymm (left_le a b) (left_le b a), le_antisymm (right_le a b) (right_le b a)⟩

def RunAt.recenter {p : ℤ → Bool} {i j : ℤ} (run : RunAt p i)
    (lo : run.left ≤ j) (hi : j ≤ run.right) : RunAt p j :=
  ⟨run.left,run.right,lo,hi,run.priorGap,run.laterGap,run.filled⟩

theorem RunAt.even_color_has_odd_successor {p : ℤ → Bool} {i : ℤ} (run : RunAt p i)
    (evenSize : (run.right-run.left+1)%2 = 0) (evenColor : (i-run.left)%2 = 0) :
    ∃ next : RunAt p (i+1), next.left = run.left ∧ next.right = run.right ∧
      (i+1-next.left)%2 = 1 := by
  have hi : i+1 ≤ run.right := by have := run.after; omega
  refine ⟨run.recenter (by have := run.before; omega) hi,rfl,rfl,?_⟩
  change (i+1-run.left)%2 = 1
  omega

theorem RunAt.odd_color_has_even_predecessor {p : ℤ → Bool} {i : ℤ} (run : RunAt p i)
    (oddColor : (i-run.left)%2 = 1) :
    ∃ prev : RunAt p (i-1), prev.left = run.left ∧ prev.right = run.right ∧
      (i-1-prev.left)%2 = 0 := by
  have hl : run.left ≤ i-1 := by have := run.before; omega
  refine ⟨run.recenter hl (by have := run.after; omega),rfl,rfl,?_⟩
  change (i-1-run.left)%2 = 0
  omega

def windowVerdict (past future : List Bool) : Bool × Bool :=
  let l := past.idxOf false
  let r := future.idxOf false
  (decide (l < past.length) && decide (r < future.length) && ((l+r+1)%2 == 0), l%2 == 0)

theorem windowVerdict_primrec : Primrec₂ windowVerdict := by
  have l : Primrec (fun w : List Bool × List Bool => w.1.idxOf false) := list_idxOf.comp (const false) fst
  have r : Primrec (fun w : List Bool × List Bool => w.2.idxOf false) := list_idxOf.comp (const false) snd
  have low := (nat_lt.comp l (list_length.comp fst)).decide
  have high := (nat_lt.comp r (list_length.comp snd)).decide
  have length := succ.comp (nat_add.comp l r)
  have even : Primrec₂ (fun n k : ℕ => n%2 == k) :=
    (Primrec.beq.comp (nat_mod.comp fst (const 2)) snd).to₂
  exact (pair (Primrec.and.comp (Primrec.and.comp low high) (even.comp length (const 0)))
    (even.comp l (const 0))).to₂

end Polygon

namespace PolygonBase

open Set Relation

theorem connected_union_iff_contacts {I X : Type*} [Finite I] [Nonempty I]
    [TopologicalSpace X] (cells : I → Set X) (closed : ∀ i, IsClosed (cells i))
    (connected : ∀ i, IsConnected (cells i)) :
    IsConnected (⋃ i, cells i) ↔
      ∀ i j, ReflTransGen (fun p q => (cells p ∩ cells q).Nonempty) i j := by
  constructor
  · intro hc i j
    classical
    let reach : I → Prop := fun q =>
      ReflTransGen (fun p q => (cells p ∩ cells q).Nonempty) i q
    change reach j
    by_contra hj
    let a : Set X := ⋃ p : {p // reach p}, cells p
    let b : Set X := ⋃ q : {q // ¬reach q}, cells q
    have ha : IsClosed a := isClosed_iUnion_of_finite fun _ => closed _
    have hb : IsClosed b := isClosed_iUnion_of_finite fun _ => closed _
    have cover : (⋃ p, cells p) ⊆ a ∪ b := by
      intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      by_cases hr : reach p
      · exact Or.inl (mem_iUnion.mpr ⟨⟨p, hr⟩, hp⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨p, hr⟩, hp⟩)
    obtain ⟨x, hx⟩ := (connected i).nonempty
    obtain ⟨y, hy⟩ := (connected j).nonempty
    have hxa : ((⋃ p, cells p) ∩ a).Nonempty :=
      ⟨x, mem_iUnion.mpr ⟨i, hx⟩, mem_iUnion.mpr ⟨⟨i, .refl⟩, hx⟩⟩
    have hyb : ((⋃ p, cells p) ∩ b).Nonempty :=
      ⟨y, mem_iUnion.mpr ⟨j, hy⟩, mem_iUnion.mpr ⟨⟨j, hj⟩, hy⟩⟩
    obtain ⟨z, _, hzA, hzB⟩ :=
      isPreconnected_closed_iff.mp hc.isPreconnected a b ha hb cover hxa hyb
    obtain ⟨p, hp⟩ := mem_iUnion.mp hzA
    obtain ⟨q, hq⟩ := mem_iUnion.mp hzB
    exact q.property (p.property.tail ⟨z, hp, hq⟩)
  · intro links
    exact IsConnected.iUnion_of_reflTransGen connected links

end PolygonBase

namespace Polygon

open Relation Primrec Set

theorem connected_iff_crosses_cut {I : Type*} {edge : I → I → Prop} :
    (∀ i j, ReflTransGen edge i j) ↔
      ∀ cut : I → Bool, (∃ i, cut i = false) → (∃ j, cut j = true) →
        ∃ i j, cut i = false ∧ cut j = true ∧ edge i j := by
  classical
  constructor
  · intro connected cut ⟨i, hi⟩ ⟨j, hj⟩
    by_contra obstruct
    have closed (a b : I) (ha : cut a = false) (hab : edge a b) : cut b = false := by
      cases he : cut b
      · rfl
      · exact False.elim (obstruct ⟨a, b, ha, he, hab⟩)
    have propagate (k : I) (path : ReflTransGen edge i k) : cut k = false := by
      induction path with
      | refl => exact hi
      | tail _ next ih => exact closed _ _ ih next
    have all := propagate j (connected i j)
    rw [hj] at all
    contradiction
  · intro all i j
    by_contra unreachable
    let cut : I → Bool := fun x => !(decide (ReflTransGen edge i x))
    have first : cut i = false := by simp [cut, show ReflTransGen edge i i from .refl]
    have last : cut j = true := by simp [cut, unreachable]
    obtain ⟨a,b,ha,hb,hab⟩ := all cut ⟨i, first⟩ ⟨j, last⟩
    have hasA : ReflTransGen edge i a := by simpa [cut] using ha
    have notB : ¬ ReflTransGen edge i b := by simpa [cut] using hb
    exact notB (hasA.tail hab)

def maskStep (tails : List (List Bool)) : List (List Bool) :=
  tails.map (false :: ·) ++ tails.map (true :: ·)

def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => maskStep (masks n)

theorem mem_masks {n : ℕ} {m : List Bool} : m ∈ masks n ↔ m.length = n := by
  induction n generalizing m with
  | zero => simp [masks]
  | succ n step =>
    cases m with
    | nil => simp [masks, maskStep]
    | cons x m => cases x <;> simp [masks, maskStep, step]

abbrev EdgeTable := List (List Bool)

def tableEdge (table : EdgeTable) (i j : ℕ) : Bool :=
  (table.getD i []).getD j false

def maskAt (m : List Bool) (i : ℕ) : Bool :=
  m.getD i false

def maskOK (n : ℕ) (table : EdgeTable) (m : List Bool) : Bool :=
  let vertices := List.range n
  !(vertices.any (fun i => !maskAt m i) && vertices.any (maskAt m)) ||
    vertices.any (fun i => !maskAt m i &&
      vertices.any (fun j => maskAt m j && tableEdge table i j))

def allConnected (n : ℕ) (table : EdgeTable) : Bool :=
  (masks n).all (maskOK n table)

private theorem maskOK_correct (n : ℕ) (table : EdgeTable) (m : List Bool) :
    maskOK n table m = true ↔
      (∃ i : Fin n, maskAt m i = false) → (∃ j : Fin n, maskAt m j = true) →
        ∃ i j : Fin n, maskAt m i = false ∧ maskAt m j = true ∧ tableEdge table i j = true := by
  classical
  have any_iff (p : ℕ → Bool) :
      (List.range n).any p = true ↔ ∃ i : Fin n, p i = true := by
    simp [List.any_eq_true, Fin.exists_iff]
  have noCut :
      ((List.range n).any (fun i => !maskAt m i) && (List.range n).any (maskAt m)) = false ↔
        ¬ ((∃ i : Fin n, maskAt m i = false) ∧ (∃ j : Fin n, maskAt m j = true)) := by
    simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, any_iff, Bool.not_eq_true']
  simp only [maskOK, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, noCut, any_iff,
    exists_and_left]
  constructor
  · intro h left right
    exact h.resolve_left fun no => no ⟨left, right⟩
  · intro h
    by_cases both : (∃ i : Fin n, maskAt m i = false) ∧ (∃ j : Fin n, maskAt m j = true)
    · exact Or.inr (h both.1 both.2)
    · exact Or.inl both

theorem allConnected_correct (n : ℕ) (table : EdgeTable) :
    allConnected n table = true ↔
      ∀ i j : Fin n, ReflTransGen (fun a b : Fin n => tableEdge table a b = true) i j := by
  rw [connected_iff_crosses_cut]
  simp only [allConnected, List.all_eq_true, maskOK_correct]
  constructor
  · intro h cut
    have hit (i : Fin n) : maskAt (List.ofFn cut) i = cut i := by
      simp [maskAt, List.getD_eq_getElem?_getD, i.isLt]
    simpa only [hit] using h (List.ofFn cut) (mem_masks.mpr List.length_ofFn)
  · intro h m _
    exact h (fun i => maskAt m i)

private theorem any_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {ls : α → List β} {p : α → β → Bool} (hls : Primrec ls) (hp : Primrec₂ p) :
    Primrec (fun x => (ls x).any (p x)) := by
  have step : Primrec₂ (fun x (q : β × Bool) => p x q.1 || q.2) :=
    (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply (Primrec.list_foldr hls (const false) step).of_eq
  intro x
  induction ls x with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem all_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {ls : α → List β} {p : α → β → Bool} (hls : Primrec ls) (hp : Primrec₂ p) :
    Primrec (fun x => (ls x).all (p x)) := by
  have step : Primrec₂ (fun x (q : β × Bool) => p x q.1 && q.2) :=
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply (Primrec.list_foldr hls (const true) step).of_eq
  intro x
  induction ls x with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem masks_primrec : Primrec masks := by
  have prepend (b : Bool) : Primrec (fun l : List (List Bool) => l.map (b :: ·)) :=
    list_map Primrec.id ((list_cons.comp (const b) snd).to₂)
  have step : Primrec maskStep := list_append.comp (prepend false) (prepend true)
  exact (nat_rec₁ [[]] ((step.comp snd).to₂)).of_eq fun n => by induction n <;> simp [masks, *]

private theorem maskOK_primrec : Primrec (fun x : ℕ × EdgeTable × List Bool =>
    maskOK x.1 x.2.1 x.2.2) := by
  let T := ℕ × EdgeTable × List Bool
  have bits : Primrec₂ maskAt := list_getD false
  have indexed : Primrec₂ (fun x : T => maskAt x.2.2) :=
    (bits.comp (snd.comp (snd.comp fst)) snd).to₂
  have neg : Primrec₂ (fun x : T => fun i => !maskAt x.2.2 i) :=
    (Primrec.not.comp (show Primrec (fun w : T × ℕ => maskAt w.1.2.2 w.2) from indexed)).to₂
  have vertices : Primrec (fun x : T => List.range x.1) := list_range.comp fst
  have inner : Primrec₂ (fun (x : T × ℕ) (j : ℕ) =>
      maskAt x.1.2.2 j && tableEdge x.1.2.1 x.2 j) := by
    have table : Primrec (fun w : (T × ℕ) × ℕ => w.1.1.2.1) :=
      fst.comp (snd.comp (fst.comp fst))
    have i : Primrec (fun w : (T × ℕ) × ℕ => w.1.2) := snd.comp fst
    have edge : Primrec (fun w : (T × ℕ) × ℕ => tableEdge w.1.1.2.1 w.1.2 w.2) :=
      (list_getD false).comp ((list_getD []).comp table i) snd
    exact (Primrec.and.comp (indexed.comp (fst.comp fst) snd) edge).to₂
  have pairs := any_primrec (vertices.comp (fst : Primrec (fun x : T × ℕ => x.1))) inner
  have outer : Primrec₂ (fun (x : T) i =>
      !maskAt x.2.2 i && (List.range x.1).any
        (fun j => maskAt x.2.2 j && tableEdge x.2.1 i j)) :=
    (Primrec.and.comp
      (show Primrec (fun w : T × ℕ => !maskAt w.1.2.2 w.2) from neg) pairs).to₂
  exact Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (any_primrec vertices neg) (any_primrec vertices indexed)))
    (any_primrec vertices outer)

theorem allConnected_primrec : Primrec₂ allConnected :=
  (all_primrec (masks_primrec.comp fst)
    ((maskOK_primrec.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))).to₂)).to₂

end Polygon

namespace PolygonBase.QuadraticCode

open EffectivePlane Primrec

abbrev RowCode := Row Coefficients

set_option synthInstance.maxSize 512 in
private theorem pAdd : Primrec₂ add := _root_.Polygon.CodedMotion.codeAddPrimrec

set_option synthInstance.maxSize 512 in
private theorem pNegate : Primrec negate := _root_.Polygon.CodedMotion.codeNegatePrimrec

set_option synthInstance.maxSize 512 in
private theorem pNatRat : Primrec natRat := pair Primrec.id (const (0,0))

set_option synthInstance.maxSize 512 in
private theorem pMultiply : Primrec (fun z : ℕ × Coefficients × Coefficients =>
    multiply z.1 z.2.1 z.2.2) := _root_.Polygon.CodedMotion.codeMultiplyPrimrec

set_option synthInstance.maxSize 512 in
private theorem pNonnegative : Primrec₂ nonnegative := by
  let pm := RationalCode.multiply_primrec
  let pl := RationalCode.compareLE_primrec
  have a : Primrec (fun z : ℕ × Coefficients => z.2.1) := fst.comp snd
  have b : Primrec (fun z : ℕ × Coefficients => z.2.2) := snd.comp snd
  have a2 := pm.comp a a
  have db2 := pm.comp (pNatRat.comp (fst : Primrec (fun z : ℕ × Coefficients => z.1))) (pm.comp b b)
  exact ite (pl.comp (const zeroRat) b)
    (ite (pl.comp (const zeroRat) a) (const true) (pl.comp a2 db2).decide)
    (ite (pl.comp (const zeroRat) a) (pl.comp db2 a2).decide (const false))

set_option synthInstance.maxSize 512 in
private theorem pLe : Primrec (fun z : ℕ × Coefficients × Coefficients => le z.1 z.2.1 z.2.2) :=
  pNonnegative.comp fst (pAdd.comp (snd.comp snd) (pNegate.comp (fst.comp snd)))

set_option synthInstance.maxSize 512 in
private theorem pFilter {f : ℕ → RowCode → Bool} (hf : Primrec₂ f) :
    Primrec₂ (fun d (rows : List RowCode) => rows.filter (f d)) := by
  have hstep : Primrec₂ (fun (z : ℕ × List RowCode) (r : RowCode) =>
      bif f z.1 r then some r else none) :=
    Primrec.cond (hf.comp (fst.comp fst) snd) (option_some.comp snd) (const none)
  apply (Primrec.listFilterMap snd hstep).of_eq
  rintro ⟨d,rows⟩
  change rows.filterMap (fun r => bif f d r then some r else none) = rows.filter (f d)
  induction rows with
  | nil => rfl
  | cons a rows ih => cases h : f d a <;> simp [h,ih]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pPosLeft :
    Primrec₂ (fun d (r : RowCode) => le d (zeroRat,zeroRat) r.2.1) := by
  apply Primrec₂.mk
  with_reducible exact pLe.comp (pair fst (pair (const (zeroRat,zeroRat)) (fst.comp (snd.comp snd))))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pPosRight : Primrec₂ (fun d (r : RowCode) => le d r.2.1 (zeroRat,zeroRat)) := by
  have pY : Primrec (fun z : ℕ × RowCode => z.2.2.1) := fst.comp (snd.comp snd)
  have h : Primrec (fun z : ℕ × RowCode => nonnegative z.1 (negate z.2.2.1)) :=
    pNonnegative.comp fst (pNegate.comp pY)
  apply Primrec₂.mk (h.of_eq ?_)
  rintro ⟨d,r⟩
  apply Bool.eq_iff_iff.mpr
  simp only [nonnegative_correct,le,value_add,value_negate]
  have hz : value d (zeroRat,zeroRat) = 0 := (model d).zero_correct
  rw [hz,zero_add]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pZeroY : Primrec₂ (fun d (r : RowCode) => zeroY (model d) r) := by
  change Primrec (fun z : ℕ × RowCode => le z.1 (zeroRat,zeroRat) z.2.2.1 &&
    le z.1 z.2.2.1 (zeroRat,zeroRat))
  exact Primrec.and.comp pPosLeft pPosRight

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pNegativeY : Primrec₂ (fun d (r : RowCode) => negativeY (model d) r) := by
  change Primrec (fun z : ℕ × RowCode => !le z.1 (zeroRat,zeroRat) z.2.2.1)
  exact Primrec.not.comp pPosLeft

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pPositiveY : Primrec₂ (fun d (r : RowCode) => positiveY (model d) r) := by
  change Primrec (fun z : ℕ × RowCode => !le z.1 z.2.2.1 (zeroRat,zeroRat))
  exact Primrec.not.comp pPosRight

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pCombine :
    Primrec (fun z : ℕ × RowCode × RowCode =>
      combine (model z.1) z.2.1 z.2.2) := by
  let T := ℕ × RowCode × RowCode
  have d : PrimrecWitness (fun z : T => z.1) := PrimrecWitness.fst
  have lo : PrimrecWitness (fun z : T => z.2.1) := PrimrecWitness.fst.comp PrimrecWitness.snd
  have hi : PrimrecWitness (fun z : T => z.2.2) := PrimrecWitness.snd.comp PrimrecWitness.snd
  have b : PrimrecWitness (fun r : RowCode => r.2.1) := PrimrecWitness.fst.comp PrimrecWitness.snd
  have mul : PrimrecWitness (fun z : ℕ × Coefficients × Coefficients =>
      multiply z.1 z.2.1 z.2.2) := ⟨pMultiply⟩
  have addCoeff : PrimrecWitness (fun z : Coefficients × Coefficients => add z.1 z.2) :=
    ⟨pAdd⟩
  have negCoeff : PrimrecWitness negate := ⟨pNegate⟩
  have diff {f : RowCode → Coefficients} (pf : PrimrecWitness f) :
      PrimrecWitness (fun z : T =>
        add (multiply z.1 z.2.2.2.1 (f z.2.1))
          (negate (multiply z.1 z.2.1.2.1 (f z.2.2)))) := by
    have left := mul.comp (PrimrecWitness.pair d (PrimrecWitness.pair (b.comp hi) (pf.comp lo)))
    have right := mul.comp (PrimrecWitness.pair d (PrimrecWitness.pair (b.comp lo) (pf.comp hi)))
    exact addCoeff.comp (PrimrecWitness.pair left (negCoeff.comp right))
  have a : PrimrecWitness (fun r : RowCode => r.1) := PrimrecWitness.fst
  have c : PrimrecWitness (fun r : RowCode => r.2.2.1) :=
    PrimrecWitness.fst.comp (PrimrecWitness.snd.comp PrimrecWitness.snd)
  have flag : PrimrecWitness (fun r : RowCode => r.2.2.2) :=
    PrimrecWitness.snd.comp (PrimrecWitness.snd.comp PrimrecWitness.snd)
  have orFlag : PrimrecWitness (fun p : Bool × Bool => p.1 || p.2) := ⟨Primrec.or⟩
  have anyFlag := orFlag.comp (PrimrecWitness.pair (flag.comp lo) (flag.comp hi))
  have zero : PrimrecWitness (fun _ : T => (zeroRat,zeroRat)) := ⟨Primrec.const _⟩
  have value := PrimrecWitness.pair (diff a) (PrimrecWitness.pair zero (PrimrecWitness.pair (diff c) anyFlag))
  exact value.proof.of_eq (fun _ => rfl)

private abbrev Batch := ℕ × List RowCode

private noncomputable def posRows (p : Batch) := p.2.filter (positiveY (model p.1))
private noncomputable def negRows (p : Batch) := p.2.filter (negativeY (model p.1))
private noncomputable def zeroRows (p : Batch) := p.2.filter (zeroY (model p.1))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pPosRows : Primrec posRows := pFilter (f := fun d => positiveY (model d)) pPositiveY
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pNegRows : Primrec negRows := pFilter (f := fun d => negativeY (model d)) pNegativeY
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pZeroRows : Primrec zeroRows := pFilter (f := fun d => zeroY (model d)) pZeroY

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pJoinArg : Primrec (fun z : (Batch × RowCode) × RowCode => (z.1.1.1,z.1.2,z.2)) :=
  pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pJoin : Primrec₂ (fun (p : Batch × RowCode) (u : RowCode) =>
    combine (model p.1.1) p.2 u) :=
  Primrec₂.mk ((Primrec.comp pCombine pJoinArg).of_eq (fun _ => rfl))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pMapped : Primrec₂ (fun (p : Batch) (l : RowCode) =>
    (posRows p).map (combine (model p.1) l)) := by
  have hpos : Primrec (fun p : Batch × RowCode => posRows p.1) := Primrec.comp pPosRows fst
  exact Primrec₂.mk (list_map hpos pJoin)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pPairs : Primrec (fun p : Batch =>
    (negRows p).flatMap fun l => (posRows p).map (combine (model p.1) l)) :=
  list_flatMap pNegRows pMapped

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pEliminate : Primrec₂ (fun d rows => eliminate (model d) rows) :=
  Primrec₂.mk ((list_append.comp pZeroRows pPairs).of_eq (fun _ => rfl))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pCheck : Primrec₂ (fun d rows => check (model d) rows) := by
  have flag : Primrec (fun r : RowCode => r.2.2.2) := snd.comp (snd.comp snd)
  have third : Primrec (fun r : RowCode => r.2.2.1) := fst.comp (snd.comp snd)
  have pswap : Primrec (@swap Coefficients) := pair (fst.comp snd) (pair fst (snd.comp snd))
  have pfinal : Primrec₂ (fun d r => constantHolds (model d) r) := by
    apply (Primrec.cond (flag.comp snd)
      (Primrec.not.comp (pLe.comp (pair fst (pair (third.comp snd) (const (zeroRat,zeroRat))))))
      (pLe.comp (pair fst (pair (const (zeroRat,zeroRat)) (third.comp snd))))).of_eq
    rintro ⟨d,a,b,c,strict⟩
    cases strict <;> rfl
  have hall : Primrec₂ (fun d (rows : List RowCode) => rows.all (constantHolds (model d))) :=
    (_root_.Polygon.all_primrec snd (pfinal.comp (fst.comp fst) snd).to₂).to₂

  exact hall.comp fst (pEliminate.comp fst (list_map pEliminate (pswap.comp₂ Primrec₂.right)))

end PolygonBase.QuadraticCode

namespace PolygonBase

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev LinearConstraint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × ℝ

def strictCell (rows : List (LinearConstraint E)) : Set E :=
  {x | ∀ r ∈ rows, r.1 x < r.2}

def weakCell (rows : List (LinearConstraint E)) : Set E :=
  {x | ∀ r ∈ rows, r.1 x ≤ r.2}

theorem weakCell_as_intersection (rows : List (LinearConstraint E)) :
    weakCell rows = ⋂ r ∈ rows, r.1 ⁻¹' Iic r.2 := by
  ext x
  simp [weakCell]

theorem weakCell_closed (rows : List (LinearConstraint E)) : IsClosed (weakCell rows) := by
  rw [weakCell_as_intersection]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_Iic.preimage r.1.continuous

theorem weakCell_convex (rows : List (LinearConstraint E)) : Convex ℝ (weakCell rows) := by
  rw [weakCell_as_intersection]
  exact convex_iInter fun r => convex_iInter fun _ => (convex_Iic r.2).linear_preimage r.1.toLinearMap

theorem closure_strictCell (rows : List (LinearConstraint E))
    (hne : (strictCell rows).Nonempty) : closure (strictCell rows) = weakCell rows := by
  apply Subset.antisymm
  · exact closure_minimal (fun {_} hx r hr => (hx r hr).le) (weakCell_closed rows)
  · obtain ⟨a, ha⟩ := hne
    intro x hx
    have segmentIn : openSegment ℝ x a ⊆ strictCell rows := by
      intro y hy
      rw [openSegment_eq_image] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      intro r hr
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      have hleft := mul_le_mul_of_nonneg_left (hx r hr) (sub_nonneg.mpr ht.2.le)
      have hright := mul_lt_mul_of_pos_left (ha r hr) ht.1
      calc
        (1 - t) * r.1 x + t * r.1 a < (1 - t) * r.2 + t * r.2 :=
          add_lt_add_of_le_of_lt hleft hright
        _ = r.2 := by ring
    exact closure_mono segmentIn (segment_subset_closure_openSegment (left_mem_segment ℝ x a))

end PolygonBase

namespace PolygonBase

open Set EffectivePlane QuadraticCode

abbrev SignRow := Row Coefficients

private noncomputable def toConstraint (d : ℕ) (r : SignRow) : LinearConstraint (PlaneCoord) :=
  (value d r.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    value d r.2.1 • ContinuousLinearMap.snd ℝ ℝ ℝ, value d r.2.2.1)

private def weaken (r : SignRow) : SignRow := (r.1,r.2.1,r.2.2.1,false)

private theorem weak_eval (d : ℕ) (r : SignRow) (xy : PlaneCoord) :
    (decode (model d) (weaken r)).holds xy.1 xy.2 ↔ (toConstraint d r).1 xy ≤ (toConstraint d r).2 := by
  simp [decode,model,weaken,toConstraint,Feasibility.Inequality.holds,Feasibility.Holds]

theorem closed_cells_touch_correct (d : ℕ) (a b : List SignRow)
    (ha : (strictCell (a.map (toConstraint d))).Nonempty)
    (hb : (strictCell (b.map (toConstraint d))).Nonempty) :
    check (model d) ((a ++ b).map weaken) = true ↔
      (closure (strictCell (a.map (toConstraint d))) ∩
        closure (strictCell (b.map (toConstraint d)))).Nonempty := by
  rw [check_correct,closure_strictCell _ ha,closure_strictCell _ hb]
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨(x,y),?_,?_⟩
    · intro r hr
      obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
      exact (weak_eval d row (x,y)).mp (h _ (List.mem_map.mpr ⟨row,List.mem_append_left b hrow,rfl⟩))
    · intro r hr
      obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
      exact (weak_eval d row (x,y)).mp (h _ (List.mem_map.mpr ⟨row,List.mem_append_right a hrow,rfl⟩))
  · rintro ⟨xy,hxa,hxb⟩
    refine ⟨xy.1,xy.2,?_⟩
    intro r hr
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    apply (weak_eval d row xy).mpr
    rcases List.mem_append.mp hrow with h | h
    · exact hxa _ (List.mem_map.mpr ⟨row,h,rfl⟩)
    · exact hxb _ (List.mem_map.mpr ⟨row,h,rfl⟩)

end PolygonBase

namespace PolygonBase

open EffectivePlane QuadraticCode Primrec

private def contactRows (p : ℕ × List SignRow × List SignRow) : ℕ × List SignRow :=
  (p.1,(p.2.1 ++ p.2.2).map fun r => (r.1,r.2.1,r.2.2.1,false))

private theorem contactRows_primrec : Primrec contactRows := by
  have rows : Primrec (fun p : ℕ × List SignRow × List SignRow => p.2.1 ++ p.2.2) :=
    list_append.comp (fst.comp snd) (snd.comp snd)
  have row : Primrec (fun r : SignRow => (r.1,r.2.1,r.2.2.1,false)) :=
    pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (const false)))
  exact pair fst (list_map rows (row.comp₂ Primrec₂.right))

private theorem pair_check_primrec :
    Primrec (fun p : ℕ × List SignRow × List SignRow =>
      check (model (contactRows p).1) (contactRows p).2) :=
  Primrec.comp (_root_.PolygonBase.QuadraticCode.pCheck : Primrec
    (fun p : ℕ × List SignRow => check (model p.1) p.2)) contactRows_primrec

end PolygonBase

namespace Polygon

open Set Relation PolygonBase EffectivePlane QuadraticCode

abbrev Rows := List SignRow

noncomputable def pairTouches (d : ℕ) (a b : Rows) : Bool :=
  check (model d) ((a ++ b).map fun r => (r.1,r.2.1,r.2.2.1,false))

noncomputable def rowConstraint (d : ℕ) (r : SignRow) : LinearConstraint (PlaneCoord) :=
  (value d r.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    value d r.2.1 • ContinuousLinearMap.snd ℝ ℝ ℝ, value d r.2.2.1)

noncomputable def openRegion (d : ℕ) (rows : Rows) : Set (PlaneCoord) :=
  strictCell (rows.map (rowConstraint d))

noncomputable def contactMatrix (d : ℕ) (cells : List Rows) : EdgeTable :=
  (List.range cells.length).map fun i =>
    (List.range cells.length).map fun j => pairTouches d (cells.getD i []) (cells.getD j [])

noncomputable def connectedRegions (d : ℕ) (cells : List Rows) : Bool :=
  !cells.isEmpty && allConnected cells.length (contactMatrix d cells)

private theorem primrec_range_map {A B : Type*} [Primcodable A] [Primcodable B]
    {length : A → ℕ} {f : A → ℕ → B} (hl : Primrec length) (hf : Primrec₂ f) :
    Primrec (fun p => (List.range (length p)).map (f p)) :=
  Primrec.list_map (Primrec.list_range.comp hl) hf

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
open Primrec in
private theorem connectedRegions_primrec : Primrec₂ connectedRegions := by
  let T := ℕ × List Rows
  have get : Primrec₂ (fun l i => List.getD l i ([] : Rows)) := list_getD []
  have touch : Primrec (fun p : ℕ × Rows × Rows => pairTouches p.1 p.2.1 p.2.2) :=
    _root_.PolygonBase.pair_check_primrec
  have entry : Primrec₂ (fun (p : T × ℕ) j =>
      pairTouches p.1.1 (p.1.2.getD p.2 []) (p.1.2.getD j [])) := by
    have d : Primrec (fun w : (T × ℕ) × ℕ => w.1.1.1) := fst.comp (fst.comp fst)
    have cells : Primrec (fun w : (T × ℕ) × ℕ => w.1.1.2) := snd.comp (fst.comp fst)
    exact (touch.comp (pair d (pair (get.comp cells (snd.comp fst)) (get.comp cells snd)))).to₂
  have size : Primrec (fun p : T => p.2.length) := list_length.comp snd
  have row := (primrec_range_map (size.comp (fst : Primrec (fun x : T × ℕ => x.1))) entry).to₂
  have table : Primrec (fun p : T => contactMatrix p.1 p.2) := primrec_range_map size row
  have nonempty : Primrec (fun p : T => !p.2.isEmpty) := by
    refine (Primrec.not.comp (Primrec.beq.comp size (const 0))).of_eq ?_
    rintro ⟨d, l⟩
    cases l <;> rfl
  exact (Primrec.and.comp nonempty (allConnected_primrec.comp size table)).to₂

private theorem cell_convex (rows : List (LinearConstraint (PlaneCoord))) :
    Convex ℝ (strictCell rows) := by
  have eq : strictCell rows = ⋂ r ∈ rows, r.1 ⁻¹' Iio r.2 := by
    ext x
    simp [strictCell]
  rw [eq]
  exact convex_iInter fun row => convex_iInter fun _ =>
    (convex_Iio row.2).linear_preimage row.1.toLinearMap

theorem connectedRegions_correct (d : ℕ) (cells : List Rows)
    (nonempty : ∀ i : Fin cells.length, (openRegion d cells[i]).Nonempty) :
    connectedRegions d cells = true ↔
      IsConnected (closure (⋃ i : Fin cells.length, openRegion d cells[i])) := by
  cases cells with
  | nil => simp [connectedRegions, IsConnected]
  | cons head tail =>
    let cells := head :: tail
    let n := cells.length
    change connectedRegions d cells = true ↔
      IsConnected (closure (⋃ i : Fin n, openRegion d cells[i]))
    have : NeZero n := ⟨by simp [n,cells]⟩
    let regions (i : Fin n) := closure (openRegion d cells[i])
    rw [closure_iUnion_of_finite]
    change connectedRegions d cells = true ↔ IsConnected (⋃ i : Fin n, regions i)
    have link (i j : Fin n) : tableEdge (contactMatrix d cells) i j = true ↔
        (regions i ∩ regions j).Nonempty := by
      have vi : i.val < cells.length := i.isLt
      have vj : j.val < cells.length := j.isLt
      simp only [contactMatrix, tableEdge, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, vi, vj, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem]
      exact PolygonBase.closed_cells_touch_correct d cells[i] cells[j] (nonempty i) (nonempty j)
    have code : connectedRegions d cells = allConnected n (contactMatrix d cells) := by
      simp [connectedRegions,cells,n]
    rw [code, allConnected_correct, PolygonBase.connected_union_iff_contacts regions
      (fun _ => isClosed_closure)
      (fun i => ((cell_convex _).isConnected (nonempty i)).closure)]
    constructor
    · intro h i j
      exact ReflTransGen.mono (fun a b => (link a b).mp) i j (h i j)
    · intro h i j
      exact ReflTransGen.mono (fun a b => (link a b).mpr) i j (h i j)

end Polygon

namespace Polygon.CodedMotion

open PolygonBase EffectivePlane QuadraticCode Primrec

abbrev WindowInput := ℕ × Motion × ℕ × Rows

def pulledBlocks (d : ℕ) (g : Motion) (n : ℕ) (rows : Rows) : List Rows :=
  (List.range n).map fun k => pullbackRows d (iterateMotion d g (k+1)) rows

def windowRows (input : WindowInput) : Rows :=
  let (d,g,n,rows) := input
  rows ++ (pulledBlocks d (transposeInverse d g) n rows).flatten ++ (pulledBlocks d g n rows).flatten

def signRow (positive : Bool) (r : SignRow) : SignRow :=
  if positive then (r.1,r.2.1,r.2.2.1,true)
  else (negate r.1,negate r.2.1,negate r.2.2.1,true)

def signedRows (rows : Rows) (mask : List Bool) : Rows :=
  (List.range rows.length).map fun j => signRow (maskAt mask j)
    (rows.getD j (zeroCoeff,zeroCoeff,zeroCoeff,false))

def blockOccupied (width i : ℕ) (mask : List Bool) : Bool :=
  ((mask.drop (i*width)).take width).all id

def maskWindow (width n : ℕ) (mask : List Bool) : List Bool × List Bool :=
  ((List.range n).map fun j => blockOccupied width (j+1) mask,
    (List.range n).map fun j => blockOccupied width (j+n+1) mask)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem pulledBlocks_primrec :
    Primrec (fun p : WindowInput => pulledBlocks p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have len : PrimrecWitness (fun p : WindowInput => List.range p.2.2.1) :=
    (show PrimrecWitness List.range from ⟨Primrec.list_range⟩).comp
      (PrimrecWitness.fst.comp (PrimrecWitness.snd.comp PrimrecWitness.snd))
  have g : PrimrecWitness (fun z : WindowInput × ℕ => z.1.2.1) :=
    PrimrecWitness.fst.comp (PrimrecWitness.snd.comp PrimrecWitness.fst)
  have d : PrimrecWitness (fun z : WindowInput × ℕ => z.1.1) :=
    PrimrecWitness.fst.comp PrimrecWitness.fst
  have r : PrimrecWitness (fun z : WindowInput × ℕ => z.1.2.2.2) :=
    PrimrecWitness.snd.comp (PrimrecWitness.snd.comp (PrimrecWitness.snd.comp PrimrecWitness.fst))
  have next : PrimrecWitness (fun z : WindowInput × ℕ => z.2+1) :=
    (show PrimrecWitness Nat.succ from ⟨Primrec.succ⟩).comp PrimrecWitness.snd
  have iter : PrimrecWitness (fun z : ℕ × Motion × ℕ => iterateMotion z.1 z.2.1 z.2.2) :=
    ⟨iterateMotion_primrec⟩
  have pull : PrimrecWitness (fun z : ℕ × Motion × Rows => pullbackRows z.1 z.2.1 z.2.2) :=
    ⟨pullbackRows_primrec⟩
  have step := pull.comp (PrimrecWitness.pair d (PrimrecWitness.pair
    (iter.comp (PrimrecWitness.pair d (PrimrecWitness.pair g next))) r))
  exact (PrimrecWitness.mapList len step).proof

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem windowRows_primrec : Primrec windowRows := by
  have d : Primrec (fun p : WindowInput => p.1) := fst
  have g : Primrec (fun p : WindowInput => p.2.1) := fst.comp snd
  have tail : Primrec (fun p : WindowInput => p.2.2) := snd.comp snd
  have back := transposeInverse_primrec.comp d g
  have backwards := pulledBlocks_primrec.comp (pair d (pair back tail))
  exact list_append.comp
    (list_append.comp (snd.comp tail) (list_flatten.comp backwards))
    (list_flatten.comp pulledBlocks_primrec)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem signRow_primrec : Primrec₂ signRow := by
  have negateRat : Primrec RationalCode.negate := pair (fst.comp snd) (pair fst (snd.comp snd))
  have negateCoeff : Primrec negate :=
    pair (negateRat.comp fst) (negateRat.comp snd)
  have a : Primrec (fun p : Bool × SignRow => p.2.1) := fst.comp snd
  have b : Primrec (fun p : Bool × SignRow => p.2.2.1) := fst.comp (snd.comp snd)
  have c : Primrec (fun p : Bool × SignRow => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have h : Primrec (fun z : Bool × SignRow => signRow z.1 z.2) := by
    refine (Primrec.cond fst (pair a (pair b (pair c (const true))))
      (pair (negateCoeff.comp a) (pair (negateCoeff.comp b) (pair (negateCoeff.comp c) (const true))))).of_eq ?_
    rintro ⟨b,r⟩
    cases b <;> rfl
  exact h.to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem signedRows_primrec : Primrec₂ signedRows := by
  let T := Rows × List Bool
  have len : Primrec (fun p : T => List.range p.1.length) := list_range.comp (list_length.comp fst)
  have flag : Primrec (fun p : T × ℕ => maskAt p.1.2 p.2) := (list_getD false).comp (snd.comp fst) snd
  have row : Primrec (fun p : T × ℕ => p.1.1.getD p.2 (zeroCoeff,zeroCoeff,zeroCoeff,false)) :=
    (list_getD _).comp (fst.comp fst) snd
  exact (list_map len ((signRow_primrec.comp flag row).to₂)).to₂

private theorem all_bits : Primrec (fun l : List Bool => l.all id) :=
  _root_.Polygon.all_primrec Primrec.id Primrec₂.right

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem blockOccupied_primrec : Primrec (fun z : ℕ × ℕ × List Bool => blockOccupied z.1 z.2.1 z.2.2) := by
  let T := ℕ × ℕ × List Bool
  have w : Primrec (fun z : T => z.1) := fst
  have i : Primrec (fun z : T => z.2.1) := fst.comp snd
  have m : Primrec (fun z : T => z.2.2) := snd.comp snd
  exact all_bits.comp (list_take.comp w (list_drop.comp (nat_mul.comp i w) m))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem maskWindow_primrec : Primrec (fun p : ℕ × ℕ × List Bool => maskWindow p.1 p.2.1 p.2.2) := by
  let T := ℕ × ℕ × List Bool
  have width : Primrec (fun z : T × ℕ => z.1.1) := fst.comp fst
  have n : Primrec (fun z : T × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
  have mask : Primrec (fun z : T × ℕ => z.1.2.2) := snd.comp (snd.comp fst)
  have cells : Primrec (fun z : T => List.range z.2.1) := list_range.comp (fst.comp snd)
  have atIndex {f : T × ℕ → ℕ} (hf : Primrec f) :
      Primrec (fun z : T => (List.range z.2.1).map (fun j => blockOccupied z.1 (f (z,j)) z.2.2)) :=
    list_map cells ((blockOccupied_primrec.comp (pair width (pair hf mask))).to₂)
  exact pair (atIndex (succ.comp snd)) (atIndex (succ.comp (nat_add.comp snd n)))

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase EffectivePlane QuadraticCode

private theorem masksPrimrec : Primrec masks := _root_.Polygon.masks_primrec

abbrev WindowCell := Rows × Bool × Bool

noncomputable def maybeCell (input : WindowInput) (mask : List Bool) : Option WindowCell :=
  let cell := signedRows (windowRows input) mask
  let window := maskWindow input.2.2.2.length input.2.2.1 mask
  let verdict := windowVerdict window.1 window.2
  bif blockOccupied input.2.2.2.length 0 mask && check (model input.1) cell then
    some (cell,verdict.1,verdict.2)
  else none

noncomputable def windowCells (input : WindowInput) : List WindowCell :=
  (masks (windowRows input).length).filterMap (maybeCell input)

def colorCells (cells : List WindowCell) (color : Bool) : List Rows :=
  cells.filterMap fun c => if c.2.2 == color then some c.1 else none

noncomputable def windowDecision (input : WindowInput) : Bool :=
  let cells := windowCells input
  (cells.all fun c => c.2.1) &&
    connectedRegions input.1 (colorCells cells false) &&
    connectedRegions input.1 (colorCells cells true)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

private theorem maybeCell_primrec : Primrec₂ maybeCell := by
  open Primrec in
  let T := WindowInput × List Bool
  have win : Primrec (fun x : T => windowRows x.1) := windowRows_primrec.comp fst
  have w : Primrec (fun x : T => x.1.2.2.2.length) := list_length.comp (snd.comp (snd.comp (snd.comp fst)))
  have n : Primrec (fun x : T => x.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have d : Primrec (fun x : T => x.1.1) := fst.comp fst
  have m : Primrec (fun x : T => x.2) := snd
  have cell := signedRows_primrec.comp win m
  have occupied := blockOccupied_primrec.comp (pair w (pair (const 0) m))
  have side := maskWindow_primrec.comp (pair w (pair n m))
  have verdict := windowVerdict_primrec.comp (fst.comp side) (snd.comp side)
  have allowed := Primrec.and.comp occupied (_root_.PolygonBase.QuadraticCode.pCheck.comp d cell)
  exact (cond allowed (option_some.comp (pair cell verdict)) (const none)).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem windowCells_primrec : Primrec windowCells :=
  Primrec.listFilterMap (masksPrimrec.comp (Primrec.list_length.comp windowRows_primrec)) maybeCell_primrec

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem colorCellsPrimrec : Primrec₂ colorCells := by
  open Primrec in
  let T := List WindowCell × Bool
  have h : Primrec₂ (fun (x : T) (c : WindowCell) =>
      bif c.2.2 == x.2 then some c.1 else none) :=
    Primrec.cond (Primrec.beq.comp (snd.comp (snd.comp snd)) (snd.comp fst))
      (option_some.comp (fst.comp snd)) (const none)
  apply (listFilterMap fst h).to₂.of_eq
  intro cells color
  unfold colorCells
  congr 1
  funext c
  cases c.2.2 == color <;> rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

open Primrec in
private theorem validColorLists_primrec {p : WindowInput → List WindowCell}
    (cells : Primrec p)
    {insertCore : WindowInput → List Rows → List Rows} (insert : Primrec₂ insertCore) :
    Primrec (fun input => (p input).all (fun c => c.2.1) &&
      connectedRegions input.1 (insertCore input (colorCells (p input) false)) &&
      connectedRegions input.1 (insertCore input (colorCells (p input) true))) := by
  have test : Primrec (fun c : WindowCell => c.2.1) := fst.comp snd
  have valid := _root_.Polygon.all_primrec cells (test.comp₂ Primrec₂.right)
  have color (b : Bool) := _root_.Polygon.connectedRegions_primrec.comp fst
    (insert.comp Primrec.id (colorCellsPrimrec.comp cells (const b)))
  exact Primrec.and.comp (Primrec.and.comp valid (color false)) (color true)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem windowDecision_primrec : Primrec windowDecision := by
  have pass : Primrec₂ (fun (_ : WindowInput) (rows : List Rows) => rows) := Primrec₂.right
  have core := validColorLists_primrec windowCells_primrec pass
  exact core.of_eq fun _ => rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem windowDecision_computable : Computable windowDecision := windowDecision_primrec.to_comp

end Polygon.CodedMotion

namespace Polygon.CodedMotion

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

theorem finite_candidate_search_computable {X C : Type*} [Primcodable X] [Primcodable C]
    (default : C) (candidates : X → List C) (test : X → C → Bool)
    (build : Computable candidates) (evaluate : Computable₂ test) :
    ComputablePred (fun x => ∃ c ∈ candidates x, test x c = true) := by
  open Computable in
  have step : Computable₂ (fun (x : X) (state : ℕ × Bool) =>
      state.2 || test x ((candidates x).getD state.1 default)) := by
    have get : Computable (fun y : X × (ℕ × Bool) => (candidates y.1).getD y.2.1 default) :=
      (Primrec.list_getD default).to_comp.comp (build.comp fst) (fst.comp snd)
    exact (Primrec.or.to_comp.comp (snd.comp snd) (evaluate.comp fst get)).to₂
  have collect : Computable (fun x => (candidates x).any (test x)) := by
    apply (Computable.nat_rec (Computable.list_length.comp build) (Computable.const false) step).of_eq
    intro x
    let l := candidates x
    have resultForLength (n : ℕ) (hn : n ≤ l.length) :
        n.rec false (fun j seen => seen || test x (l.getD j default)) = (l.take n).any (test x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have lt : n < l.length := by omega
        change (_ || test x (l.getD n default)) = (l.take (n+1)).any (test x)
        rw [ih (by omega), List.take_succ_eq_append_getElem lt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem lt, Option.getD_some, List.any_append]
        simp
    simpa [l] using resultForLength l.length (le_refl _)
  apply ComputablePred.computable_iff.mpr
  exact ⟨_, collect, funext fun x => propext (by simp only [List.any_eq_true])⟩

end Polygon.CodedMotion

namespace PolygonBase

open Complex
open scoped ComplexConjugate

theorem complex_isometry_form (g : ℂ ≃ᵢ ℂ) :
    ∃ (u b : ℂ), ‖u‖ = 1 ∧
      ((∀ z, g z = u*z + b) ∨ (∀ z, g z = u * conj z + b)) := by
  let f := g.toRealAffineIsometryEquiv
  have hf (z : ℂ) : g z = f.linearIsometryEquiv z + g 0 := by
    simpa [f] using f.map_vadd (0 : ℂ) z
  obtain ⟨u,h⟩ := linear_isometry_complex f.linearIsometryEquiv
  refine ⟨u,g 0,Circle.norm_coe u,?_⟩
  rcases h with h | h
  · exact Or.inl (fun z => by simpa [h] using hf z)
  · exact Or.inr (fun z => by simpa [h] using hf z)

abbrev RegistryPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def planeCoordinate : RegistryPlane ≃ᵢ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv

theorem rational_vertex_coordinate (a b : ℚ) :
    planeCoordinate (WithLp.toLp 2 ![(a : ℝ),(b : ℝ)]) = (a : ℂ) + (b : ℂ)*I := by
  change Complex.orthonormalBasisOneI.repr.symm _ = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem rational_rotation_four (a b : ℚ) {n : ℕ} (hn : 0 < n)
    (h : ((a:ℂ)+(b:ℂ)*I)^n=1) : ((a:ℂ)+(b:ℂ)*I)^4=1 := by
  let w : ℂ := (a:ℂ)+(b:ℂ)*I
  change w^n=1 at h
  have hwi : IsIntegral ℤ w := IsIntegral.of_pow hn (h ▸ isIntegral_one)
  have hconj : (conj w)^n=1 := by rw [← map_pow,h,map_one]
  have hj : IsIntegral ℤ (conj w) := IsIntegral.of_pow hn (hconj ▸ isIntegral_one)
  have hs : w + conj w = (((2:ℚ)*a : ℚ):ℂ) := by
    simp only [w,map_add,map_mul,map_ratCast,Complex.conj_I,Rat.cast_mul,Rat.cast_ofNat]
    ring
  have hd : (w - conj w)*(-I) = (((2:ℚ)*b : ℚ):ℂ) := by
    simp only [w,map_add,map_mul,map_ratCast,Complex.conj_I,Rat.cast_mul,Rat.cast_ofNat]
    calc
      _ = (2:ℂ)*(b:ℂ)*(-I^2) := by ring
      _ = _ := by simp [Complex.I_sq]
  obtain ⟨k,hk⟩ := ((hwi.add hj).exists_int_iff_exists_rat).mp ⟨_,hs⟩
  have hi : IsIntegral ℤ ((w-conj w)*(-I)) :=
    (hwi.sub hj).mul Complex.isIntegral_int_I.neg
  obtain ⟨l,hl⟩ := (hi.exists_int_iff_exists_rat).mp ⟨_,hd⟩
  have hnorm := congrArg Complex.normSq h
  simp only [map_pow,map_one] at hnorm
  have prod : w * conj w = 1 := by
    rw [Complex.mul_conj,(pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) hn.ne').mp hnorm,
      Complex.ofReal_one]
  have circle : k^2+l^2=4 := by
    have eq : (k:ℂ)^2+(l:ℂ)^2=4 := by
      rw [← hk,← hl,mul_pow,neg_sq,Complex.I_sq]
      linear_combination 4*prod
    exact_mod_cast eq
  have h1 : -2 ≤ k := by nlinarith [sq_nonneg l]
  have h2 : k ≤ 2 := by nlinarith [sq_nonneg l]
  have h3 : -2 ≤ l := by nlinarith [sq_nonneg k]
  have h4 : l ≤ 2 := by nlinarith [sq_nonneg k]
  have alt : k=0 ∨ l=0 := by
    interval_cases k <;> interval_cases l <;> norm_num at circle <;> decide
  change w^4=1
  rcases alt with e|e
  · rw [e,Int.cast_zero] at hk
    have sq : w^2 = -1 := by linear_combination w*hk-prod
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]; norm_num
  · rw [e,Int.cast_zero] at hl
    have same := sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right (neg_ne_zero.mpr I_ne_zero))
    have sq : w^2 = 1 := by rw [pow_two]; exact (congrArg (w * ·) same).trans prod
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,one_pow]

theorem rotation_eighth_test (z : ℂ) (a b : ℚ)
    (hz : z^2=(a:ℂ)+(b:ℂ)*I) : (∃ k : ℕ, 0<k ∧ z^k=1) ↔ z^8=1 := by
  constructor
  · rintro ⟨k,hk,hkz⟩
    have hw : ((a:ℂ)+(b:ℂ)*I)^k=1 := by
      rw [← hz,← pow_mul,Nat.mul_comm,pow_mul,hkz,one_pow]
    have h4 := rational_rotation_four a b hk hw
    simpa only [← hz,← pow_mul] using h4
  · intro h
    exact ⟨8,by decide,h⟩

def complexRat (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

def rayNumerator (p q : ℚ × ℚ) : ℚ × ℚ :=
  (p.1*q.1+p.2*q.2, p.1*q.2-p.2*q.1)

def normalNumerator (p q : ℚ × ℚ) : ℚ × ℚ :=
  (p.1*q.1-p.2*q.2, p.1*q.2+p.2*q.1)

def lengthSquared (p : ℚ × ℚ) : ℚ := p.1^2+p.2^2

theorem complexRat_ray (p q : ℚ × ℚ) :
    complexRat (rayNumerator p q) = complexRat q * conj (complexRat p) := by
  apply Complex.ext <;>
    simp [complexRat,rayNumerator,Complex.mul_re,Complex.mul_im] <;> ring

theorem complexRat_normal (p q : ℚ × ℚ) :
    complexRat (normalNumerator p q) = complexRat q * complexRat p := by
  apply Complex.ext <;>
    simp [complexRat,normalNumerator,Complex.mul_re,Complex.mul_im] <;> ring

theorem rat_length (p : ℚ × ℚ) :
    (lengthSquared p : ℝ) = Complex.normSq (complexRat p) := by
  simp [lengthSquared,complexRat,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]

noncomputable def normalize (p : ℚ × ℚ) : ℂ :=
  complexRat p / (Real.sqrt (lengthSquared p : ℝ) : ℂ)

noncomputable def normalizedRatio (p q : ℚ × ℚ) : ℂ :=
  complexRat (rayNumerator p q) / (Real.sqrt ((lengthSquared p * lengthSquared q : ℚ) : ℝ) : ℂ)

theorem rotation_can_be_checked (p q : ℚ × ℚ)
    (hp : 0 < lengthSquared p) (hq : 0 < lengthSquared q) :
    (∃ k : ℕ, 0 < k ∧ normalizedRatio p q ^ k = 1) ↔ normalizedRatio p q ^ 8 = 1 := by
  let r := rayNumerator p q
  let d := lengthSquared p * lengthSquared q
  have hd : 0 < d := mul_pos hp hq
  have hs : (↑(Real.sqrt (d : ℝ)) : ℂ)^2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by exact_mod_cast hd.le)
  have hn : complexRat r ^ 2 = complexRat (normalNumerator r r) := by
    rw [complexRat_normal,pow_two]
  apply rotation_eighth_test _ ((normalNumerator r r).1/d) ((normalNumerator r r).2/d)
  change (complexRat r / (↑(Real.sqrt (d : ℝ)) : ℂ))^2 = _
  rw [div_pow,hs,hn]
  simp only [complexRat,Rat.cast_div]
  ring

end PolygonBase

namespace Polygon.RegistryCode

open PolygonBase
open Primrec RationalCode

abbrev RegistryScalar := ℤ × ℕ
abbrev RegistryVertex := RegistryScalar × RegistryScalar

def scalarCode (r : RegistryScalar) : Code :=
  match r.1 with
  | .ofNat n => (n,0,r.2)
  | .negSucc n => (0,n+1,r.2)

theorem scalarCode_correct (r : RegistryScalar) :
    RationalCode.value (scalarCode r) = (r.1 : ℚ)/(r.2+1:ℕ) := by
  rcases r with ⟨a,b⟩
  cases a <;> simp [scalarCode,RationalCode.value,denominator,Int.cast_negSucc,Nat.cast_succ]

theorem scalarCode_primrec : Primrec scalarCode := by
  have code : Primrec (fun p : RegistryScalar => Encodable.encode p.1) := Primrec.encode.comp fst
  have k := nat_div.comp code (const 2)
  have parity := nat_mod.comp code (const 2)
  have even := (Primrec.eq.comp parity (const 0)).decide
  apply (Primrec.cond even (pair k (pair (const 0) snd))
    (pair (const 0) (pair (succ.comp k) snd))).of_eq
  rintro ⟨a,b⟩
  cases a with
  | ofNat n =>
    have repr : Encodable.encode (Int.ofNat n) = 2*n := rfl
    change (bif decide (Encodable.encode (Int.ofNat n)%2 = 0)
      then (Encodable.encode (Int.ofNat n)/2,0,b)
      else (0,Encodable.encode (Int.ofNat n)/2+1,b)) = (n,0,b)
    rw [repr]
    have hmod : (2*n)%2 = 0 := by omega
    have hdiv : (2*n)/2 = n := by omega
    simp [hmod,hdiv]
  | negSucc n =>
    have repr : Encodable.encode (Int.negSucc n) = 2*n+1 := rfl
    have hmod : (2*n+1)%2 = 1 := by omega
    have hdiv : (2*n+1)/2 = n := by omega
    change (bif decide (Encodable.encode (Int.negSucc n)%2 = 0)
      then (Encodable.encode (Int.negSucc n)/2,0,b)
      else (0,Encodable.encode (Int.negSucc n)/2+1,b)) = (0,n+1,b)
    simp [repr,hmod,hdiv]

def encodeVertex (v : RegistryVertex) : Code × Code := (scalarCode v.1,scalarCode v.2)

def decodeVertex (v : Code × Code) : ℚ × ℚ :=
  (RationalCode.value v.1,RationalCode.value v.2)

noncomputable def registeredVertex (v : RegistryVertex) : RegistryPlane :=
  WithLp.toLp 2 ![(v.1.1 : ℝ) / ((v.1.2 : ℝ) + 1), (v.2.1 : ℝ) / ((v.2.2 : ℝ) + 1)]

theorem encodeVertex_primrec : Primrec encodeVertex :=
  pair (scalarCode_primrec.comp fst) (scalarCode_primrec.comp snd)

theorem encodeVertices_primrec : Primrec (List.map encodeVertex) :=
  list_map Primrec.id (encodeVertex_primrec.comp₂ Primrec₂.right)

theorem registeredVertex_correct (v : RegistryVertex) :
    planeCoordinate (registeredVertex v) = complexRat (decodeVertex (encodeVertex v)) := by
  rw [complexRat,decodeVertex,encodeVertex,scalarCode_correct,scalarCode_correct]
  have same := rational_vertex_coordinate ((v.1.1 : ℚ)/(v.1.2+1:ℕ)) ((v.2.1 : ℚ)/(v.2.2+1:ℕ))
  unfold registeredVertex
  push_cast at same ⊢
  exact same

end Polygon.RegistryCode

namespace Polygon

open Set Complex
open scoped ComplexConjugate

def RegularSplit {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) (P : Set X) : Prop :=
  ∃ A B : Set X, IsConnected A ∧ IsConnected B ∧
    (interior A).Nonempty ∧ (interior B).Nonempty ∧ closure (interior A) = A ∧
    closure (interior B) = B ∧ A ∪ B = P ∧ Disjoint (interior A) (interior B) ∧ g '' A = B

theorem regularSplit_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (g : X ≃ₜ X) (P : Set X) (split : RegularSplit g P) :
    RegularSplit ((h.symm.trans g).trans h) (h '' P) := by
  obtain ⟨A,B,connectedA,connectedB,plusA,plusB,regA,regB,cover,disjoint,transport⟩ := split
  refine ⟨h '' A,h '' B,connectedA.image h h.continuous.continuousOn,
    connectedB.image h h.continuous.continuousOn,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← h.image_interior]
    exact plusA.image h
  · rw [← h.image_interior]
    exact plusB.image h
  · rw [← h.image_interior,← h.image_closure,regA]
  · rw [← h.image_interior,← h.image_closure,regB]
  · rw [← image_union,cover]
  · rw [← h.image_interior,← h.image_interior]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have same : y = x := h.injective eq
    subst y
    exact Set.disjoint_left.mp disjoint hx hy
  · have eq : (fun x => ((h.symm.trans g).trans h) (h x)) = (fun x => h (g x)) := by
      funext x
      simp
    rw [image_image,eq,← image_image,transport]

noncomputable def directMotion (u : Circle) (b : ℂ) : ℂ ≃ᵢ ℂ :=
  (rotation u).toIsometryEquiv.trans (IsometryEquiv.addRight b)

noncomputable def reversingMotion (u : Circle) (b : ℂ) : ℂ ≃ᵢ ℂ :=
  Complex.conjLIE.toIsometryEquiv.trans (directMotion u b)

@[simp] theorem directMotion_apply (u : Circle) (b z : ℂ) :
    directMotion u b z = (u:ℂ)*z+b := by simp [directMotion]

@[simp] theorem reversingMotion_apply (u : Circle) (b z : ℂ) :
    reversingMotion u b z = (u:ℂ)*conj z+b := by simp [reversingMotion]

noncomputable def planeAsComplex : (PlaneCoord) ≃ₜ ℂ :=
  Complex.equivRealProdCLM.symm.toHomeomorph

@[simp] theorem planeAsComplex_apply (p : PlaneCoord) :
    planeAsComplex p = ⟨p.1,p.2⟩ := by
  change Complex.equivRealProdCLM.symm p = _
  rw [Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp

end Polygon

namespace PolygonBase

theorem supporting_pair_after_perturbation {E : Type*} (points : Finset E)
    (u v : E → ℝ) (p x : E) (hs : ∀ a ∈ points, u a ≤ u p)
    (outside : u p < u x) (level : v x = v p)
    (transverse : ∃ a ∈ points, v p < v a) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ q ∈ points,
      p ≠ q ∧ u q + t*v q = u p + t*v p ∧
        (∀ a ∈ points, u a + t*v a ≤ u p + t*v p) ∧ u p + t*v p < u x + t*v x := by
  classical
  let eligible := points.filter fun a => v p < v a
  let ratio := fun a => (u p-u a)/(v a-v p)
  let values := eligible.image ratio
  have hne : values.Nonempty := by
    obtain ⟨a,ha,hv⟩ := transverse
    exact ⟨ratio a,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hv⟩,rfl⟩⟩
  let t := values.min' hne
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp (values.min'_mem hne)
  have hq' := Finset.mem_filter.mp hq
  have ht : 0 ≤ t := by
    change ratio q = t at he
    rw [← he]
    exact div_nonneg (sub_nonneg.mpr (hs q hq'.1)) (sub_nonneg.mpr hq'.2.le)
  refine ⟨t,ht,q,hq'.1,ne_of_apply_ne v hq'.2.ne,?_,?_,?_⟩
  · have hh := (div_eq_iff (sub_ne_zero.mpr hq'.2.ne')).mp he
    linarith only [hh]
  · intro a ha
    by_cases h : v p < v a
    · have hm : ratio a ∈ values := Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,rfl⟩
      have hh := (le_div_iff₀ (sub_pos.mpr h)).mp (values.min'_le (ratio a) hm)
      linarith only [hh]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h) ht
      linarith only [hh,hs a ha]
  · simpa only [level,add_lt_add_iff_right] using outside

end PolygonBase

namespace PolygonBase

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hull_iff_two_point_supports (points : Finset E) (hn : points.Nonempty) (x : E)
    (transverse : ∀ p ∈ points, p ≠ x → ∃ v : E →L[ℝ] ℝ, v x = v p ∧
      ∃ a ∈ points, v p < v a) :
    x ∈ convexHull ℝ (↑points : Set E) ↔
      ∀ (f : E →L[ℝ] ℝ), ∀ p ∈ points, ∀ q ∈ points, p ≠ q → f q = f p →
        (∀ a ∈ points, f a ≤ f p) → f x ≤ f p := by
  constructor
  · intro hx f p _ _ _ _ _ h
    exact mem_convexHull_iff.mp hx _ h (convex_halfSpace_le f.toLinearMap.isLinear (f p))
  · intro hall
    by_contra hx
    have hc := (points.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨u,y,hu,hy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hx
    obtain ⟨p,hp,hmax⟩ := points.exists_max_image u hn
    have hstrict : u p < u x := (hu p (subset_convexHull ℝ _ hp)).trans hy
    have hpx : p ≠ x := fun h => (lt_irrefl _) (h ▸ hstrict)
    obtain ⟨v,hv,htrans⟩ := transverse p hp hpx
    obtain ⟨t,_,q,hq,hpq,heq,hs,hsep⟩ := supporting_pair_after_perturbation points u v p x
      hmax hstrict hv htrans
    exact hsep.not_ge (hall (u+t • v) p hp q hq hpq heq hs)

end PolygonBase

namespace PolygonBase

open Set Complex

noncomputable def normalForm (d : ℂ) : ℂ →L[ℝ] ℝ :=
  d.re • Complex.imCLM - d.im • Complex.reCLM

@[simp] theorem normalForm_apply (d z : ℂ) : normalForm d z = d.re*z.im-d.im*z.re := by
  simp [normalForm]

private theorem normalForm_parallel {d a b : ℂ} (hd : d ≠ 0)
    (ha : normalForm d a = 0) (hb : normalForm d b = 0) : normalForm a b = 0 := by
  have hre : d.re * normalForm a b = 0 := by
    calc
      _ = a.re * normalForm d b - b.re * normalForm d a := by simp; ring
      _ = 0 := by simp only [ha,hb,mul_zero,sub_self]
  have him : d.im * normalForm a b = 0 := by
    calc
      _ = a.im * normalForm d b - b.im * normalForm d a := by simp; ring
      _ = 0 := by simp only [ha,hb,mul_zero,sub_self]
  rcases mul_eq_zero.mp hre with r | h
  · rcases mul_eq_zero.mp him with i | h
    · exact (hd (Complex.ext (by simpa using r) (by simpa using i))).elim
    · exact h
  · exact h

private theorem transverse_of_noncollinear (points : Finset ℂ) {p x : ℂ} (hx : p ≠ x)
    {a b c : ℂ} (ha : a ∈ points) (hb : b ∈ points) (hc : c ∈ points)
    (independent : normalForm (b-a) (c-a) ≠ 0) :
    ∃ v : ℂ →L[ℝ] ℝ, v x = v p ∧ ∃ w ∈ points, v p < v w := by
  let v := normalForm (x-p)
  have level : v x = v p := by unfold v; simp [sub_re,sub_im]; ring
  have hne : ∃ w ∈ points, v w ≠ v p := by
    by_contra h
    push Not at h
    have hba : v (b-a) = 0 := by rw [map_sub,h b hb,h a ha,sub_self]
    have hca : v (c-a) = 0 := by rw [map_sub,h c hc,h a ha,sub_self]
    exact independent (normalForm_parallel (sub_ne_zero.mpr hx.symm) hba hca)
  obtain ⟨w,hw,hn⟩ := hne
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨-v,by simpa using level, w,hw,by simpa using neg_lt_neg h⟩
  · exact ⟨v,level,w,hw,h⟩

private theorem real_linear_value (f : ℂ →L[ℝ] ℝ) (z : ℂ) :
    f z = z.re * f 1 + z.im * f I := by
  have h : z.re • (1 : ℂ) + z.im • I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  calc
    f z = f (z.re • (1 : ℂ) + z.im • I) := congrArg f h.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

private theorem line_normal_proportional (f : ℂ →L[ℝ] ℝ) {d : ℂ} (hd : d ≠ 0)
    (hz : f d = 0) : ∃ k : ℝ, ∀ z, f z = k * normalForm d z := by
  rw [real_linear_value] at hz
  by_cases h : d.re = 0
  · have hi : d.im ≠ 0 := fun h' => hd (Complex.ext (by simpa using h) (by simpa using h'))
    have hj : f I = 0 := (mul_eq_zero.mp (by simpa [h] using hz)).resolve_left hi
    refine ⟨-(f 1)/d.im,fun z => ?_⟩
    rw [real_linear_value,normalForm_apply,h,hj]
    field_simp
    ring
  · refine ⟨f I/d.re,fun z => ?_⟩
    rw [real_linear_value,normalForm_apply]
    field_simp
    linear_combination z.re * hz

theorem complex_hull_iff_pair_halfplanes (points : Finset ℂ) {a b c : ℂ}
    (ha : a ∈ points) (hb : b ∈ points) (hc : c ∈ points)
    (independent : normalForm (b-a) (c-a) ≠ 0) (x : ℂ) :
    x ∈ convexHull ℝ (↑points : Set ℂ) ↔ ∀ p ∈ points, ∀ q ∈ points,
      (∀ w ∈ points, normalForm (q-p) (w-p) ≤ 0) → normalForm (q-p) (x-p) ≤ 0 := by
  have hplane := hull_iff_two_point_supports points ⟨a,ha⟩ x
    (fun _ _ hp => transverse_of_noncollinear points hp ha hb hc independent)
  constructor
  · intro hx p hp q hq h
    by_cases hqp : p = q
    · simp [← hqp,normalForm_apply]
    let f := normalForm (q-p)
    have he : f q = f p := by unfold f; simp [sub_re,sub_im]; ring
    have hmax (w : ℂ) (hw : w ∈ points) : f w ≤ f p := by
      have hh := h w hw
      change f (w-p) ≤ 0 at hh
      simpa [map_sub,sub_nonpos] using hh
    change f (x-p) ≤ 0
    rw [map_sub,sub_nonpos]
    exact hplane.mp hx f p hp q hq hqp he hmax
  · intro hh
    apply hplane.mpr
    intro f p hp q hq hne heq hmax
    have hd : q-p ≠ 0 := sub_ne_zero.mpr hne.symm
    obtain ⟨k,hk⟩ := line_normal_proportional f hd (by simp [map_sub,heq])
    by_cases hpos : 0 < k
    · have hside (w : ℂ) (hw : w ∈ points) : normalForm (q-p) (w-p) ≤ 0 := by
        have hpw : f (w-p) ≤ 0 := by simpa [map_sub,sub_nonpos] using hmax w hw
        rw [hk] at hpw
        exact nonpos_of_mul_nonpos_right hpw hpos
      have hfin := mul_nonpos_of_nonneg_of_nonpos hpos.le (hh p hp q hq hside)
      rw [← hk, map_sub,sub_nonpos] at hfin
      exact hfin
    · obtain hneg | rfl := lt_or_eq_of_le (not_lt.mp hpos)
      · have hform (w : ℂ) : f (w-q) = (-k) * normalForm (p-q) (w-q) := by
          rw [hk (w-q)]
          simp [sub_re,sub_im]
          ring
        have hside (w : ℂ) (hw : w ∈ points) : normalForm (p-q) (w-q) ≤ 0 := by
          have hpw : f (w-q) ≤ 0 := by simpa [map_sub,sub_nonpos,heq] using hmax w hw
          rw [hform] at hpw
          exact nonpos_of_mul_nonpos_right hpw (neg_pos.mpr hneg)
        have hfin := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hneg.le) (hh q hq p hp hside)
        rw [← hform,map_sub,sub_nonpos,heq] at hfin
        exact hfin
      · simp [hk x,hk p]

end PolygonBase

namespace Polygon

open Complex Set PolygonBase

private theorem full_of_two_displacements {s : Set ℂ} {a b c : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : normalForm (b-a) (c-a) ≠ 0) :
    (interior (convexHull ℝ s)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  intro z _
  let K := affineSpan ℝ s
  have aK : a ∈ K := subset_affineSpan ℝ s ha
  have bK : b ∈ K := subset_affineSpan ℝ s hb
  have cK : c ∈ K := subset_affineSpan ℝ s hc
  let v := b-a
  let w := c-a
  let y := z-a
  have vK : v ∈ K.direction := AffineSubspace.vsub_mem_direction bK aK
  have wK : w ∈ K.direction := AffineSubspace.vsub_mem_direction cK aK
  let den := normalForm v w
  have nonzero : den ≠ 0 := hd
  let f := normalForm y w / den
  let g := normalForm v y / den
  have sumK : f • v+g • w ∈ K.direction :=
    K.direction.add_mem (K.direction.smul_mem f vK) (K.direction.smul_mem g wK)
  have coords : f • v + g • w = y := by
    apply Complex.ext
    all_goals
      simp [f,g]
      field_simp [nonzero]
      unfold den
      simp only [normalForm_apply]
      ring
  have hz := AffineSubspace.vadd_mem_of_mem_direction sumK aK
  change (f • v+g • w)+a ∈ K at hz
  rwa [coords,show y+a=z by simp [y]] at hz

theorem hull_interior_iff_noncollinear (s : Set ℂ) :
    (interior (convexHull ℝ s)).Nonempty ↔
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, normalForm (b-a) (c-a) ≠ 0 := by
  refine ⟨?_,?_⟩
  · intro full
    by_contra! noTriple
    have span := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp full
    obtain ⟨a,ha⟩ : s.Nonempty := by
      by_contra! empty
      exact full.ne_empty (by simp [empty])
    have force (d : ℂ) (line : ∀ z ∈ s, normalForm d (z-a) = 0) : d = 0 := by
      let f := normalForm d
      have eq : f.toLinearMap.toAffineMap = AffineMap.const ℝ ℂ (f a) := by
        apply AffineMap.ext_on span
        intro z hz
        change f z = f a
        exact sub_eq_zero.mp (by simpa only [map_sub] using line z hz)
      have same (z : ℂ) : f z = f a := DFunLike.congr_fun eq z
      have val : f (d*I) = normSq d := by simp [f,Complex.normSq_apply]
      exact normSq_eq_zero.mp (val.symm.trans ((same _).trans ((same 0).symm.trans (map_zero f))))
    apply (one_ne_zero : (1:ℂ) ≠ 0)
    exact force 1 (fun b hb => by rw [force (b-a) (noTriple a ha b hb),map_zero])
  · rintro ⟨a,ha,b,hb,c,hc,independent⟩
    exact full_of_two_displacements ha hb hc independent

end Polygon

namespace Polygon.FieldCode

open PolygonBase QuadraticCode Primrec
open RationalCode (Code denominator)

def ratReciprocal (x : Code) : Code :=
  if x.2.1 < x.1 then (denominator x,0,x.1-x.2.1-1)
  else if x.1 < x.2.1 then (0,denominator x,x.2.1-x.1-1)
  else zeroRat

theorem ratReciprocal_correct (x : Code) :
    RationalCode.value (ratReciprocal x) = (RationalCode.value x)⁻¹ := by
  unfold ratReciprocal
  split
  next positive =>
    have denomEq : x.1-x.2.1-1+1 = x.1-x.2.1 := by omega
    change ((denominator x : ℚ)-0) / ((x.1-x.2.1-1+1:ℕ):ℚ) =
      (((x.1:ℚ) - x.2.1) / denominator x)⁻¹
    rw [denomEq,Nat.cast_sub positive.le,sub_zero,inv_div]
  next notPositive =>
    split
    next negative =>
      have denomEq : x.2.1-x.1-1+1 = x.2.1-x.1 := by omega
      change (0-(denominator x : ℚ)) / ((x.2.1-x.1-1+1:ℕ):ℚ) =
        (((x.1:ℚ) - x.2.1) / denominator x)⁻¹
      rw [denomEq,Nat.cast_sub negative.le,zero_sub,inv_div,neg_div]
      rw [← div_neg,neg_sub]
    next notNegative =>
      have same : x.1 = x.2.1 := by omega
      simp [RationalCode.value,zeroRat,denominator,same]

set_option maxHeartbeats 1000000 in
theorem ratReciprocal_primrec : Primrec ratReciprocal := by
  have numP : Primrec (fun x : Code => x.1) := fst
  have numN : Primrec (fun x : Code => x.2.1) := fst.comp snd
  have den : Primrec denominator := succ.comp (snd.comp snd)
  have pos := (nat_lt.comp numN numP).decide
  have neg := (nat_lt.comp numP numN).decide
  have sub (a b : Code → ℕ) (ha : Primrec a) (hb : Primrec b) :
      Primrec (fun x => a x - b x - 1) := nat_sub.comp (nat_sub.comp ha hb) (const 1)
  refine (Primrec.cond pos (pair den (pair (const 0) (sub _ _ numP numN)))
    (Primrec.cond neg (pair (const 0) (pair den (sub _ _ numN numP))) (const zeroRat))).of_eq ?_
  intro x
  by_cases h : x.2.1 < x.1
  · simp [ratReciprocal,h]
  · by_cases h' : x.1 < x.2.1 <;> simp [ratReciprocal,h,h']

def normalizeCode (d : ℕ) (u : Coefficients) : Coefficients :=
  if d.sqrt*d.sqrt = d then (RationalCode.add u.1 (RationalCode.multiply u.2 (natRat d.sqrt)),zeroRat)
  else u

def normCode (d : ℕ) (u : Coefficients) : Code :=
  RationalCode.add (RationalCode.multiply u.1 u.1)
    (RationalCode.negate (RationalCode.multiply (natRat d) (RationalCode.multiply u.2 u.2)))

def inverseCode (d : ℕ) (u : Coefficients) : Coefficients :=
  let v := normalizeCode d u
  let inv := ratReciprocal (normCode d v)
  (RationalCode.multiply v.1 inv,RationalCode.multiply (RationalCode.negate v.2) inv)

private theorem normalize_value (d : ℕ) (u : Coefficients) :
    value d (normalizeCode d u) = value d u := by
  unfold normalizeCode
  split
  next h =>
    have hs : Real.sqrt (d : ℝ) = (d.sqrt : ℝ) := by
      have hd : (d.sqrt : ℝ) * (d.sqrt : ℝ) = d := by exact_mod_cast h
      rw [← hd, Real.sqrt_mul_self (by positivity)]
    have z : RationalCode.value zeroRat = 0 := natRat_correct 0
    simp [value, Quadratic.value, ratPair, RationalCode.add_correct, RationalCode.multiply_correct,
      natRat_correct, z, hs]
  next _ => rfl

theorem inverseCode_correct (d : ℕ) (u : Coefficients) (hnz : value d u ≠ 0) :
    value d (inverseCode d u) = (value d u)⁻¹ := by
  let v := normalizeCode d u
  let w : Coefficients := (v.1,RationalCode.negate v.2)
  let a : ℝ := RationalCode.value v.1
  let b : ℝ := RationalCode.value v.2
  have direct : value d v = a + b*Real.sqrt d := rfl
  have conjugate : value d w = a - b*Real.sqrt d := by
    simp only [w, value, Quadratic.value, ratPair, RationalCode.negate_correct, Rat.cast_neg, a, b]
    ring
  have same : value d v = value d u := normalize_value _ _
  have nonzero : value d w ≠ 0 := by
    intro hz
    rw [conjugate] at hz
    by_cases h : d.sqrt*d.sqrt = d
    · have bz : b = 0 := by
        have z : RationalCode.value zeroRat = 0 := natRat_correct 0
        simp [b, v, normalizeCode, h, z]
      apply hnz
      rw [← same, direct]
      simpa [bz] using hz
    · have bz : b ≠ 0 := by
        intro eq
        apply hnz
        rw [← same, direct]
        simpa [eq] using hz
      have soluble : ((RationalCode.value v.1 / RationalCode.value v.2 : ℚ) : ℝ) = Real.sqrt d := by
        rw [Rat.cast_div, div_eq_iff bz, mul_comm]
        exact sub_eq_zero.mp hz
      have nonsquare : ¬ IsSquare d := by
        rintro ⟨k,rfl⟩
        exact h (by simp)
      exact (irrational_sqrt_natCast_iff.mpr nonsquare) ⟨_,soluble⟩
  have product : (RationalCode.value (normCode d v) : ℝ) = value d v * value d w := by
    rw [direct, conjugate]
    simp only [normCode, RationalCode.add_correct, RationalCode.multiply_correct, RationalCode.negate_correct,
      natRat_correct, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast]
    linear_combination (RationalCode.value v.2 : ℝ)^2 * Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
  have factor : value d (inverseCode d u) = value d w * (RationalCode.value (normCode d v) : ℝ)⁻¹ := by
    change value d (RationalCode.multiply v.1 (ratReciprocal (normCode d v)),
      RationalCode.multiply (RationalCode.negate v.2) (ratReciprocal (normCode d v))) = _
    simp only [value, Quadratic.value, ratPair, w, RationalCode.multiply_correct, ratReciprocal_correct,
      Rat.cast_mul, Rat.cast_inv]
    ring
  rw [factor, product, same]
  field_simp [hnz, nonzero]

set_option maxHeartbeats 1000000 in
private theorem natRat_primitive : Primrec natRat := pair Primrec.id (const (0,0))

set_option maxHeartbeats 1000000 in
private theorem ratNegate_primitive : Primrec RationalCode.negate := RationalCode.negate_primrec

set_option maxHeartbeats 1000000 in
private theorem normalizeCode_primrec : Primrec₂ normalizeCode := by
  let T := ℕ × Coefficients
  have d : Primrec (fun z : T => z.1) := fst
  have s := Primrec.nat_sqrt.comp d
  have u : Primrec (fun z : T => z.2) := snd
  have a := fst.comp u
  have b := snd.comp u
  have test := (Primrec.eq.comp (nat_mul.comp s s) d).decide
  have out := pair (RationalCode.add_primrec.comp a
      (RationalCode.multiply_primrec.comp b (natRat_primitive.comp s))) (const zeroRat)
  apply ((Primrec.cond test out u).to₂).of_eq
  intro r c
  by_cases h : r.sqrt*r.sqrt = r <;> simp [normalizeCode,h]

set_option maxHeartbeats 1000000 in
private theorem normCode_primrec : Primrec₂ normCode := by
  let T := ℕ × Coefficients
  let a := (fst : Primrec Prod.fst).comp (snd : Primrec (fun z : T => z.2))
  let b := (snd : Primrec Prod.snd).comp (snd : Primrec (fun z : T => z.2))
  have nd := natRat_primitive.comp (fst : Primrec (fun z : T => z.1))
  let mul := RationalCode.multiply_primrec
  exact (RationalCode.add_primrec.comp (mul.comp a a)
    (ratNegate_primitive.comp (mul.comp nd (mul.comp b b)))).to₂

set_option maxHeartbeats 1000000 in
theorem inverseCode_primrec : Primrec₂ inverseCode := by
  let T := ℕ × Coefficients
  have v : Primrec (fun z : T => normalizeCode z.1 z.2) := normalizeCode_primrec
  have inv := ratReciprocal_primrec.comp (normCode_primrec.comp fst v)
  exact (pair (RationalCode.multiply_primrec.comp (fst.comp v) inv)
    (RationalCode.multiply_primrec.comp (ratNegate_primitive.comp (snd.comp v)) inv)).to₂

def sqrtCode (r : Code) : ℕ × Coefficients :=
  ( (r.1-r.2.1)*denominator r, (zeroRat,ratReciprocal (natRat (denominator r))) )

theorem sqrtCode_correct (r : Code) (positive : 0 < RationalCode.value r) :
    value (sqrtCode r).1 (sqrtCode r).2 = Real.sqrt (RationalCode.value r : ℝ) := by
  have denomPos : 0 < (denominator r : ℚ) := by unfold denominator; positivity
  have posDiff : 0 < (r.1 : ℚ)-r.2.1 := by
    unfold RationalCode.value at positive
    exact (div_pos_iff_of_pos_right denomPos).mp positive
  have order : r.2.1 ≤ r.1 := by exact_mod_cast ((sub_pos.mp posDiff).le : (r.2.1 : ℚ) ≤ r.1)
  have castDenPos : 0 < (denominator r : ℝ) := by exact_mod_cast denomPos
  have input : (RationalCode.value r : ℝ) = ((r.1:ℝ)-r.2.1)/(denominator r:ℝ) := by
    unfold RationalCode.value
    push_cast
    rfl
  have den : ((RationalCode.value (ratReciprocal (natRat (denominator r)))) : ℝ) =
      (denominator r : ℝ)⁻¹ := by
    rw [ratReciprocal_correct,natRat_correct,Rat.cast_inv,Rat.cast_natCast]
  have hdiff : 0 ≤ (r.1 : ℝ)-r.2.1 := by exact_mod_cast posDiff.le
  have lhs : value (sqrtCode r).1 (sqrtCode r).2 =
      (denominator r : ℝ)⁻¹ * Real.sqrt (((r.1:ℝ)-r.2.1)*denominator r) := by
    simp only [value,sqrtCode,Quadratic.value,ratPair,Nat.cast_mul,Nat.cast_sub order,den]
    have zero : RationalCode.value zeroRat = 0 := by simp [zeroRat,RationalCode.value]
    rw [zero,Rat.cast_zero,zero_add,mul_comm]
  rw [lhs,input,Real.sqrt_mul hdiff,Real.sqrt_div hdiff]
  have s := (Real.sqrt_pos.mpr castDenPos).ne'
  have sq := Real.sq_sqrt castDenPos.le
  rw [← sq]
  have sqrtEq : Real.sqrt (Real.sqrt (denominator r : ℝ) ^ 2) = Real.sqrt (denominator r : ℝ) := by
    rw [sq]
  rw [sqrtEq]
  field_simp

theorem sqrtCode_primrec : Primrec sqrtCode := by
  have neg : Primrec (fun x : Code => x.2.1) := fst.comp snd
  have den : Primrec denominator := succ.comp (snd.comp snd)
  have makeNat : Primrec natRat := pair Primrec.id (const (0,0))
  exact pair (nat_mul.comp (nat_sub.comp fst neg) den)
    (pair (const zeroRat) (ratReciprocal_primrec.comp (makeNat.comp den)))

end Polygon.FieldCode

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode FieldCode Primrec

abbrev RatPointCode := RationalCode.Code × RationalCode.Code

def decodeRatPoint (p : RatPointCode) : ℚ × ℚ :=
  (RationalCode.value p.1, RationalCode.value p.2)

private def squaredLength (p : RatPointCode) : RationalCode.Code :=
  RationalCode.add (RationalCode.multiply p.1 p.1) (RationalCode.multiply p.2 p.2)

private def codedRayNumerator (p q : RatPointCode) : RatPointCode :=
  (RationalCode.add (RationalCode.multiply p.1 q.1) (RationalCode.multiply p.2 q.2),
   RationalCode.add (RationalCode.multiply p.1 q.2)
     (RationalCode.negate (RationalCode.multiply p.2 q.1)))

private theorem squaredLength_correct (p : RatPointCode) :
    RationalCode.value (squaredLength p) = lengthSquared (decodeRatPoint p) := by
  simp [squaredLength, lengthSquared, decodeRatPoint, pow_two, RationalCode.add_correct,
    RationalCode.multiply_correct]

private theorem codedRayNumerator_correct (p q : RatPointCode) :
    decodeRatPoint (codedRayNumerator p q) = rayNumerator (decodeRatPoint p) (decodeRatPoint q) := by
  simp [decodeRatPoint, codedRayNumerator, rayNumerator, RationalCode.add_correct,
    RationalCode.multiply_correct, RationalCode.negate_correct, sub_eq_add_neg]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem ratNegatePrimrecRayCode : Primrec RationalCode.negate := RationalCode.negate_primrec

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem squaredLength_primrec : Primrec squaredLength :=
  RationalCode.add_primrec.comp (RationalCode.multiply_primrec.comp fst fst)
    (RationalCode.multiply_primrec.comp snd snd)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem codedRayNumerator_primrec : Primrec₂ codedRayNumerator := by
  let T := RatPointCode × RatPointCode
  have px : Primrec (fun z : T => z.1.1) := fst.comp fst
  have py : Primrec (fun z : T => z.1.2) := snd.comp fst
  have qx : Primrec (fun z : T => z.2.1) := fst.comp snd
  have qy : Primrec (fun z : T => z.2.2) := snd.comp snd
  let mul := RationalCode.multiply_primrec
  let add := RationalCode.add_primrec
  exact (pair (add.comp (mul.comp px qx) (mul.comp py qy))
    (add.comp (mul.comp px qy) (ratNegatePrimrecRayCode.comp (mul.comp py qx)))).to₂

private def scaleCoefficient (x : RationalCode.Code) (c : Coefficients) : Coefficients :=
  (RationalCode.multiply x c.1, RationalCode.multiply x c.2)

private theorem scaleCoefficient_correct (d : ℕ) (x : RationalCode.Code) (c : Coefficients) :
    value d (scaleCoefficient x c) = (RationalCode.value x : ℝ) * value d c := by
  simp only [scaleCoefficient, value, Quadratic.value, ratPair, RationalCode.multiply_correct,
    Rat.cast_mul]
  ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem scaleCoefficient_primrec : Primrec₂ scaleCoefficient :=
  (pair (RationalCode.multiply_primrec.comp fst (fst.comp snd))
    (RationalCode.multiply_primrec.comp fst (snd.comp snd))).to₂

def rayCoefficient (p q : RatPointCode) : ℕ × (Coefficients × Coefficients) :=
  let (d,s) := sqrtCode (ratReciprocal
    (RationalCode.multiply (squaredLength p) (squaredLength q)))
  let r := codedRayNumerator p q
  (d,(scaleCoefficient r.1 s, scaleCoefficient r.2 s))

noncomputable def evalCoefficient (d : ℕ) (u : Coefficients × Coefficients) : ℂ :=
  ⟨value d u.1, value d u.2⟩

private theorem complexRat_coordinates (p : ℚ × ℚ) :
    complexRat p = ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [complexRat, Complex.mul_re, Complex.mul_im]

theorem rayCoefficient_correct (p q : RatPointCode)
    (hp : 0 < lengthSquared (decodeRatPoint p)) (hq : 0 < lengthSquared (decodeRatPoint q)) :
    evalCoefficient (rayCoefficient p q).1 (rayCoefficient p q).2 =
      normalizedRatio (decodeRatPoint p) (decodeRatPoint q) := by
  let n := RationalCode.multiply (squaredLength p) (squaredLength q)
  have nValue : RationalCode.value n =
      lengthSquared (decodeRatPoint p) * lengthSquared (decodeRatPoint q) := by
    simp only [n, RationalCode.multiply_correct, squaredLength_correct]
  have h : 0 < RationalCode.value (ratReciprocal n) := by
    rw [ratReciprocal_correct, nValue]
    exact inv_pos.mpr (mul_pos hp hq)
  have scale : value (sqrtCode (ratReciprocal n)).1 (sqrtCode (ratReciprocal n)).2 =
      (Real.sqrt ((lengthSquared (decodeRatPoint p) * lengthSquared (decodeRatPoint q) : ℚ) : ℝ))⁻¹ := by
    rw [sqrtCode_correct _ h, ratReciprocal_correct, Rat.cast_inv, Real.sqrt_inv, nValue]
  let c := sqrtCode (ratReciprocal n)
  let r := codedRayNumerator p q
  change (⟨value c.1 (scaleCoefficient r.1 c.2), value c.1 (scaleCoefficient r.2 c.2)⟩ : ℂ) = _
  simp only [scaleCoefficient_correct, show value c.1 c.2 = _ from scale, ← div_eq_mul_inv]
  rw [normalizedRatio, complexRat_coordinates, ← codedRayNumerator_correct p q]
  apply Complex.ext <;> simp [decodeRatPoint, r]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem rayCoefficient_primrec : Primrec₂ rayCoefficient := by
  let T := RatPointCode × RatPointCode
  have pr : Primrec (fun z : T => z.1) := fst
  have qr : Primrec (fun z : T => z.2) := snd
  have len := RationalCode.multiply_primrec.comp (squaredLength_primrec.comp pr)
    (squaredLength_primrec.comp qr)
  have s := sqrtCode_primrec.comp (ratReciprocal_primrec.comp len)
  have r := codedRayNumerator_primrec.comp pr qr
  exact (pair (fst.comp s) (pair (scaleCoefficient_primrec.comp (fst.comp r) (snd.comp s))
    (scaleCoefficient_primrec.comp (snd.comp r) (snd.comp s)))).to₂

private def liftRatRayCode (r : RationalCode.Code) : Coefficients := (r,zeroRat)

private theorem liftRat_correct (d : ℕ) (r : RationalCode.Code) :
    value d (liftRatRayCode r) = (RationalCode.value r : ℝ) := by
  simp [liftRatRayCode, value, Quadratic.value, ratPair, zeroRat, RationalCode.value]

abbrev RotationPlacement := ℕ × (Coefficients × Coefficients) × RatPointCode × RatPointCode

def placeRotation (input : RotationPlacement) : Motion :=
  let (d,u,a,b) := input
  let xrow := (u.1,negate u.2)
  let yrow := (u.2,u.1)
  let start := (liftRatRayCode a.1,liftRatRayCode a.2)
  ((xrow.1,xrow.2,add (liftRatRayCode b.1) (negate (dot d xrow start))),
   (yrow.1,yrow.2,add (liftRatRayCode b.2) (negate (dot d yrow start))))

theorem placeRotation_correct (d : ℕ) (u : Coefficients × Coefficients)
    (a b : RatPointCode) (z : PlaneCoord) :
    let w := evalMotion d (placeRotation (d,u,a,b)) z
    (⟨w.1,w.2⟩ : ℂ) = evalCoefficient d u * ((⟨z.1,z.2⟩ : ℂ) -
      complexRat (decodeRatPoint a)) + complexRat (decodeRatPoint b) := by
  rw [complexRat_coordinates, complexRat_coordinates]
  apply Complex.ext <;>
    simp only [evalMotion, evalForm, placeRotation, evalCoefficient, dot, value_add, value_negate,
      value_multiply, liftRat_correct, decodeRatPoint, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem placeRotation_primrec : Primrec placeRotation := by
  let T := RotationPlacement
  have d : Primrec (fun z : T => z.1) := fst
  have u : Primrec (fun z : T => z.2.1) := fst.comp snd
  have a : Primrec (fun z : T => z.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun z : T => z.2.2.2) := snd.comp (snd.comp snd)
  have lift : Primrec liftRatRayCode := pair Primrec.id (const zeroRat)
  have start : Primrec (fun z : T => (liftRatRayCode z.2.2.1.1,liftRatRayCode z.2.2.1.2)) :=
    pair (lift.comp (fst.comp a)) (lift.comp (snd.comp a))
  have form (x y : T → Coefficients) (target : T → RationalCode.Code)
      (px : Primrec x) (py : Primrec y) (pt : Primrec target) :
      Primrec (fun z : T => (x z,y z,add (liftRatRayCode (target z)) (negate (dot z.1 (x z,y z)
        (liftRatRayCode z.2.2.1.1,liftRatRayCode z.2.2.1.2))))) := by
    have weight := pair px py
    have ev := _root_.Polygon.CodedMotion.primrec_dot d weight start
    have negEv := Primrec.comp _root_.Polygon.CodedMotion.codeNegatePrimrec ev
    exact pair px (pair py (_root_.Polygon.CodedMotion.codeAddPrimrec.comp (lift.comp pt) negEv))
  have c := fst.comp u
  have s := snd.comp u
  have ns := Primrec.comp _root_.Polygon.CodedMotion.codeNegatePrimrec s
  exact (pair (form _ _ _ c ns (fst.comp b)) (form _ _ _ s c (snd.comp b))).of_eq (by
    rintro ⟨d,u,a,b⟩
    rfl)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

noncomputable def rowGap (d : ℕ) (r : SignRow) (z : PlaneCoord) : ℝ :=
  value d r.2.2.1 - (value d r.1*z.1 + value d r.2.1*z.2)

private theorem signRow_holds (d : ℕ) (b : Bool) (r : SignRow) (z : PlaneCoord) :
    (rowConstraint d (signRow b r)).1 z < (rowConstraint d (signRow b r)).2 ↔
      if b then 0 < rowGap d r z else rowGap d r z < 0 := by
  cases b with
  | false =>
    change value d (negate r.1)*z.1 + value d (negate r.2.1)*z.2 < value d (negate r.2.2.1) ↔
      value d r.2.2.1 - (value d r.1*z.1 + value d r.2.1*z.2) < 0
    rw [value_negate,value_negate,value_negate]
    constructor <;> intro h <;> linarith
  | true =>
    change value d r.1*z.1 + value d r.2.1*z.2 < value d r.2.2.1 ↔
      0 < value d r.2.2.1 - (value d r.1*z.1 + value d r.2.1*z.2)
    exact sub_pos.symm

theorem mem_signedRegion (d : ℕ) (rows : Rows) (m : List Bool) (z : PlaneCoord) :
    z ∈ openRegion d (signedRows rows m) ↔
      ∀ j : Fin rows.length, if maskAt m j then 0 < rowGap d rows[j] z else rowGap d rows[j] z < 0 := by
  simp only [openRegion,strictCell,Set.mem_ofPred_eq,List.mem_map,signedRows,List.mem_range]
  constructor
  · intro all ⟨j,hj⟩
    apply (signRow_holds d (maskAt m j) rows[j] z).mp
    have h := all _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] using h
  · rintro all _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    have h := (signRow_holds d (maskAt m j) rows[j] z).mpr (all ⟨j,hj⟩)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] using h

theorem generic_point_has_cell (d : ℕ) (rows : Rows) (z : PlaneCoord)
    (generic : ∀ j : Fin rows.length, rowGap d rows[j] z ≠ 0) :
    ∃ m ∈ masks rows.length, z ∈ openRegion d (signedRows rows m) := by
  let m := List.ofFn (fun j : Fin rows.length => decide (0 < rowGap d rows[j] z))
  refine ⟨m,mem_masks.mpr List.length_ofFn,(mem_signedRegion d rows m z).mpr ?_⟩
  intro j
  have hj : j.val < m.length := by simp [m]
  have sign : maskAt m j = decide (0 < rowGap d rows[j] z) := by
    simp only [maskAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
      Option.getD_some,m,List.getElem_ofFn]
  rw [sign]
  by_cases positive : 0 < rowGap d rows[j] z
  · rw [decide_eq_true positive,if_pos rfl]
    exact positive
  · have negative : rowGap d rows[j] z < 0 := lt_of_le_of_ne (le_of_not_gt positive) (generic j)
    rw [decide_eq_false positive,if_neg Bool.false_ne_true]
    exact negative

theorem bit_eq_of_mem_signedRegion (d : ℕ) (rows : Rows) (m : List Bool)
    (z : PlaneCoord) (hz : z ∈ openRegion d (signedRows rows m)) (j : Fin rows.length) :
    maskAt m j = true ↔ 0 < rowGap d rows[j] z := by
  have sign := (mem_signedRegion d rows m z).mp hz j
  cases h : maskAt m j <;> simp [h] at sign ⊢
  · exact sign.le
  · exact sign

private theorem block_slice {α : Type*} (blocks : List (List α)) (w : ℕ)
    (lengths : ∀ b ∈ blocks, b.length = w) (i : ℕ) (hi : i < blocks.length) :
    (blocks.flatten.drop (i*w)).take w = blocks[i] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    have size := lengths head (by simp)
    cases i with
    | zero => simp only [zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero, List.take_left' size]
    | succ i =>
      have offset : (i+1)*w = head.length + i*w := by simp [Nat.succ_mul, size, Nat.add_comm]
      rw [List.flatten_cons, offset, ← List.drop_drop, List.drop_left]
      simpa only [List.getElem_cons_succ] using ih (fun b hb => lengths b (by simp [hb])) i (by simpa using hi)

private theorem exact_mask_of_signedRegion (d : ℕ) (rows : Rows) (m : List Bool) (z : PlaneCoord)
    (hlen : m.length = rows.length) (hz : z ∈ openRegion d (signedRows rows m)) :
    m = rows.map (fun r => decide (0 < rowGap d r z)) := by
  apply List.ext_getElem (by simpa using hlen)
  intro j hj _
  apply Bool.eq_iff_iff.mpr
  have bit := bit_eq_of_mem_signedRegion d rows m z hz ⟨j, hlen ▸ hj⟩
  simpa only [List.getElem_map, decide_eq_true_eq, maskAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, Fin.getElem_fin] using bit

theorem block_mask_reflects_region (d : ℕ) (blocks : List Rows) (w : ℕ)
    (uniform : ∀ b ∈ blocks, b.length = w) (m : List Bool)
    (hlen : m.length = blocks.flatten.length)
    (z : PlaneCoord) (hz : z ∈ openRegion d (signedRows blocks.flatten m))
    (i : Fin blocks.length) :
    blockOccupied w i m = true ↔ ∀ r ∈ blocks[i], 0 < rowGap d r z := by
  rw [blockOccupied, exact_mask_of_signedRegion d blocks.flatten m z hlen hz,
    ← List.map_drop, ← List.map_take, block_slice blocks w uniform i i.isLt]
  simp

def windowBlocks (input : WindowInput) : List Rows :=
  let (d,g,n,rows) := input
  rows :: (pulledBlocks d (transposeInverse d g) n rows ++ pulledBlocks d g n rows)

theorem windowBlocks_flatten (input : WindowInput) : (windowBlocks input).flatten = windowRows input := by
  rcases input with ⟨d,g,n,rows⟩
  simp [windowBlocks,windowRows,List.append_assoc]

theorem windowBlocks_width (input : WindowInput) :
    ∀ b ∈ windowBlocks input, b.length = input.2.2.2.length := by
  rcases input with ⟨d,g,n,rows⟩
  intro b hb
  simp only [windowBlocks,List.mem_cons,List.mem_append,pulledBlocks,List.mem_map] at hb
  rcases hb with rfl | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> simp [pullbackRows]

theorem windowBlocks_length (input : WindowInput) :
    (windowBlocks input).length = 1+2*input.2.2.1 := by
  rcases input with ⟨d,g,n,rows⟩
  simp [windowBlocks,pulledBlocks]
  omega

end Polygon.CodedMotion

namespace PolygonBase

theorem orbit_colors (labels : ℕ → ℕ) {n : ℕ} (start : labels 0 = 0)
    (occupancy : ∀ i < n, labels i + labels (i + 1) = 1) :
    ∀ i ≤ n, labels i = i % 2 := by
  intro i
  induction i with
  | zero => simp [start]
  | succ i ih =>
    intro hi
    have h := occupancy i (by omega)
    have he := ih (by omega)
    omega

theorem orbit_run_iff_even (n : ℕ) :
    (∃ labels : ℕ → ℕ, labels 0 = 0 ∧ labels n = 0 ∧
      ∀ i < n, labels i + labels (i + 1) = 1) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨labels,hs,he,ho⟩
    rw [← orbit_colors labels hs ho n le_rfl,he]
  · intro hn
    refine ⟨fun i => i % 2, by simp, hn, ?_⟩
    intro i _
    change i % 2 + (i+1) % 2 = 1
    omega

theorem orbit_cycle_iff_even {n : ℕ} (hn : 0 < n) :
    (∃ labels : ℕ → ℕ, labels n = labels 0 ∧
      ∀ i < n, labels i + labels (i + 1) = 1) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨labels, hend, hocc⟩
    by_cases h : labels 0 = 0
    · exact (orbit_run_iff_even n).mp ⟨labels,h,hend.trans h,hocc⟩
    · have hfirst := hocc 0 hn
      have hzero : 1 - labels 0 = 0 := by omega
      refine (orbit_run_iff_even n).mp ⟨fun i => 1 - labels i,hzero,?_,?_⟩
      · change 1 - labels n = 0
        rwa [hend]
      · intro i hi
        change (1 - labels i) + (1 - labels (i+1)) = 1
        have := hocc i hi
        omega
  · intro hp
    obtain ⟨labels,hs,he,ho⟩ := (orbit_run_iff_even n).mpr hp
    exact ⟨labels,he.trans hs.symm,ho⟩

end PolygonBase

namespace PolygonBase

open Set

variable {X : Type*} {A B : Set X}

theorem dense_unambiguous [TopologicalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint (interior A) (interior B)) (moves : List (X ≃ₜ X)) :
    Dense {x | ∀ g ∈ moves, g x ∉ A ∩ B} := by
  have hbase := (hA.inter hB).isOpen_compl
  have hinter : interior (A ∩ B) = ∅ := by
    rw [interior_inter,disjoint_iff_inter_eq_empty.mp hd]
  have hdense := interior_eq_empty_iff_dense_compl.mp hinter
  induction moves with
  | nil => simp
  | cons g moves ih =>
    have hg := hdense.preimage g.isOpenMap
    have he : {x | ∀ k ∈ g :: moves, k x ∉ A ∩ B} =
        (g ⁻¹' (A ∩ B)ᶜ) ∩ {x | ∀ k ∈ moves, k x ∉ A ∩ B} := by
      ext x
      simp [List.mem_cons]
    rw [he]
    exact hg.inter_of_isOpen_left ih (hbase.preimage g.continuous)

private theorem successor_mem (g : X ≃ X) (h : g '' A = B) (x : X) :
    g x ∈ B ↔ x ∈ A := by
  rw [← h]
  exact g.injective.mem_set_image

theorem occupied_successor_or_predecessor (g : X ≃ X) (h : g '' A = B) {x : X}
    (hx : x ∈ A ∪ B) : g x ∈ A ∪ B ∨ g.symm x ∈ A ∪ B := by
  rcases hx with hx | hx
  · exact Or.inl (Or.inr ((successor_mem g h x).mpr hx))
  · exact Or.inr (Or.inl ((successor_mem g h (g.symm x)).mp (by simpa using hx)))

private noncomputable def bit (A : Set X) (x : X) : ℕ := by
  classical
  exact if x ∈ A then 1 else 0

private theorem occupancy_recurrence (g : X ≃ X) (h : g '' A = B) {x y : X}
    (hxy : y = g x) (generic : y ∉ A ∩ B) :
    bit (A ∪ B) y = bit A x + bit A y := by
  classical
  subst y
  have hb := successor_mem g h x
  by_cases hx : x ∈ A <;> by_cases hy : g x ∈ A <;>
    simp [bit, hx, hy, hb, mem_inter_iff] at generic ⊢

theorem occupied_run_even (g : X ≃ X) (h : g '' A = B) (x : ℕ → X) (n : ℕ)
    (step : ∀ i ≤ n, x (i+1) = g (x i)) (generic : ∀ i ≤ n, x (i+1) ∉ A ∩ B)
    (first : x 0 ∉ A ∪ B) (last : x (n+1) ∉ A ∪ B)
    (occupied : ∀ i < n, x (i+1) ∈ A ∪ B) : n % 2 = 0 := by
  classical
  have endBit : bit A (x n) = 0 := by
    have r := occupancy_recurrence g h (step n le_rfl) (generic n le_rfl)
    rw [show bit (A ∪ B) (x (n+1)) = 0 by simp [bit,last]] at r
    omega
  have startBit : bit A (x 0) = 0 := by
    have hfirst : x 0 ∉ A := fun hx => first (Or.inl hx)
    simp [bit,hfirst]
  apply (orbit_run_iff_even n).mp
  refine ⟨fun i => bit A (x i),startBit,endBit,?_⟩
  intro i hi
  exact (occupancy_recurrence g h (step i hi.le) (generic i hi.le)).symm.trans
    (by simp [bit,occupied i hi])

theorem occupied_cycle_even (g : X ≃ X) (h : g '' A = B) (x : ℕ → X) {n : ℕ} (hn : 0 < n)
    (period : x n = x 0) (step : ∀ i < n, x (i+1) = g (x i))
    (generic : ∀ i < n, x (i+1) ∉ A ∩ B)
    (occupied : ∀ i < n, x (i+1) ∈ A ∪ B) : n % 2 = 0 := by
  classical
  apply (orbit_cycle_iff_even hn).mp
  refine ⟨fun i => bit A (x i),congrArg (bit A) period,?_⟩
  intro i hi
  exact (occupancy_recurrence g h (step i hi) (generic i hi)).symm.trans
    (by simp [bit,occupied i hi])

end PolygonBase

namespace Polygon

open Set

private theorem true_before_first_false (l : List Bool) {j : ℕ} (hj : j < l.idxOf false) :
    l[j]'(hj.trans_le List.idxOf_le_length) = true := by
  have h := List.not_of_lt_findIdx (p := (· == false)) hj
  simpa using h

def readPast (occ : ℤ → Bool) (i : ℤ) (n : ℕ) : List Bool :=
  (List.range n).map fun j : ℕ => occ (i-((j:ℤ)+1))

def readFuture (occ : ℤ → Bool) (i : ℤ) (n : ℕ) : List Bool :=
  (List.range n).map fun j : ℕ => occ (i+((j:ℤ)+1))

theorem run_of_window_gaps (occ : ℤ → Bool) (i : ℤ) (n : ℕ)
    (filled : occ i = true) (pastGap : false ∈ readPast occ i n) (futureGap : false ∈ readFuture occ i n) :
    ∃ run : RunAt occ i,
      run.left = i-(readPast occ i n).idxOf false ∧
      run.right = i+(readFuture occ i n).idxOf false := by
  let past := readPast occ i n
  let future := readFuture occ i n
  let l := past.idxOf false
  let r := future.idxOf false
  have bl : l < past.length := List.idxOf_lt_length_of_mem pastGap
  have br : r < future.length := List.idxOf_lt_length_of_mem futureGap
  have hp (j : ℕ) (hj : j < past.length) : past[j] = occ (i-(j+1:ℤ)) := by simp [past,readPast]
  have hf (j : ℕ) (hj : j < future.length) : future[j] = occ (i+(j+1:ℤ)) := by simp [future,readFuture]
  have stopL : occ (i-l-1) = false := by
    rw [show i-(l:ℤ)-1 = i-((l:ℤ)+1) by ring, ← hp l bl]
    exact List.getElem_idxOf bl
  have stopR : occ (i+r+1) = false := by
    rw [show i+(r:ℤ)+1 = i+((r:ℤ)+1) by ring, ← hf r br]
    exact List.getElem_idxOf br
  have all (j : ℤ) (hl : i-l ≤ j) (hr : j ≤ i+r) : occ j = true := by
    rcases lt_trichotomy j i with low | same | high
    · let k := (i-j-1).toNat
      have hk : k < l := by omega
      have heq : j = i-(k+1:ℤ) := by omega
      rw [heq, ← hp k (hk.trans bl)]
      exact true_before_first_false past hk
    · exact same ▸ filled
    · let k := (j-i-1).toNat
      have hk : k < r := by omega
      have heq : j = i+(k+1:ℤ) := by omega
      rw [heq, ← hf k (hk.trans br)]
      exact true_before_first_false future hk
  exact ⟨⟨i-l,i+r,by omega,by omega,stopL,stopR,all⟩,rfl,rfl⟩

theorem window_matches_run {occ : ℤ → Bool} {i : ℤ} {n : ℕ}
    (p : RunAt occ i) (pastGap : false ∈ readPast occ i n) (futureGap : false ∈ readFuture occ i n) :
    ((windowVerdict (readPast occ i n) (readFuture occ i n)).1 = true ↔
        (p.right-p.left+1)%2 = 0) ∧
    ((windowVerdict (readPast occ i n) (readFuture occ i n)).2 = true ↔
        (i-p.left)%2 = 0) := by
  obtain ⟨q,left,right⟩ := run_of_window_gaps occ i n (p.filled _ p.before p.after) pastGap futureGap
  obtain ⟨leftEq,rightEq⟩ := p.same_ends q
  let l := (readPast occ i n).idxOf false
  let r := (readFuture occ i n).idxOf false
  have bl : l < (readPast occ i n).length := List.idxOf_lt_length_of_mem pastGap
  have br : r < (readFuture occ i n).length := List.idxOf_lt_length_of_mem futureGap
  rw [leftEq,rightEq,left,right]
  simp only [windowVerdict, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  change ((l < _ ∧ r < _) ∧ (l+r+1)%2 = 0 ↔ (i+(r:ℤ)-(i-l)+1)%2 = 0) ∧
    (l%2 = 0 ↔ (i-(i-l))%2=0)
  exact ⟨⟨fun h => by have := h.2; omega,fun h => ⟨⟨bl,br⟩,by omega⟩⟩,by omega⟩

abbrev orbitPoint {X : Type*} (g : Equiv.Perm X) (x : X) (i : ℤ) : X := (g ^ i) x

theorem orbitPoint_forward {X : Type*} (g : Equiv.Perm X) (x : X) (i : ℤ) :
    orbitPoint g (g x) i = orbitPoint g x (i+1) := by
  simp [orbitPoint,zpow_add,Equiv.Perm.mul_apply]

theorem orbitPoint_backward {X : Type*} (g : Equiv.Perm X) (x : X) (i : ℤ) :
    orbitPoint g (g.symm x) i = orbitPoint g x (i-1) := by
  simp [orbitPoint,sub_eq_add_neg,zpow_add,Equiv.Perm.mul_apply]

theorem orbitPoint_step {X : Type*} (g : Equiv.Perm X) (x : X) (i : ℤ) :
    orbitPoint g x (i+1) = g (orbitPoint g x i) := by
  rw [add_comm i]
  simp [orbitPoint,zpow_add,Equiv.Perm.mul_apply]

theorem RunAt.shift {p q : ℤ → Bool} {i k : ℤ} (run : RunAt p (i+k))
    (matchShift : ∀ j, q j = p (j+k)) :
    ∃ shifted : RunAt q i, shifted.left=run.left-k ∧ shifted.right=run.right-k := by
  exact ⟨⟨run.left-k,run.right-k,by have := run.before; omega,by have := run.after; omega,
    by rw [matchShift,show run.left-k-1+k=run.left-1 by ring]; exact run.priorGap,
    by rw [matchShift,show run.right-k+1+k=run.right+1 by ring]; exact run.laterGap,
    fun j lo hi => by rw [matchShift]; exact run.filled _ (by omega) (by omega)⟩,rfl,rfl⟩

theorem partition_forces_run {X : Type*} (g : Equiv.Perm X) (x : X) {A B P : Set X}
    (cover : A ∪ B = P) (transport : g '' A = B)
    (occ : ℤ → Bool) (agree : ∀ j, occ j = true ↔ orbitPoint g x j ∈ P)
    {i : ℤ} (run : RunAt occ i)
    (generic : ∀ j, run.left ≤ j → j ≤ run.right+1 → orbitPoint g x j ∉ A∩B) :
    (run.right-run.left+1)%2 = 0 ∧
      (orbitPoint g x i ∈ A ↔ (i-run.left)%2 = 0) := by
  classical
  let n := (run.right-run.left+1).toNat
  have nInt : (n:ℤ) = run.right-run.left+1 := by
    have := run.before
    have := run.after
    omega
  let point (j : ℕ) := orbitPoint g x (run.left-1+j)
  have next (j : ℕ) : point (j+1) = g (point j) := by
    simpa only [point,Nat.cast_add,Nat.cast_one,add_assoc] using orbitPoint_step g x (run.left-1+j)
  have unamb (j : ℕ) (hj : j ≤ n) : point (j+1) ∉ A∩B := by
    apply generic <;> omega
  have absent (j : ℤ) (h : occ j = false) : orbitPoint g x j ∉ A∪B := by
    rw [cover,← agree,h]
    decide
  have first : point 0 ∉ A∪B := by simpa [point] using absent _ run.priorGap
  have last : point (n+1) ∉ A∪B := by
    have eq : run.left-1+((n+1:ℕ):ℤ) = run.right+1 := by omega
    simpa only [point,eq] using absent _ run.laterGap
  have inside (j : ℕ) (hj : j < n) : point (j+1) ∈ A∪B := by
    rw [cover,← agree]
    apply run.filled
    · omega
    · omega
  have even := PolygonBase.occupied_run_even g transport point n (fun j _ => next j)
    unamb first last inside
  constructor
  · omega
  have firstOutside : point 0 ∉ A := fun h => first (Or.inl h)
  have alternates (j : ℕ) (hj : j < n) :
      point (j+1) ∈ A ↔ j%2 = 0 := by
    have recurrence (k : ℕ) (hk : k < n) : point (k+1) ∈ A ↔ point k ∉ A := by
      have hb : point (k+1) ∈ B ↔ point k ∈ A := by
        rw [next,← transport]
        exact g.injective.mem_set_image
      constructor
      · exact fun ha prev => unamb k hk.le ⟨ha,hb.mpr prev⟩
      · exact fun notPrev => (inside k hk).resolve_right fun b => notPrev (hb.mp b)
    induction j with
    | zero => simpa [firstOutside] using recurrence 0 hj
    | succ j ih =>
      have before : j < n := by omega
      have prev : point (j+1) ∈ A ↔ j%2 = 0 := ih before
      exact (recurrence (j+1) hj).trans <| (not_congr prev).trans (by omega)
  let j := (i-run.left).toNat
  have jInt : (j:ℤ) = i-run.left := by have := run.before; omega
  have jBound : j < n := by have := run.after; omega
  have atI : point (j+1) = orbitPoint g x i := by
    unfold point
    congr 1
    omega
  rw [← atI,alternates j jBound]
  omega

end Polygon

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

theorem rowGap_pullback (d : ℕ) (g : Motion) (r : SignRow) (z : PlaneCoord) :
    rowGap d (pullbackRow d g r) z = rowGap d r (evalMotion d g z) := by
  let f := substitute d (r.1,r.2.1,zeroCoeff) g
  have hzero : value d zeroCoeff = 0 := (model d).zero_correct
  have h := substitute_correct d (r.1,r.2.1,zeroCoeff) g z
  change evalForm d f z = _ at h
  simp only [evalForm,hzero,add_zero] at h
  change value d (add r.2.2.1 (negate f.2.2)) -
      (value d f.1*z.1 + value d f.2.1*z.2) = _
  rw [value_add,value_negate]
  unfold rowGap
  linarith only [h]

theorem block_mask_replays_motion (d : ℕ) (g : Motion) (n : ℕ) (rows : Rows)
    (m : List Bool) (hm : m.length = (windowRows (d,g,n,rows)).length) (z : PlaneCoord)
    (hz : z ∈ openRegion d (signedRows (windowRows (d,g,n,rows)) m)) :
    (blockOccupied rows.length 0 m = true ↔ ∀ r ∈ rows, 0 < rowGap d r z) ∧
    (∀ k < n, blockOccupied rows.length (k+1) m = true ↔
      ∀ r ∈ rows, 0 < rowGap d r ((evalMotion d (transposeInverse d g))^[k+1] z)) ∧
    (∀ k < n, blockOccupied rows.length (k+n+1) m = true ↔
      ∀ r ∈ rows, 0 < rowGap d r ((evalMotion d g)^[k+1] z)) := by
  let input : WindowInput := (d,g,n,rows)
  let blocks := windowBlocks input
  have flat : blocks.flatten = windowRows input := windowBlocks_flatten input
  have len : blocks.length = 1+2*n := windowBlocks_length input
  have width : ∀ b ∈ blocks, b.length = rows.length := windowBlocks_width input
  have matchBits (j : ℕ) (hj : j < blocks.length) :
      blockOccupied rows.length j m = true ↔ ∀ r ∈ blocks[j], 0 < rowGap d r z :=
    block_mask_reflects_region d blocks rows.length width m (flat.symm ▸ hm) z (flat.symm ▸ hz) ⟨j,hj⟩
  have each (f : Motion) (k : ℕ) (hk : k < n) :
      (pulledBlocks d f n rows)[k]'(by simpa [pulledBlocks] using hk) =
        pullbackRows d (iterateMotion d f (k+1)) rows := by
    simp [pulledBlocks]
  have rowMap (f : Motion) (k : ℕ) :
      (∀ r ∈ pullbackRows d (iterateMotion d f (k+1)) rows, 0 < rowGap d r z) ↔
        ∀ r ∈ rows, 0 < rowGap d r ((evalMotion d f)^[k+1] z) := by
    constructor
    · intro h r hr
      have pos := h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      rwa [rowGap_pullback,iterateMotion_correct] at pos
    · intro h r hr
      obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
      rw [rowGap_pullback,iterateMotion_correct]
      exact h r0 hr0
  refine ⟨matchBits 0 (by omega),?_,?_⟩
  · intro k hk
    have ib : k+1 < blocks.length := by omega
    rw [matchBits _ ib]
    change (∀ r ∈ (pulledBlocks d (transposeInverse d g) n rows ++ pulledBlocks d g n rows)[k]'(by
      simp [pulledBlocks]; omega),
      0 < rowGap d r z) ↔ _
    rw [List.getElem_append_left (by simpa [pulledBlocks] using hk),each _ k hk]
    exact rowMap _ k
  · intro k hk
    have ib : k+n+1 < blocks.length := by omega
    rw [matchBits _ ib]
    change (∀ r ∈ (pulledBlocks d (transposeInverse d g) n rows ++ pulledBlocks d g n rows)[k+n]'(by
      simp [pulledBlocks]; omega),
      0 < rowGap d r z) ↔ _
    rw [List.getElem_append_right (by simp [pulledBlocks])]
    have step : k+n-(pulledBlocks d (transposeInverse d g) n rows).length = k := by simp [pulledBlocks]
    rw [getElem_congr_idx step,each _ k hk]
    exact rowMap _ k

end Polygon.CodedMotion

namespace PolygonBase

open Set


theorem closure_eq_of_open_agreement {X : Type*} [TopologicalSpace X]
    {A B D : Set X} (hD : Dense D) (hA : IsOpen A) (hB : IsOpen B)
    (h : ∀ x ∈ D, x ∈ A ↔ x ∈ B) : closure A = closure B := by
  have eq : A ∩ D = B ∩ D := by
    ext x
    constructor
    · intro hx; exact ⟨(h x hx.2).mp hx.1,hx.2⟩
    · intro hx; exact ⟨(h x hx.2).mpr hx.1,hx.2⟩
  have one : closure A = closure (A ∩ D) := Subset.antisymm
    (closure_minimal (hD.open_subset_closure_inter hA) isClosed_closure)
    (closure_mono inter_subset_left)
  have two : closure B = closure (B ∩ D) := Subset.antisymm
    (closure_minimal (hD.open_subset_closure_inter hB) isClosed_closure)
    (closure_mono inter_subset_left)
  rw [one,two,eq]

end PolygonBase

namespace Polygon

open Set

variable {X : Type*} [TopologicalSpace X]

theorem closure_open_inter_dense {U G : Set X} (openU : IsOpen U) (denseG : Dense G) :
    closure (U ∩ G) = closure U :=
  Subset.antisymm (closure_mono inter_subset_left)
    (closure_minimal (denseG.open_subset_closure_inter openU) isClosed_closure)

theorem closures_transported_on_generic {U V G : Set X} (g : X ≃ₜ X)
    (openU : IsOpen U) (openV : IsOpen V) (denseG : Dense G)
    (forwardColor : g '' (U ∩ G) ⊆ V) (backwardColor : g.symm '' (V ∩ G) ⊆ U) :
    g '' closure U = closure V := by
  apply Subset.antisymm
  · rw [← closure_open_inter_dense openU denseG, g.image_closure]
    exact closure_mono forwardColor
  · have reverse : g.symm '' closure V ⊆ closure U := by
      rw [← closure_open_inter_dense openV denseG, g.symm.image_closure]
      exact closure_mono backwardColor
    intro x hx
    exact ⟨g.symm x, reverse ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩

theorem regular_closed_from_open {U : Set X} (openU : IsOpen U) :
    closure (interior (closure U)) = closure U :=
  Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono (interior_maximal subset_closure openU))

theorem disjoint_closed_color_interiors {U V : Set X}
    (openV : IsOpen V) (colors : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) :=
  ((colors.closure_left openV).mono_left interior_subset).closure_right isOpen_interior
    |>.mono_right interior_subset

theorem closed_color_partition {P U V : Set X} (g : X ≃ₜ X)
    (openU : IsOpen U) (openV : IsOpen V)
    (colors : Disjoint U V) (cover : closure (U ∪ V) = P) (inhabitedU : U.Nonempty)
    (connectU : IsConnected (closure U)) (connectV : IsConnected (closure V))
    (transport : g '' closure U = closure V) :
    RegularSplit g P := by
  have inhabitV : V.Nonempty := by
    obtain ⟨x,hx⟩ := inhabitedU
    exact closure_nonempty_iff.mp ⟨g x, transport ▸ mem_image_of_mem g (subset_closure hx)⟩
  refine ⟨closure U, closure V, connectU, connectV, ?_, ?_,
    regular_closed_from_open openU, regular_closed_from_open openV, ?_,
    disjoint_closed_color_interiors openV colors, transport⟩
  · exact inhabitedU.mono (interior_maximal subset_closure openU)
  · exact inhabitV.mono (interior_maximal subset_closure openV)
  · simpa only [closure_union] using cover

theorem recover_regular_closed_color {A U G : Set X} (regular : closure (interior A) = A)
    (openU : IsOpen U) (denseG : Dense G)
    (agree : ∀ x ∈ G, x ∈ interior A ↔ x ∈ U) :
    closure U = A := by
  rw [← regular]
  exact PolygonBase.closure_eq_of_open_agreement denseG openU isOpen_interior
    fun x hx => (agree x hx).symm

end Polygon

namespace Polygon

open Set PolygonBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def awayFromLines (rows : List (LinearConstraint E)) : Set E :=
  {x | ∀ r ∈ rows, r.1 x ≠ r.2}

private theorem real_linear_surjective (f : E →L[ℝ] ℝ) (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  intro y
  refine ⟨(y/f x) • x, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]

theorem dense_awayFromLines (rows : List (LinearConstraint E))
    (nonzero : ∀ r ∈ rows, r.1 ≠ 0) : Dense (awayFromLines rows) := by
  induction rows with
  | nil => simp [awayFromLines]
  | cons r rs ih =>
    have hopen : IsOpenMap r.1 :=
      r.1.toLinearMap.isOpenMap_of_finiteDimensional
        (real_linear_surjective r.1 (nonzero r (List.mem_cons_self)))
    have denseOne : Dense (r.1 ⁻¹' ({r.2}ᶜ : Set ℝ)) :=
      (dense_compl_singleton r.2).preimage hopen
    have openOne : IsOpen (r.1 ⁻¹' ({r.2}ᶜ : Set ℝ)) :=
      isOpen_compl_singleton.preimage r.1.continuous
    have denseRest := ih (fun row hrow => nonzero row (List.mem_cons_of_mem _ hrow))
    have eq : awayFromLines (r::rs) = (r.1 ⁻¹' ({r.2}ᶜ : Set ℝ)) ∩ awayFromLines rs := by
      ext x
      simp [awayFromLines, List.mem_cons]
    rw [eq]
    exact denseOne.inter_of_isOpen_left denseRest openOne

theorem strict_cell_open (rows : List (LinearConstraint E)) : IsOpen (strictCell rows) := by
  induction rows with
  | nil => simp [strictCell]
  | cons r rows ih =>
    have eq : strictCell (r::rows) = (r.1 ⁻¹' Iio r.2) ∩ strictCell rows := by
      ext x
      simp [strictCell, List.mem_cons]
    rw [eq]
    exact (isOpen_Iio.preimage r.1.continuous).inter ih

end Polygon

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

theorem signedRows_are_strict (rows : Rows) (m : List Bool) :
    ∀ r ∈ signedRows rows m, r.2.2.2 = true := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  unfold signRow
  split <;> rfl

theorem feasible_iff_openRegion_nonempty (d : ℕ) (rows : Rows)
    (strict : ∀ r ∈ rows, r.2.2.2 = true) :
    check (model d) rows = true ↔ (openRegion d rows).Nonempty := by
  have atPoint (z : PlaneCoord) : z ∈ openRegion d rows ↔
      ∀ r ∈ rows, (decode (model d) r).holds z.1 z.2 := by
    simp only [openRegion,strictCell,Set.mem_ofPred_eq,List.mem_map]
    have relation (r : SignRow) (hr : r ∈ rows) :
        (decode (model d) r).holds z.1 z.2 ↔ (rowConstraint d r).1 z < (rowConstraint d r).2 := by
      change Feasibility.Holds (value d r.1 * z.1 + value d r.2.1 * z.2) r.2.2.2
        (value d r.2.2.1) ↔ _
      rw [strict _ hr]
      rfl
    constructor
    · intro all r hr
      exact (relation _ hr).mpr (all _ ⟨r,hr,rfl⟩)
    · rintro all _ ⟨r,hr,rfl⟩
      exact (relation _ hr).mp (all _ hr)
  rw [check_correct]
  exact ⟨fun ⟨x,y,h⟩ => ⟨(x,y),(atPoint _).mpr h⟩,
    fun ⟨z,h⟩ => ⟨z.1,z.2,(atPoint z).mp h⟩⟩

theorem unique_mask_of_point (d : ℕ) (rows : Rows) (z : PlaneCoord)
    (m m' : List Bool) (len : m.length = rows.length) (len' : m'.length = rows.length)
    (inside : z ∈ openRegion d (signedRows rows m))
    (inside' : z ∈ openRegion d (signedRows rows m')) : m = m' :=
  (exact_mask_of_signedRegion d rows m z len inside).trans
    (exact_mask_of_signedRegion d rows m' z len' inside').symm

private theorem accepted_cell_data (input : WindowInput) (m : List Bool) (c : WindowCell)
    (accepted : maybeCell input m = some c) :
    blockOccupied input.2.2.2.length 0 m = true ∧
    check (model input.1) (signedRows (windowRows input) m) = true ∧
    c.1 = signedRows (windowRows input) m ∧
    let w := maskWindow input.2.2.2.length input.2.2.1 m
    (c.2.1,c.2.2) = windowVerdict w.1 w.2 := by
  let rows := signedRows (windowRows input) m
  let w := maskWindow input.2.2.2.length input.2.2.1 m
  let verdict := windowVerdict w.1 w.2
  have built : (bif blockOccupied input.2.2.2.length 0 m && check (model input.1) rows
      then some (rows,verdict) else none) = some c := accepted
  cases b : blockOccupied input.2.2.2.length 0 m && check (model input.1) rows with
  | false => simp [b] at built
  | true =>
    have good : blockOccupied input.2.2.2.length 0 m = true ∧ check (model input.1) rows = true := by
      simpa only [Bool.and_eq_true] using b
    have eq := Option.some.inj (show some (rows,verdict) = some c by
      simpa only [b,Bool.cond_true] using built)
    subst c
    exact ⟨good.1,good.2,rfl,rfl⟩

theorem windowCells_have_mask (input : WindowInput) (c : WindowCell)
    (hc : c ∈ windowCells input) :
    ∃ m ∈ masks (windowRows input).length,
      c.1 = signedRows (windowRows input) m ∧
      (openRegion input.1 c.1).Nonempty ∧
      let w := maskWindow input.2.2.2.length input.2.2.1 m
      (c.2.1,c.2.2) = windowVerdict w.1 w.2 := by
  obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨_,feasible,eq,verdict⟩ := accepted_cell_data input m c hc
  exact ⟨m,hm,eq,eq.symm ▸
    (feasible_iff_openRegion_nonempty _ _ (signedRows_are_strict _ _)).mp feasible,verdict⟩

noncomputable def coloredRegion (d : ℕ) (cells : List WindowCell) (color : Bool) : Set PlaneCoord :=
  let selected := colorCells cells color
  ⋃ i : Fin selected.length, openRegion d selected[i]

noncomputable def openColor (input : WindowInput) (color : Bool) : Set PlaneCoord :=
  coloredRegion input.1 (windowCells input) color

theorem openColor_open (input : WindowInput) (color : Bool) : IsOpen (openColor input color) :=
  isOpen_iUnion fun _ => strict_cell_open _

theorem colorCells_membership (cells : List WindowCell) (color : Bool) (r : Rows) :
    r ∈ colorCells cells color ↔ ∃ c ∈ cells, c.1 = r ∧ c.2.2 = color := by
  simp only [colorCells,List.mem_filterMap]
  constructor
  · rintro ⟨c,hc,eq⟩
    split at eq
    next h => exact ⟨c,hc,Option.some.inj eq,beq_iff_eq.mp h⟩
    next _ => contradiction
  · rintro ⟨c,hc,rfl,eq⟩
    exact ⟨c,hc,by simp [eq]⟩

private theorem colorCell_source (cells : List WindowCell) (q : Rows) (color : Bool)
    (hq : q ∈ colorCells cells color) : ∃ c ∈ cells, c.1=q ∧ c.2.2=color :=
  (colorCells_membership cells color q).mp hq

theorem colorCells_nonempty (input : WindowInput) (color : Bool)
    (i : Fin (colorCells (windowCells input) color).length) :
    (openRegion input.1 (colorCells (windowCells input) color)[i]).Nonempty := by
  obtain ⟨c,hc,eq,_⟩ := colorCell_source (windowCells input) _ color (List.getElem_mem i.isLt)
  obtain ⟨_,_,_,nonempty,_⟩ := windowCells_have_mask input c hc
  rwa [eq] at nonempty

theorem openColors_disjoint (input : WindowInput) :
    Disjoint (openColor input false) (openColor input true) := by
  rw [Set.disjoint_left]
  intro z f t
  obtain ⟨i,hi⟩ := mem_iUnion.mp f
  obtain ⟨j,hj⟩ := mem_iUnion.mp t
  obtain ⟨a,ha,aEq,aBit⟩ := colorCell_source (windowCells input) _ false (List.getElem_mem i.isLt)
  obtain ⟨b,hb,bEq,bBit⟩ := colorCell_source (windowCells input) _ true (List.getElem_mem j.isLt)
  obtain ⟨m,hm,aSource,_,aResult⟩ := windowCells_have_mask input a ha
  obtain ⟨m',hm',bSource,_,bResult⟩ := windowCells_have_mask input b hb
  have left : z ∈ openRegion input.1 (signedRows (windowRows input) m) := by
    rw [← aSource,aEq]
    exact hi
  have right : z ∈ openRegion input.1 (signedRows (windowRows input) m') := by
    rw [← bSource,bEq]
    exact hj
  have same := unique_mask_of_point input.1 _ z m m' (mem_masks.mp hm) (mem_masks.mp hm') left right
  subst m'
  have eq := congrArg Prod.snd (aResult.trans bResult.symm)
  rw [aBit,bBit] at eq
  contradiction

theorem windowDecision_connected (input : WindowInput) (yes : windowDecision input = true) :
    IsConnected (closure (openColor input false)) ∧ IsConnected (closure (openColor input true)) := by
  have conditions : (windowCells input).all (fun c => c.2.1) = true ∧
      connectedRegions input.1 (colorCells (windowCells input) false) = true ∧
      connectedRegions input.1 (colorCells (windowCells input) true) = true := by
    simpa only [windowDecision,Bool.and_eq_true,and_assoc] using yes
  constructor
  · exact (connectedRegions_correct _ _ (colorCells_nonempty input false)).mp conditions.2.1
  · exact (connectedRegions_correct _ _ (colorCells_nonempty input true)).mp conditions.2.2

end Polygon.CodedMotion

namespace Polygon

open Set

noncomputable def orbitOccupancy {X : Type*} (g : Equiv.Perm X) (P : Set X) (x : X) (i : ℤ) : Bool :=
  @decide (orbitPoint g x i ∈ P) (Classical.propDecidable _)

theorem occupancy_true {X : Type*} (g : Equiv.Perm X) (P : Set X) (x : X) (i : ℤ) :
    orbitOccupancy g P x i = true ↔ orbitPoint g x i ∈ P := by
  unfold orbitOccupancy
  exact Iff.of_eq (@decide_eq_true_eq (orbitPoint g x i ∈ P) (Classical.propDecidable _))

theorem forced_exterior_transport {X : Type*} [TopologicalSpace X] {P U V G : Set X}
    (g : X ≃ₜ X) (openU : IsOpen U) (openV : IsOpen V) (openG : IsOpen G) (denseG : Dense G)
    (outside : X → Prop) (stable : ∀ x, outside x → outside (g x) ∧ outside (g.symm x))
    (inU : ∀ x ∈ U, x ∈ P ∧ outside x) (inV : ∀ x ∈ V, x ∈ P ∧ outside x)
    (classes : ∀ x ∈ P ∩ G, outside x → ∃ run : RunAt (orbitOccupancy g.toEquiv P x) 0,
      (run.right-run.left+1)%2 = 0 ∧
      (x ∈ U ↔ (0-run.left)%2 = 0) ∧
      (x ∈ V ↔ (0-run.left)%2 = 1)) :
    g '' closure U = closure V := by
  let D := G ∩ (g ⁻¹' G) ∩ (g.symm ⁻¹' G)
  have denseD : Dense D :=
    (denseG.inter_of_isOpen_left (denseG.preimage g.isOpenMap) openG).inter_of_isOpen_left
      (denseG.preimage g.symm.isOpenMap) (openG.inter (openG.preimage g.continuous))
  apply closures_transported_on_generic g openU openV denseD
  · rintro _ ⟨x,⟨hU,hD⟩,rfl⟩
    obtain ⟨hP,hOutside⟩ := inU x hU
    obtain ⟨run,even,uClass,_⟩ := classes x ⟨hP,hD.1.1⟩ hOutside
    obtain ⟨next,_,_,hcolor⟩ := run.even_color_has_odd_successor even (uClass.mp hU)
    have inP : g x ∈ P := by
      have step := (occupancy_true g.toEquiv P x 1).mp (next.filled _ next.before next.after)
      simpa [orbitPoint] using step
    obtain ⟨current,_,_,vClass⟩ := classes (g x) ⟨inP,hD.1.2⟩ (stable x hOutside).1
    have shift : ∀ j, orbitOccupancy g.toEquiv P (g x) j = orbitOccupancy g.toEquiv P x (j+1) := by
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [occupancy_true,occupancy_true]
      change orbitPoint g.toEquiv (g.toEquiv x) j ∈ P ↔ orbitPoint g.toEquiv x (j+1) ∈ P
      rw [orbitPoint_forward]
    obtain ⟨moved,eq,_⟩ := RunAt.shift (i := 0) (k := 1) next shift
    apply vClass.mpr
    rw [(current.same_ends moved).1,eq]
    omega
  · rintro _ ⟨x,⟨hV,hD⟩,rfl⟩
    obtain ⟨hP,hOutside⟩ := inV x hV
    obtain ⟨run,_,_,vClass⟩ := classes x ⟨hP,hD.1.1⟩ hOutside
    obtain ⟨prev,_,_,hcolor⟩ := run.odd_color_has_even_predecessor (vClass.mp hV)
    have inP : g.symm x ∈ P := by
      have step := (occupancy_true g.toEquiv P x (0-1)).mp (prev.filled _ prev.before prev.after)
      simpa [orbitPoint] using step
    obtain ⟨current,_,uClass,_⟩ := classes (g.symm x) ⟨inP,hD.2⟩ (stable x hOutside).2
    have shift : ∀ j, orbitOccupancy g.toEquiv P (g.symm x) j = orbitOccupancy g.toEquiv P x (j+(-1)) := by
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [occupancy_true,occupancy_true]
      change orbitPoint g.toEquiv (g.toEquiv.symm x) j ∈ P ↔ orbitPoint g.toEquiv x (j+(-1)) ∈ P
      rw [← sub_eq_add_neg,orbitPoint_backward]
    obtain ⟨moved,eq,_⟩ := RunAt.shift (i := 0) (k := -1) prev shift
    apply uClass.mpr
    rw [(current.same_ends moved).1,eq]
    change (0-(prev.left-(-1)))%2 = 0
    omega

theorem unambiguous_orbit_computes_color {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    {P A B : Set X} (x : X) (n : ℕ) (cover : A∪B = P)
    (transport : g '' A = B) (closedA : IsClosed A) (closedB : IsClosed B)
    (center : x ∈ interior P)
    (pastGap : false ∈ readPast (orbitOccupancy g.toEquiv P x) 0 n)
    (futureGap : false ∈ readFuture (orbitOccupancy g.toEquiv P x) 0 n)
    (generic : ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → orbitPoint g.toEquiv x j ∉ A∩B) :
    let w := windowVerdict (readPast (orbitOccupancy g.toEquiv P x) 0 n)
      (readFuture (orbitOccupancy g.toEquiv P x) 0 n)
    w.1 = true ∧ (x ∈ interior A ↔ w.2 = true) ∧ (x ∈ interior B ↔ w.2 = false) := by
  let occ := orbitOccupancy g.toEquiv P x
  have filled : occ 0 = true := (occupancy_true _ _ _ _).mpr (by simpa [orbitPoint] using interior_subset center)
  obtain ⟨run,left,right⟩ := run_of_window_gaps occ 0 n filled pastGap futureGap
  have pastBound : (readPast occ 0 n).idxOf false < n := by
    simpa [readPast] using List.idxOf_lt_length_of_mem pastGap
  have futureBound : (readFuture occ 0 n).idxOf false < n := by
    simpa [readFuture] using List.idxOf_lt_length_of_mem futureGap
  have hleft : -(n:ℤ) ≤ run.left := by rw [left]; omega
  have hright : run.right+1 ≤ (n:ℤ) := by rw [right]; omega
  have clear : ∀ j, run.left ≤ j → j ≤ run.right+1 → orbitPoint g.toEquiv x j ∉ A∩B :=
    fun j hl hr => generic j (hleft.trans hl) (hr.trans hright)
  obtain ⟨even,color⟩ := partition_forces_run g.toEquiv x cover transport occ
    (occupancy_true _ _ _) run clear
  have pair := window_matches_run run pastGap futureGap
  have inP := cover.symm ▸ interior_subset center
  have free : x ∉ A∩B := by simpa [orbitPoint] using generic 0 (by omega) (by omega)
  have first : x ∈ interior A ↔ x ∈ A := by
    refine ⟨fun h => interior_subset h,fun h => ?_⟩
    let O := interior P ∩ Bᶜ
    have openO : IsOpen O := isOpen_interior.inter closedB.isOpen_compl
    have inO : x ∈ O := ⟨center,fun hh => free ⟨h,hh⟩⟩
    have sub : O ⊆ A := by
      rintro y ⟨hP,hB⟩
      exact (show y ∈ A∪B from cover.symm ▸ interior_subset hP).resolve_right hB
    exact interior_maximal sub openO inO
  have second : x ∈ interior B ↔ x ∉ A := by
    refine ⟨fun h ha => free ⟨ha,interior_subset h⟩,fun notA => ?_⟩
    let O := interior P ∩ Aᶜ
    have openO : IsOpen O := isOpen_interior.inter closedA.isOpen_compl
    have sub : O ⊆ B := by
      rintro y ⟨hP,hA⟩
      exact (show y ∈ A∪B from cover.symm ▸ interior_subset hP).resolve_left hA
    exact interior_maximal sub openO ⟨center,notA⟩
  have xcolor : x ∈ A ↔ (0-run.left)%2 = 0 := by simpa [orbitPoint] using color
  refine ⟨pair.1.mpr even,first.trans (xcolor.trans pair.2.symm),?_⟩
  exact second.trans ((not_congr (xcolor.trans pair.2.symm)).trans Bool.eq_false_iff.symm)

end Polygon

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

noncomputable def windowGeneric (input : WindowInput) : Set (PlaneCoord) :=
  awayFromLines ((windowRows input).map (rowConstraint input.1))

theorem mem_windowGeneric (input : WindowInput) (z : PlaneCoord) :
    z ∈ windowGeneric input ↔ ∀ r ∈ windowRows input, rowGap input.1 r z ≠ 0 := by
  change (∀ r ∈ (windowRows input).map (rowConstraint input.1), r.1 z ≠ r.2) ↔ _
  have gap (r : SignRow) : ((rowConstraint input.1 r).1 z ≠ (rowConstraint input.1 r).2) ↔
      rowGap input.1 r z ≠ 0 := by
    change value input.1 r.1*z.1 + value input.1 r.2.1*z.2 ≠ value input.1 r.2.2.1 ↔
      value input.1 r.2.2.1 - (value input.1 r.1*z.1 + value input.1 r.2.1*z.2) ≠ 0
    exact ⟨fun h hz => h (sub_eq_zero.mp hz).symm,fun h hz => h (sub_eq_zero.mpr hz.symm)⟩
  constructor
  · intro h r hr
    exact (gap r).mp (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro h r hr
    obtain ⟨row,hw,rfl⟩ := List.mem_map.mp hr
    exact (gap row).mpr (h row hw)

theorem cell_is_generic (input : WindowInput) (m : List Bool) (z : PlaneCoord)
    (hz : z ∈ openRegion input.1 (signedRows (windowRows input) m)) :
    z ∈ windowGeneric input := by
  apply (mem_windowGeneric input z).mpr
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
  have h := (mem_signedRegion _ _ _ _).mp hz ⟨j,hj⟩
  simp only [Fin.getElem_fin] at h
  cases b : maskAt m j
  · exact (show rowGap input.1 (windowRows input)[j] z < 0 by simpa only [b,Bool.false_eq_true,if_false] using h).ne
  · exact (show 0 < rowGap input.1 (windowRows input)[j] z by simpa only [b,if_true] using h).ne'

theorem windowGeneric_open (input : WindowInput) : IsOpen (windowGeneric input) := by
  have openGap (rows : Rows) : IsOpen {z | ∀ r ∈ rows, rowGap input.1 r z ≠ 0} := by
    induction rows with
    | nil => simp
    | cons r rows ih =>
      have hc : Continuous (rowGap input.1 r) := by unfold rowGap; fun_prop
      have one : IsOpen {z | rowGap input.1 r z ≠ 0} := isOpen_ne.preimage hc
      convert one.inter ih using 1
      ext z
      simp
  convert openGap (windowRows input) using 1
  ext z
  exact mem_windowGeneric _ _

theorem windowGeneric_dense (input : WindowInput)
    (nonzero : ∀ r ∈ windowRows input, (rowConstraint input.1 r).1 ≠ 0) :
    Dense (windowGeneric input) := dense_awayFromLines _ (by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact nonzero r hr)

noncomputable def closedCodePolygon (d : ℕ) (rows : Rows) : Set (PlaneCoord) :=
  {z | ∀ r ∈ rows, 0 ≤ rowGap d r z}

theorem window_trace_correct (d : ℕ) (gcode : Motion) (g : (PlaneCoord) ≃ₜ (PlaneCoord))
    (g_agrees : evalMotion d gcode = g) (inverse_agrees : evalMotion d (transposeInverse d gcode) = g.symm)
    (n : ℕ) (rows : Rows) (m : List Bool) (z : PlaneCoord)
    (hm : m ∈ masks (windowRows (d,gcode,n,rows)).length)
    (hz : z ∈ openRegion d (signedRows (windowRows (d,gcode,n,rows)) m)) :
    let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) z
    (blockOccupied rows.length 0 m = true ↔ z ∈ closedCodePolygon d rows) ∧
      maskWindow rows.length n m = (readPast occ 0 n,readFuture occ 0 n) := by
  let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) z
  have generic := (mem_windowGeneric (d,gcode,n,rows) z).mp (cell_is_generic _ _ _ hz)
  let P := closedCodePolygon d rows
  have weakStrict (x : PlaneCoord) (free : ∀ r ∈ rows, rowGap d r x ≠ 0) :
      (∀ r ∈ rows, 0 < rowGap d r x) ↔ x ∈ P := by
    exact ⟨fun h r hr => (h r hr).le,fun h r hr => lt_of_le_of_ne (h r hr) (free r hr).symm⟩
  have central (r : SignRow) (hr : r ∈ rows) : rowGap d r z ≠ 0 :=
    generic r (List.mem_append_left _ (List.mem_append_left _ hr))
  have pulled_generic (f : Motion) (k : ℕ) (hk : k < n)
      (hf : f = gcode ∨ f = transposeInverse d gcode) (r : SignRow) (hr : r ∈ rows) :
      rowGap d r ((evalMotion d f)^[k+1] z) ≠ 0 := by
    let p := pullbackRow d (iterateMotion d f (k+1)) r
    have pBlock : p ∈ pullbackRows d (iterateMotion d f (k+1)) rows :=
      List.mem_map.mpr ⟨r,hr,rfl⟩
    have inList : p ∈ (pulledBlocks d f n rows).flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,pBlock⟩
    have pWindow : p ∈ windowRows (d,gcode,n,rows) := by
      rcases hf with hf | hf
      · subst f
        exact List.mem_append_right _ inList
      · subst f
        exact List.mem_append_left _ (List.mem_append_right _ inList)
    have free := generic p pWindow
    rwa [show p = pullbackRow d (iterateMotion d f (k+1)) r from rfl,
      rowGap_pullback,iterateMotion_correct] at free
  have toBits := block_mask_replays_motion d gcode n rows m (mem_masks.mp hm) z hz
  have forward (k : ℕ) :
      orbitPoint g.toEquiv z (0+((k:ℤ)+1)) = ((evalMotion d gcode)^[k+1]) z := by
    rw [g_agrees,zero_add,← Nat.cast_one,← Nat.cast_add]
    unfold orbitPoint
    rw [zpow_natCast,Equiv.Perm.coe_pow]
    rfl
  have backward (k : ℕ) :
      orbitPoint g.toEquiv z (0-((k:ℤ)+1)) =
        ((evalMotion d (transposeInverse d gcode))^[k+1]) z := by
    rw [inverse_agrees,zero_sub,← Nat.cast_one,← Nat.cast_add]
    unfold orbitPoint
    rw [zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    rfl
  refine ⟨toBits.1.trans (weakStrict z central),?_⟩
  apply Prod.ext
  · change (List.range n).map _ = (List.range n).map _
    apply List.map_congr_left
    intro k hk
    have hn := List.mem_range.mp hk
    apply Bool.eq_iff_iff.mpr
    rw [occupancy_true,backward]
    exact (toBits.2.1 k hn).trans (weakStrict _ (pulled_generic _ _ hn (Or.inr rfl)))
  · change (List.range n).map _ = (List.range n).map _
    apply List.map_congr_left
    intro k hk
    have hn := List.mem_range.mp hk
    apply Bool.eq_iff_iff.mpr
    rw [occupancy_true,forward]
    exact (toBits.2.2 k hn).trans (weakStrict _ (pulled_generic _ _ hn (Or.inl rfl)))

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode EffectivePlane Primrec
open RationalCode (Code)

def ratSub (a b : Code) : Code := RationalCode.add a (RationalCode.negate b)

theorem ratSub_correct (a b : Code) :
    RationalCode.value (ratSub a b) = RationalCode.value a - RationalCode.value b := by
  rw [ratSub,RationalCode.add_correct,RationalCode.negate_correct,sub_eq_add_neg]

def displacement (p q : RatPointCode) : RatPointCode := (ratSub q.1 p.1,ratSub q.2 p.2)

def linearValue (s p : RatPointCode) : Code :=
  RationalCode.add (RationalCode.multiply s.1 p.1) (RationalCode.multiply s.2 p.2)

def leftNormal (p q : RatPointCode) : RatPointCode :=
  let u := displacement p q
  (RationalCode.negate u.2,u.1)

def coordinateEq (a b : Code) : Bool :=
  decide (RationalCode.compareLE a b) && decide (RationalCode.compareLE b a)

def samePoint (p q : RatPointCode) : Bool := coordinateEq p.1 q.1 && coordinateEq p.2 q.2

def admissibleSupport (vertices : List RatPointCode) (p q : RatPointCode) : Bool :=
  let s := leftNormal p q
  !samePoint p q && vertices.all fun x =>
    decide (RationalCode.compareLE (linearValue s x) (linearValue s p))

def supportRow (p q : RatPointCode) : SignRow :=
  let s := leftNormal p q
  ((s.1,zeroRat),(s.2,zeroRat),(linearValue s p,zeroRat),false)

def supportRows (vertices : List RatPointCode) : Rows :=
  vertices.flatMap fun p => vertices.filterMap fun q =>
    if admissibleSupport vertices p q then some (supportRow p q) else none

theorem mem_supportRows (vertices : List RatPointCode) (r : SignRow) :
    r ∈ supportRows vertices ↔
      ∃ p ∈ vertices, ∃ q ∈ vertices, admissibleSupport vertices p q = true ∧ supportRow p q = r := by
  simp only [supportRows,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    split at h
    next hgood => exact ⟨p,hp,q,hq,hgood,Option.some.inj h⟩
    next _ => contradiction
  · rintro ⟨p,hp,q,hq,h,eq⟩
    exact ⟨p,hp,q,hq,by simp [h,eq]⟩

noncomputable def complexPoint (p : RatPointCode) : ℂ := complexRat (decodeRatPoint p)

private theorem detValue (p q w : RatPointCode) :
    (RationalCode.value (linearValue (leftNormal p q) w) : ℝ) =
      normalForm (complexPoint q-complexPoint p) (complexPoint w) := by
  simp [linearValue,leftNormal,displacement,ratSub_correct,RationalCode.add_correct,
    RationalCode.multiply_correct,RationalCode.negate_correct,complexPoint,complexRat,
    decodeRatPoint,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

theorem admissibleSupport_correct (vertices : List RatPointCode) (p q : RatPointCode) :
    admissibleSupport vertices p q = true ↔ complexPoint p ≠ complexPoint q ∧
      ∀ x ∈ vertices, normalForm (complexPoint q-complexPoint p) (complexPoint x-complexPoint p) ≤ 0 := by
  have same : samePoint p q = true ↔ complexPoint p = complexPoint q := by
    simp only [samePoint,coordinateEq,Bool.and_eq_true,decide_eq_true_eq,RationalCode.compareLE_correct]
    simp [complexPoint,complexRat,decodeRatPoint,Complex.ext_iff,Complex.mul_re,Complex.mul_im,
      le_antisymm_iff]
  have half (x : RatPointCode) :
      RationalCode.compareLE (linearValue (leftNormal p q) x) (linearValue (leftNormal p q) p) ↔
        normalForm (complexPoint q-complexPoint p) (complexPoint x-complexPoint p) ≤ 0 := by
    rw [RationalCode.compareLE_correct,map_sub,sub_nonpos,← detValue,← detValue]
    exact_mod_cast Iff.rfl
  have distinct : (!samePoint p q) = true ↔ complexPoint p ≠ complexPoint q := by
    cases hs : samePoint p q
    · simp [(not_congr same).mp (by simp [hs])]
    · simp [(same).mp hs]
  simp only [admissibleSupport,Bool.and_eq_true,distinct,List.all_eq_true,decide_eq_true_eq,half]

private theorem liftRatSupportRows (d : ℕ) (a : Code) : value d (a,zeroRat) = RationalCode.value a := by
  have zero : RationalCode.value zeroRat = 0 := by simp [zeroRat,RationalCode.value]
  simp only [value,ratPair,Quadratic.value,zero,Rat.cast_zero,zero_mul,add_zero]

private theorem supportRowGap (d : ℕ) (p q : RatPointCode) (z : PlaneCoord) :
    rowGap d (supportRow p q) z =
      let f := normalForm (complexPoint q-complexPoint p)
      f (complexPoint p)-f (planeAsComplex z) := by
  dsimp only
  rw [← detValue,planeAsComplex_apply]
  change value d ((linearValue (leftNormal p q) p),zeroRat) -
      (value d ((leftNormal p q).1,zeroRat)*z.1 + value d ((leftNormal p q).2,zeroRat)*z.2) = _
  simp only [liftRatSupportRows]
  apply congrArg (fun b : ℝ => (RationalCode.value (linearValue (leftNormal p q) p) : ℝ) - b)
  simp [leftNormal,displacement,ratSub_correct,RationalCode.negate_correct,complexPoint,complexRat,decodeRatPoint,
    Complex.mul_re,Complex.mul_im]
  ring

theorem supportRow_correct (d : ℕ) (p q : RatPointCode) (z : PlaneCoord) :
    0 ≤ rowGap d (supportRow p q) z ↔ normalForm (complexPoint q-complexPoint p)
      ((⟨z.1,z.2⟩ : ℂ)-complexPoint p) ≤ 0 := by
  rw [supportRowGap,planeAsComplex_apply,map_sub,sub_nonpos,sub_nonneg]

theorem supportRows_describe_hull (vertices : List RatPointCode) (d : ℕ)
    (a b c : RatPointCode) (ha : a ∈ vertices) (hb : b ∈ vertices) (hc : c ∈ vertices)
    (independent : normalForm (complexPoint b-complexPoint a) (complexPoint c-complexPoint a) ≠ 0)
    (z : PlaneCoord) :
    z ∈ closedCodePolygon d (supportRows vertices) ↔
      (⟨z.1,z.2⟩ : ℂ) ∈ convexHull ℝ (↑((vertices.map complexPoint).toFinset) : Set ℂ) := by
  classical
  let points := (vertices.map complexPoint).toFinset
  have point (v : RatPointCode) (hv : v ∈ vertices) : complexPoint v ∈ points :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
  have ex (x : ℂ) (hx : x ∈ points) : ∃ v ∈ vertices, complexPoint v = x :=
    List.mem_map.mp (List.mem_toFinset.mp hx)
  let x : ℂ := ⟨z.1,z.2⟩
  have hull := complex_hull_iff_pair_halfplanes points (point a ha) (point b hb) (point c hc) independent x
  constructor
  · intro hits
    apply hull.mpr
    intro p hp q hq line
    by_cases same : p = q
    · simp [same,normalForm_apply]
    obtain ⟨p0,hp0,rfl⟩ := ex p hp
    obtain ⟨q0,hq0,rfl⟩ := ex q hq
    have pass : admissibleSupport vertices p0 q0 = true :=
      (admissibleSupport_correct vertices p0 q0).mpr ⟨same,fun w hw => line (complexPoint w) (point w hw)⟩
    exact (supportRow_correct d p0 q0 z).mp
      (hits _ ((mem_supportRows vertices _).mpr ⟨p0,hp0,q0,hq0,pass,rfl⟩))
  · intro h r hr
    obtain ⟨p,hp,q,hq,pass,rfl⟩ := (mem_supportRows vertices r).mp hr
    have side := ((admissibleSupport_correct vertices p q).mp pass).2
    apply (supportRow_correct d p q z).mpr
    apply hull.mp h _ (point p hp) _ (point q hq)
    intro w hw
    obtain ⟨v,hv,rfl⟩ := ex w hw
    exact side v hv

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem ratNegatePrimrecSupportRows : Primrec RationalCode.negate := RationalCode.negate_primrec

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem ratSub_primrec : Primrec₂ ratSub :=
  (RationalCode.add_primrec.comp fst (ratNegatePrimrecSupportRows.comp snd)).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem leftNormal_primrec : Primrec₂ leftNormal := by
  let T := RatPointCode × RatPointCode
  have a : Primrec (fun x : T => ratSub x.2.1 x.1.1) := ratSub_primrec.comp (fst.comp snd) (fst.comp fst)
  have b : Primrec (fun x : T => ratSub x.2.2 x.1.2) := ratSub_primrec.comp (snd.comp snd) (snd.comp fst)
  exact (pair (ratNegatePrimrecSupportRows.comp b) a).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem linearValue_primrec : Primrec₂ linearValue := by
  let T := RatPointCode × RatPointCode
  have a : Primrec (fun x : T => RationalCode.multiply x.1.1 x.2.1) :=
    RationalCode.multiply_primrec.comp (fst.comp fst) (fst.comp snd)
  have b : Primrec (fun x : T => RationalCode.multiply x.1.2 x.2.2) :=
    RationalCode.multiply_primrec.comp (snd.comp fst) (snd.comp snd)
  exact (RationalCode.add_primrec.comp a b).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem coordinateEq_primrec : Primrec₂ coordinateEq := by
  have forward : Primrec (fun x : Code × Code => decide (RationalCode.compareLE x.1 x.2)) :=
    RationalCode.compareLE_primrec.decide
  exact (Primrec.and.comp forward (forward.comp (pair snd fst))).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem samePoint_primrec : Primrec₂ samePoint :=
  (Primrec.and.comp (coordinateEq_primrec.comp (fst.comp fst) (fst.comp snd))
    (coordinateEq_primrec.comp (snd.comp fst) (snd.comp snd))).to₂

private theorem allPrimrec {A B : Type*} [Primcodable A] [Primcodable B] {ls : A → List B}
    {f : A → B → Bool} (hp : Primrec ls) (hq : Primrec₂ f) :
    Primrec (fun a => (ls a).all (f a)) := _root_.Polygon.all_primrec hp hq

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem admissibleSupport_primrec :
    Primrec (fun x : List RatPointCode × RatPointCode × RatPointCode => admissibleSupport x.1 x.2.1 x.2.2) := by
  let T := List RatPointCode × RatPointCode × RatPointCode
  have p : Primrec (fun x : T => x.2.1) := fst.comp snd
  have q : Primrec (fun x : T => x.2.2) := snd.comp snd
  have norm := leftNormal_primrec.comp p q
  have atP := linearValue_primrec.comp norm p
  have atX : Primrec (fun x : T × RatPointCode => linearValue (leftNormal x.1.2.1 x.1.2.2) x.2) :=
    linearValue_primrec.comp (norm.comp fst) snd
  have checks : Primrec₂ (fun x : T => fun y =>
      decide (RationalCode.compareLE (linearValue (leftNormal x.2.1 x.2.2) y)
        (linearValue (leftNormal x.2.1 x.2.2) x.2.1))) :=
    (RationalCode.compareLE_primrec.decide.comp atX (atP.comp (fst : Primrec (fun z : T × RatPointCode => z.1)))).to₂
  exact Primrec.and.comp (Primrec.not.comp (samePoint_primrec.comp p q)) (allPrimrec fst checks)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem supportRow_primrec : Primrec₂ supportRow := by
  let T := RatPointCode × RatPointCode
  have norm : Primrec (fun x : T => leftNormal x.1 x.2) := leftNormal_primrec
  have constant := linearValue_primrec.comp norm (fst : Primrec (fun x : T => x.1))
  have lifted : Primrec (fun u : Code => (u,zeroRat)) := pair Primrec.id (const zeroRat)
  exact (pair (lifted.comp (fst.comp norm)) (pair (lifted.comp (snd.comp norm))
    (pair (lifted.comp constant) (const false)))).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem supportRows_primrec : Primrec supportRows := by
  let T := List RatPointCode × RatPointCode
  have step : Primrec₂ (fun (x : T) (q : RatPointCode) =>
      if admissibleSupport x.1 x.2 q then some (supportRow x.2 q) else none) := by
    have p : Primrec (fun z : T × RatPointCode => z.1.2) := snd.comp fst
    have verts : Primrec (fun z : T × RatPointCode => z.1.1) := fst.comp fst
    have test := admissibleSupport_primrec.comp (pair verts (pair p snd))
    have body := supportRow_primrec.comp p snd
    apply (Primrec.cond test (option_some.comp body) (const none)).to₂.of_eq
    intro x q
    cases admissibleSupport x.1 x.2 q <;> rfl
  exact list_flatMap Primrec.id (listFilterMap fst step).to₂

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase Primrec

def independentTriple (a b c : RatPointCode) : Bool :=
  !coordinateEq (linearValue (leftNormal a b) c) (linearValue (leftNormal a b) a)

def fullHull (vertices : List RatPointCode) : Bool :=
  vertices.any fun a => vertices.any fun b => vertices.any fun c => independentTriple a b c

private theorem independentTriple_correct (a b c : RatPointCode) :
    independentTriple a b c = true ↔
      normalForm (complexPoint b - complexPoint a) (complexPoint c - complexPoint a) ≠ 0 := by
  have notTrue (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [independentTriple,notTrue,ne_eq]
  apply not_congr
  rw [coordinateEq,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    RationalCode.compareLE_correct,RationalCode.compareLE_correct,
    map_sub,sub_eq_zero,← _root_.Polygon.CodedMotion.detValue,← _root_.Polygon.CodedMotion.detValue,Rat.cast_inj]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem fullHull_correct (vertices : List RatPointCode) :
    fullHull vertices = true ↔
      (interior (convexHull ℝ (complexPoint '' {v | v ∈ vertices}))).Nonempty := by
  rw [hull_interior_iff_noncollinear]
  simp only [fullHull,List.any_eq_true,independentTriple_correct,mem_image,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,h⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,h⟩
    exact ⟨a,ha,b,hb,c,hc,h⟩

private theorem anyPrimrec {A B : Type*} [Primcodable A] [Primcodable B] {ls : A → List B}
    {f : A → B → Bool} (hp : Primrec ls) (hq : Primrec₂ f) :
    Primrec (fun a => (ls a).any (f a)) := _root_.Polygon.any_primrec hp hq

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem independentTriple_primrec :
    Primrec (fun z : RatPointCode × RatPointCode × RatPointCode => independentTriple z.1 z.2.1 z.2.2) := by
  let T := RatPointCode × RatPointCode × RatPointCode
  have a : Primrec (fun z : T => z.1) := fst
  have b : Primrec (fun z : T => z.2.1) := fst.comp snd
  have c : Primrec (fun z : T => z.2.2) := snd.comp snd
  have normal := _root_.Polygon.CodedMotion.leftNormal_primrec.comp a b
  exact Primrec.not.comp (_root_.Polygon.CodedMotion.coordinateEq_primrec.comp (_root_.Polygon.CodedMotion.linearValue_primrec.comp normal c)
    (_root_.Polygon.CodedMotion.linearValue_primrec.comp normal a))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem fullHull_primrec : Primrec fullHull := by
  let A := List RatPointCode
  let B := A × RatPointCode
  let C := B × RatPointCode
  have test : Primrec₂ (fun (v : C) x => independentTriple v.1.2 v.2 x) :=
    (independentTriple_primrec.comp (pair (snd.comp (fst.comp fst)) (pair (snd.comp fst) snd))).to₂
  have inn := anyPrimrec (fst.comp (fst : Primrec (fun v : C => v.1))) test
  have med := anyPrimrec (fst : Primrec (fun v : B => v.1)) inn.to₂
  exact anyPrimrec Primrec.id med.to₂

theorem supported_hull_identity (vertices : List RatPointCode) (d : ℕ) (full : fullHull vertices = true) :
    planeAsComplex '' closedCodePolygon d (supportRows vertices) =
      convexHull ℝ (complexPoint '' {v | v ∈ vertices}) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,cert⟩ := (by
    simpa only [fullHull,List.any_eq_true,independentTriple_correct] using full :
      ∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices,
        normalForm (complexPoint b-complexPoint a) (complexPoint c-complexPoint a) ≠ 0)
  have same : (↑((vertices.map complexPoint).toFinset) : Set ℂ) = complexPoint '' {v | v ∈ vertices} := by
    ext z
    simp
  ext z
  rw [← same]
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa only [planeAsComplex_apply] using
      (supportRows_describe_hull vertices d a b c ha hb hc cert p).mp hp
  · intro h
    let p := planeAsComplex.symm z
    have eq : planeAsComplex p = z := planeAsComplex.apply_symm_apply z
    refine ⟨p,(supportRows_describe_hull vertices d a b c ha hb hc cert p).mpr ?_,eq⟩
    rwa [← planeAsComplex_apply,eq]

end Polygon.CodedMotion

namespace Polygon

open Set PolygonBase RegistryCode CodedMotion

private theorem original_vertices_in_complex (vertices : List RegistryVertex) :
    planeCoordinate '' (registeredVertex '' {c | c ∈ vertices}) =
      complexPoint '' {v | v ∈ vertices.map encodeVertex} := by
  rw [image_image]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨encodeVertex v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    exact (registeredVertex_correct v).symm
  · rintro ⟨w,hw,eq⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨v,hv,(registeredVertex_correct v).trans eq⟩

theorem original_hull_in_complex (vertices : List RegistryVertex) :
    planeCoordinate '' convexHull ℝ (registeredVertex '' {c | c ∈ vertices}) =
      convexHull ℝ (complexPoint '' {v | v ∈ vertices.map encodeVertex}) := by
  have imageHull := Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap.image_convexHull
    (registeredVertex '' {c | c ∈ vertices})
  have coordinate : (Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap :
      RegistryPlane → ℂ) = planeCoordinate := rfl
  rw [coordinate,original_vertices_in_complex] at imageHull
  exact imageHull

private theorem transport_isometric_split {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (h : X ≃ᵢ Y) (g : X ≃ᵢ X) (P : Set X) (split : RegularSplit g.toHomeomorph P) :
    RegularSplit ((h.symm.trans g).trans h).toHomeomorph (h '' P) :=
  regularSplit_transport h.toHomeomorph g.toHomeomorph P split

theorem registered_split_in_complex (vertices : List RegistryVertex) :
    (let P := convexHull ℝ (registeredVertex '' {c | c ∈ vertices})
     (interior P).Nonempty ∧ ∃ (g : RegistryPlane ≃ᵢ RegistryPlane), RegularSplit g.toHomeomorph P) ↔
    (let Q := convexHull ℝ (complexPoint '' {v | v ∈ vertices.map encodeVertex})
     (interior Q).Nonempty ∧ ∃ (g : ℂ ≃ᵢ ℂ), RegularSplit g.toHomeomorph Q) := by
  let P := convexHull ℝ (registeredVertex '' {c | c ∈ vertices})
  let Q := convexHull ℝ (complexPoint '' {v | v ∈ vertices.map encodeVertex})
  have image : planeCoordinate '' P = Q := original_hull_in_complex vertices
  have preimage : planeCoordinate.symm '' Q = P := by
    rw [← image,image_image]
    simp
  constructor
  · rintro ⟨inside,⟨g,split⟩⟩
    have full : (interior Q).Nonempty := by
      rw [← image]
      change (interior (planeCoordinate.toHomeomorph '' P)).Nonempty
      rw [← planeCoordinate.toHomeomorph.image_interior]
      exact inside.image planeCoordinate
    have new := transport_isometric_split planeCoordinate g P split
    rw [image] at new
    exact ⟨full,(planeCoordinate.symm.trans g).trans planeCoordinate,new⟩
  · rintro ⟨inside,⟨g,split⟩⟩
    have full : (interior P).Nonempty := by
      rw [← preimage]
      change (interior (planeCoordinate.symm.toHomeomorph '' Q)).Nonempty
      rw [← planeCoordinate.symm.toHomeomorph.image_interior]
      exact inside.image planeCoordinate.symm
    have new := transport_isometric_split planeCoordinate.symm g Q split
    rw [preimage] at new
    exact ⟨full,(planeCoordinate.trans g).trans planeCoordinate.symm,new⟩

end Polygon

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec
open scoped ComplexConjugate

private def conjugateRatPoint (p : RatPointCode) : RatPointCode :=
  (p.1, RationalCode.negate p.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem conjugateRatPoint_primrec : Primrec conjugateRatPoint :=
  pair fst (_root_.Polygon.CodedMotion.ratNegatePrimrecRayCode.comp snd)

private theorem conjugateRatPoint_length (p : RatPointCode) :
    lengthSquared (decodeRatPoint (conjugateRatPoint p)) = lengthSquared (decodeRatPoint p) := by
  simp [lengthSquared, decodeRatPoint, conjugateRatPoint, RationalCode.negate_correct]

private theorem conjugateRatPoint_numerator (p q : RatPointCode) :
    rayNumerator (decodeRatPoint (conjugateRatPoint p)) (decodeRatPoint q) =
      normalNumerator (decodeRatPoint p) (decodeRatPoint q) := by
  simp [rayNumerator, normalNumerator, decodeRatPoint, conjugateRatPoint,
    RationalCode.negate_correct, sub_eq_add_neg]

def reflectionCoefficient (p q : RatPointCode) : ℕ × (Coefficients × Coefficients) :=
  rayCoefficient (conjugateRatPoint p) q

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem reflectionCoefficient_primrec : Primrec₂ reflectionCoefficient :=
  (rayCoefficient_primrec.comp (conjugateRatPoint_primrec.comp fst) snd).to₂

theorem reflectionCoefficient_correct (p q : RatPointCode)
    (hp : 0 < lengthSquared (decodeRatPoint p)) (hq : 0 < lengthSquared (decodeRatPoint q)) :
    evalCoefficient (reflectionCoefficient p q).1 (reflectionCoefficient p q).2 =
      PolygonBase.normalize (decodeRatPoint q) * PolygonBase.normalize (decodeRatPoint p) := by
  have hp' : 0 < lengthSquared (decodeRatPoint (conjugateRatPoint p)) := by
    simpa only [conjugateRatPoint_length] using hp
  rw [reflectionCoefficient, rayCoefficient_correct _ _ hp' hq]
  have realNonneg : 0 ≤ (lengthSquared (decodeRatPoint p) : ℝ) := by exact_mod_cast hp.le
  unfold normalizedRatio PolygonBase.normalize
  rw [conjugateRatPoint_length, conjugateRatPoint_numerator, complexRat_normal, Rat.cast_mul,
    Real.sqrt_mul realNonneg, Complex.ofReal_mul, div_mul_div_comm]
  rw [mul_comm (↑(Real.sqrt (lengthSquared (decodeRatPoint p) : ℝ)) : ℂ)]

def affineReflect (u offset : Coefficients × Coefficients) : Motion :=
  ((u.1,u.2,offset.1),(u.2,negate u.1,offset.2))

theorem affineReflect_correct (d : ℕ) (u offset : Coefficients × Coefficients) (z : PlaneCoord) :
    let w := evalMotion d (affineReflect u offset) z
    (⟨w.1,w.2⟩ : ℂ) = evalCoefficient d u * conj (⟨z.1,z.2⟩ : ℂ) + evalCoefficient d offset := by
  apply Complex.ext <;>
    simp only [evalMotion, evalForm, affineReflect, evalCoefficient, value_negate, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem affineReflect_primrec : Primrec₂ affineReflect := by
  let T := (Coefficients × Coefficients) × (Coefficients × Coefficients)
  have c : Primrec (fun z : T => z.1.1) := fst.comp fst
  have s : Primrec (fun z : T => z.1.2) := snd.comp fst
  have x : Primrec (fun z : T => z.2.1) := fst.comp snd
  have y : Primrec (fun z : T => z.2.2) := snd.comp snd
  have nc := Primrec.comp _root_.Polygon.CodedMotion.codeNegatePrimrec c
  exact (pair (pair c (pair s x)) (pair s (pair nc y))).to₂

private def midpointRat (a b : RatPointCode) : RatPointCode :=
  let mean := fun x y => RationalCode.multiply (1,0,1) (RationalCode.add x y)
  (mean a.1 b.1,mean a.2 b.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem midpointRat_primrec : Primrec₂ midpointRat := by
  let T := RatPointCode × RatPointCode
  have mean : Primrec₂ (fun x y => RationalCode.multiply (1,0,1) (RationalCode.add x y)) :=
    (RationalCode.multiply_primrec.comp (const (1,0,1)) RationalCode.add_primrec).to₂
  have a : Primrec (fun x : T => x.1) := fst
  have b : Primrec (fun x : T => x.2) := snd
  exact (pair (mean.comp (fst.comp a) (fst.comp b)) (mean.comp (snd.comp a) (snd.comp b))).to₂

set_option maxHeartbeats 1000000 in
private theorem midpointRat_complex (a b : RatPointCode) :
    complexRat (decodeRatPoint (midpointRat a b)) =
      (complexRat (decodeRatPoint a) + complexRat (decodeRatPoint b)) / (↑(2 : ℝ) : ℂ) := by
  have half : RationalCode.value (1,0,1) = (1/2 : ℚ) := by
    norm_num [RationalCode.value, RationalCode.denominator]
  apply Complex.ext <;>
    simp only [_root_.Polygon.CodedMotion.complexRat_coordinates, midpointRat, decodeRatPoint, RationalCode.add_correct,
      RationalCode.multiply_correct, half, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
      Complex.add_im] <;> ring

private theorem conjugateRatPoint_complex (p : RatPointCode) :
    complexRat (decodeRatPoint (conjugateRatPoint p)) = conj (complexRat (decodeRatPoint p)) := by
  apply Complex.ext <;>
    simp [_root_.Polygon.CodedMotion.complexRat_coordinates, decodeRatPoint, conjugateRatPoint, RationalCode.negate_correct]

def reflectionAtMidpoint (input : RotationPlacement) : Motion :=
  let (d,u,a,b) := input
  let mid := midpointRat a b
  let r := placeRotation (d,u,conjugateRatPoint mid,mid)
  affineReflect u (r.1.2.2,r.2.2.2)

theorem reflectionAtMidpoint_correct (d : ℕ) (u : Coefficients × Coefficients)
    (a b : RatPointCode) (z : PlaneCoord) :
    let mid := (complexRat (decodeRatPoint a) + complexRat (decodeRatPoint b)) / (↑(2 : ℝ) : ℂ)
    let w := evalMotion d (reflectionAtMidpoint (d,u,a,b)) z
    (⟨w.1,w.2⟩ : ℂ) = evalCoefficient d u * conj ((⟨z.1,z.2⟩ : ℂ)-mid) + mid := by
  let mid := midpointRat a b
  let r := placeRotation (d,u,conjugateRatPoint mid,mid)
  have coord : evalMotion d (reflectionAtMidpoint (d,u,a,b)) z = evalMotion d r (z.1,-z.2) := by
    apply Prod.ext <;>
      simp only [reflectionAtMidpoint, r, mid, affineReflect, placeRotation, evalMotion, evalForm,
        value_negate] <;> ring
  have cz : (⟨z.1,-z.2⟩ : ℂ) = conj (⟨z.1,z.2⟩ : ℂ) := by
    apply Complex.ext <;> simp
  dsimp only
  rw [coord]
  simpa only [mid, cz, conjugateRatPoint_complex, midpointRat_complex, map_sub] using
    placeRotation_correct d u (conjugateRatPoint mid) mid (z.1,-z.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem reflectionAtMidpoint_primrec : Primrec reflectionAtMidpoint := by
  let T := RotationPlacement
  have d : Primrec (fun x : T => x.1) := fst
  have u : Primrec (fun x : T => x.2.1) := fst.comp snd
  have a : Primrec (fun x : T => x.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun x : T => x.2.2.2) := snd.comp (snd.comp snd)
  let mid := fun x : T => midpointRat x.2.2.1 x.2.2.2
  have m : Primrec mid := midpointRat_primrec.comp a b
  have placedArgs : Primrec (fun x : T => (x.1,x.2.1,conjugateRatPoint (mid x),mid x)) :=
    pair d (pair u (pair (Primrec.comp conjugateRatPoint_primrec m) m))
  have offset : Primrec (fun r : Motion => (r.1.2.2,r.2.2.2)) :=
    pair (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))
  exact (affineReflect_primrec.comp u
    (Primrec.comp offset (Primrec.comp placeRotation_primrec placedArgs))).of_eq (by
      rintro ⟨d,u,a,b⟩
      rfl)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec FieldCode

abbrev FieldPoint := Coefficients × Coefficients
abbrev CrossingInput := ℕ × FieldPoint × FieldPoint × SignRow

def fieldSub (a b : Coefficients) : Coefficients := add a (negate b)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem fieldSub_primrec : Primrec₂ fieldSub :=
  (_root_.Polygon.CodedMotion.codeAddPrimrec.comp fst (_root_.Polygon.CodedMotion.codeNegatePrimrec.comp snd)).to₂

private theorem fieldSub_correct (d : ℕ) (a b : Coefficients) :
    value d (fieldSub a b) = value d a - value d b := by
  simp [fieldSub,value_add,value_negate,sub_eq_add_neg]

noncomputable def fieldPoint (d : ℕ) (x : FieldPoint) : PlaneCoord := (value d x.1,value d x.2)

def axisInterception (input : CrossingInput) : Coefficients :=
  let (d,m,v,r) := input
  let n : FieldPoint := (r.1,r.2.1)
  multiply d (fieldSub r.2.2.1 (dot d n m)) (inverseCode d (dot d n v))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem axisInterception_primrec : Primrec axisInterception := by
  let T := CrossingInput
  have d : Primrec (fun z : T => z.1) := fst
  have m : Primrec (fun z : T => z.2.1) := fst.comp snd
  have v : Primrec (fun z : T => z.2.2.1) := fst.comp (snd.comp snd)
  have r : Primrec (fun z : T => z.2.2.2) := snd.comp (snd.comp snd)
  have n : Primrec (fun z : T => (z.2.2.2.1,z.2.2.2.2.1)) :=
    pair (fst.comp r) (fst.comp (snd.comp r))
  have h := fst.comp (snd.comp (snd.comp r))
  let origin (z : T) := dot z.1 (z.2.2.2.1,z.2.2.2.2.1) z.2.1
  let view (z : T) := dot z.1 (z.2.2.2.1,z.2.2.2.2.1) z.2.2.1
  have atM : Primrec origin := _root_.Polygon.CodedMotion.primrec_dot d n m
  have atV : Primrec view := _root_.Polygon.CodedMotion.primrec_dot d n v
  let numerator (z : T) := fieldSub z.2.2.2.2.2.1 (origin z)
  let denominatorInv (z : T) := inverseCode z.1 (view z)
  have pn : Primrec numerator := fieldSub_primrec.comp h atM
  have pi : Primrec denominatorInv := inverseCode_primrec.comp d atV
  have packed := pair d (pair pn pi)
  exact (_root_.Polygon.CodedMotion.codeMultiplyPrimrec.comp packed).of_eq (by rintro ⟨d,m,v,r⟩; rfl)

private theorem dot_code_correct (d : ℕ) (a b : FieldPoint) :
    value d (dot d a b) = value d a.1 * value d b.1 + value d a.2 * value d b.2 := by
  simp [dot,value_add,value_multiply]

theorem axisInterception_correct (d : ℕ) (m v : FieldPoint) (r : SignRow)
    (nonzero : value d (dot d (r.1,r.2.1) v) ≠ 0) :
    value d (axisInterception (d,m,v,r)) =
      rowGap d r (fieldPoint d m) / value d (dot d (r.1,r.2.1) v) := by
  simp only [axisInterception,value_multiply,fieldSub_correct,inverseCode_correct _ _ nonzero,div_eq_mul_inv]
  rw [dot_code_correct]
  rfl

def axisColumn (u : FieldPoint) (second : Bool) : FieldPoint :=
  bif second then (u.2,fieldSub oneCoeff u.1) else (add oneCoeff u.1,u.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem axisColumn_primrec : Primrec₂ axisColumn := by
  let T := FieldPoint × Bool
  have c : Primrec (fun z : T => z.1.1) := fst.comp fst
  have s : Primrec (fun z : T => z.1.2) := snd.comp fst
  exact (Primrec.cond snd (pair s (fieldSub_primrec.comp (const oneCoeff) c))
    (pair (_root_.Polygon.CodedMotion.codeAddPrimrec.comp (const oneCoeff) c) s)).to₂

abbrev ShiftInput := ℕ × Motion × FieldPoint × Coefficients

def shiftAlong (input : ShiftInput) : Motion :=
  let (d,f,v,k) := input
  let update := fun (r : Form) (v : Coefficients) =>
    (r.1,r.2.1,add r.2.2 (multiply d k v))
  (update f.1 v.1,update f.2 v.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem shiftAlong_primrec : Primrec shiftAlong := by
  let T := ShiftInput
  have d : PrimrecWitness (fun z : T => z.1) := PrimrecWitness.fst
  have f : PrimrecWitness (fun z : T => z.2.1) := PrimrecWitness.fst.comp PrimrecWitness.snd
  have v : PrimrecWitness (fun z : T => z.2.2.1) :=
    PrimrecWitness.fst.comp (PrimrecWitness.snd.comp PrimrecWitness.snd)
  have k : PrimrecWitness (fun z : T => z.2.2.2) :=
    PrimrecWitness.snd.comp (PrimrecWitness.snd.comp PrimrecWitness.snd)
  have mul : PrimrecWitness (fun z : ℕ × Coefficients × Coefficients =>
      multiply z.1 z.2.1 z.2.2) := ⟨_root_.Polygon.CodedMotion.codeMultiplyPrimrec⟩
  have addCoeff : PrimrecWitness (fun z : Coefficients × Coefficients => add z.1 z.2) :=
    ⟨_root_.Polygon.CodedMotion.codeAddPrimrec⟩
  have output {r : T → Form} {w : T → Coefficients}
      (hr : PrimrecWitness r) (hw : PrimrecWitness w) :
      PrimrecWitness (fun z => ((r z).1,(r z).2.1,add (r z).2.2 (multiply z.1 z.2.2.2 (w z)))) := by
    have right := PrimrecWitness.snd.comp hr
    have scale := mul.comp (PrimrecWitness.pair d (PrimrecWitness.pair k hw))
    have shift := addCoeff.comp (PrimrecWitness.pair (PrimrecWitness.snd.comp right) scale)
    exact PrimrecWitness.pair (PrimrecWitness.fst.comp hr)
      (PrimrecWitness.pair (PrimrecWitness.fst.comp right) shift)
  have left := output (PrimrecWitness.fst.comp f) (PrimrecWitness.fst.comp v)
  have right := output (PrimrecWitness.snd.comp f) (PrimrecWitness.snd.comp v)
  exact (PrimrecWitness.pair left right).proof.of_eq (by rintro ⟨d,f,v,k⟩; rfl)

theorem shiftAlong_correct (d : ℕ) (f : Motion) (v : FieldPoint) (k : Coefficients) (z : PlaneCoord) :
    evalMotion d (shiftAlong (d,f,v,k)) z =
      evalMotion d f z + (value d k * value d v.1,value d k * value d v.2) := by
  apply Prod.ext <;>
    simp only [evalMotion,evalForm,shiftAlong,value_add,value_multiply,Prod.fst_add,Prod.snd_add] <;> ring

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase EffectivePlane QuadraticCode

def strictCoreRows (input : WindowInput) : Rows :=
  (windowRows input).map (signRow true)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem strictCoreRows_primrec : Primrec strictCoreRows :=
  Primrec.list_map windowRows_primrec
    ((signRow_primrec.comp (Primrec.const true) Primrec.snd).to₂)

def outsideMasks (input : WindowInput) : List (List Bool) :=
  (masks (windowRows input).length).filter fun mask => !(mask.all id)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem outsideMasks_primrec : Primrec outsideMasks := by
  have outside := Primrec.not.comp _root_.Polygon.CodedMotion.all_bits
  have outsidePred : PrimrecPred (fun mask : List Bool => (!mask.all id : Bool) = true) :=
    Primrec.primrecPred (by simpa only [Bool.decide_coe] using outside)
  refine ((Primrec.listFilter outsidePred).comp
    (_root_.Polygon.CodedMotion.masksPrimrec.comp (Primrec.list_length.comp windowRows_primrec))).of_eq ?_
  intro input
  simp only [outsideMasks, Bool.decide_coe]

theorem mem_outsideMasks (input : WindowInput) (mask : List Bool) :
    mask ∈ outsideMasks input ↔ mask ∈ masks (windowRows input).length ∧ mask.all id = false := by
  simp [outsideMasks]

noncomputable def periodicExteriorCells (input : WindowInput) : List WindowCell :=
  (outsideMasks input).filterMap (maybeCell input)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

private theorem periodicExteriorCells_primrec : Primrec periodicExteriorCells :=
  Primrec.listFilterMap outsideMasks_primrec _root_.Polygon.CodedMotion.maybeCell_primrec

theorem mem_periodicExteriorCells (input : WindowInput) (cell : WindowCell) :
    cell ∈ periodicExteriorCells input ↔
      ∃ mask ∈ masks (windowRows input).length,
        mask.all id = false ∧ maybeCell input mask = some cell := by
  simp only [periodicExteriorCells, List.mem_filterMap, mem_outsideMasks, and_assoc]

noncomputable def periodicCoreFeasible (input : WindowInput) : Bool :=
  check (model input.1) (strictCoreRows input)

noncomputable def periodicFixedDecision (input : WindowInput) : Bool :=
  bif periodicCoreFeasible input then
    let cells := periodicExteriorCells input
    (input.2.2.1 % 2 == 0) && (cells.all fun c => c.2.1) &&
      connectedRegions input.1 (strictCoreRows input :: colorCells cells false) &&
      connectedRegions input.1 (strictCoreRows input :: colorCells cells true)
  else windowDecision input

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

theorem periodicFixedDecision_computable : Computable periodicFixedDecision := by
  open Primrec in
  have d : Primrec (fun x : WindowInput => x.1) := fst
  have hasCore := _root_.PolygonBase.QuadraticCode.pCheck.comp d strictCoreRows_primrec
  have horizon : Primrec (fun x : WindowInput => x.2.2.1) := fst.comp (snd.comp snd)
  have even := Primrec.beq.comp (nat_mod.comp horizon (const 2)) (const 0)
  have insert : Primrec₂ (fun x rows => strictCoreRows x :: rows) :=
    (list_cons.comp (strictCoreRows_primrec.comp fst) snd).to₂
  have accept := _root_.Polygon.CodedMotion.validColorLists_primrec periodicExteriorCells_primrec insert
  have answer : Primrec periodicFixedDecision := by
    refine (cond hasCore (Primrec.and.comp even accept) _root_.Polygon.CodedMotion.windowDecision_primrec).of_eq ?_
    intro x
    change (bif periodicCoreFeasible x then _ else windowDecision x) = periodicFixedDecision x
    simp only [periodicFixedDecision, Bool.and_assoc]
  exact answer.to_comp

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

theorem interior_weakCell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : List (LinearConstraint E)) (nonzero : ∀ r ∈ rows, r.1 ≠ 0) :
    interior (weakCell rows) = strictCell rows := by
  induction rows with
  | nil => simp [weakCell,strictCell]
  | cons r rows ih =>
    have eqW : weakCell (r::rows) = (r.1 ⁻¹' Iic r.2) ∩ weakCell rows := by
      ext x
      simp [weakCell]
    have eqS : strictCell (r::rows) = (r.1 ⁻¹' Iio r.2) ∩ strictCell rows := by
      ext x
      simp [strictCell]
    obtain ⟨y,hy⟩ : ∃ y, r.1 y ≠ 0 := by
      by_contra! all
      exact nonzero r List.mem_cons_self (ContinuousLinearMap.ext all)
    have onto : Function.Surjective r.1 := by
      intro t
      exact ⟨(t/r.1 y) • y,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]⟩
    have hOpen : IsOpenMap (r.1 : E → ℝ) := r.1.toLinearMap.isOpenMap_of_finiteDimensional onto
    have hi : interior (r.1 ⁻¹' Iic r.2) = r.1 ⁻¹' Iio r.2 := by
      rw [← hOpen.preimage_interior_eq_interior_preimage r.1.continuous,interior_Iic]
    rw [eqW,eqS,interior_inter,hi,ih (fun s hs => nonzero s (List.mem_cons_of_mem _ hs))]

theorem closedCode_as_weakCell (d : ℕ) (rows : Rows) :
    closedCodePolygon d rows = weakCell (rows.map (rowConstraint d)) := by
  ext x
  change (∀ r ∈ rows, 0 ≤ rowGap d r x) ↔
    ∀ r ∈ rows.map (rowConstraint d), r.1 x ≤ r.2
  have per (r : SignRow) : 0 ≤ rowGap d r x ↔ (rowConstraint d r).1 x ≤ (rowConstraint d r).2 := by
    change 0 ≤ _ - _ ↔ _
    exact sub_nonneg
  constructor
  · intro h _ hr
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hr
    exact (per r).mp (h r hm)
  · intro h r hr
    exact (per r).mpr (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem interior_closedCodePolygon (d : ℕ) (rows : Rows) (nonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0) :
    interior (closedCodePolygon d rows) = openRegion d rows := by
  rw [closedCode_as_weakCell]
  exact interior_weakCell_eq _ (by
    intro r hr
    obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
    exact nonzero r0 hr0)

theorem strictCoreRows_open (input : WindowInput) :
    openRegion input.1 (strictCoreRows input) = openRegion input.1 (windowRows input) := by
  have unchanged (r : SignRow) : rowConstraint input.1 (signRow true r) = rowConstraint input.1 r := rfl
  simp only [openRegion,strictCoreRows,List.map_map,Function.comp_def,unchanged]

theorem periodicCoreFeasible_iff_interior (input : WindowInput)
    (nonzero : ∀ r ∈ windowRows input, (rowConstraint input.1 r).1 ≠ 0) :
    periodicCoreFeasible input = true ↔
      (interior (closedCodePolygon input.1 (windowRows input))).Nonempty := by
  rw [periodicCoreFeasible,feasible_iff_openRegion_nonempty,strictCoreRows_open,
    interior_closedCodePolygon _ _ nonzero]
  intro r hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode EffectivePlane

theorem rowGap_eq_sub (d : ℕ) (r : SignRow) (x : PlaneCoord) :
    rowGap d r x = (rowConstraint d r).2 - (rowConstraint d r).1 x := rfl

theorem nonzero_pullbackRow (d : ℕ) (g : Motion) (onto : Function.Surjective (evalMotion d g))
    {r : SignRow} (nonzero : (rowConstraint d r).1 ≠ 0) :
    (rowConstraint d (pullbackRow d g r)).1 ≠ 0 := by
  intro vanished
  apply nonzero
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := onto x
  obtain ⟨z,hz⟩ := onto 0
  have pair : rowGap d (pullbackRow d g r) y = rowGap d (pullbackRow d g r) z := by
    rw [rowGap_eq_sub,rowGap_eq_sub,vanished]
    rfl
  rw [rowGap_pullback,rowGap_pullback,hy,hz,rowGap_eq_sub,rowGap_eq_sub,map_zero,sub_zero] at pair
  exact sub_eq_self.mp pair

theorem nonzero_windowRows (d : ℕ) (g : Motion) (n : ℕ) (rows : Rows)
    (onto : Function.Surjective (evalMotion d g))
    (ontoInv : Function.Surjective (evalMotion d (transposeInverse d g)))
    (nonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0) :
    ∀ r ∈ windowRows (d,g,n,rows), (rowConstraint d r).1 ≠ 0 := by
  have pulled (f : Motion) (ontoF : Function.Surjective (evalMotion d f)) :
      ∀ row ∈ (pulledBlocks d f n rows).flatten, (rowConstraint d row).1 ≠ 0 := by
    intro row hr
    obtain ⟨block,hm,hr0⟩ := List.mem_flatten.mp hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hr0
    apply nonzero_pullbackRow d _ _ (nonzero r h)
    have eq : evalMotion d (iterateMotion d f (k+1)) = (evalMotion d f)^[k+1] :=
      funext (iterateMotion_correct d f (k+1))
    exact eq.symm ▸ ontoF.iterate (k+1)
  intro row hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with central | backwards
    · exact nonzero row central
    · exact pulled _ ontoInv row backwards
  · exact pulled _ onto row h

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode Primrec FieldCode
open scoped ComplexConjugate

abbrev CenterInput := ℕ × FieldPoint × FieldPoint

def offsetCenter (input : CenterInput) : FieldPoint :=
  let (d,u,b) := input
  let t := fieldSub oneCoeff u.1
  let s := u.2
  let den := add (multiply d t t) (multiply d s s)
  let inv := inverseCode d den
  (multiply d inv (fieldSub (multiply d t b.1) (multiply d s b.2)),
   multiply d inv (add (multiply d s b.1) (multiply d t b.2)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem offsetCenter_primrec : Primrec offsetCenter := by
  have d : PrimrecWitness (fun z : CenterInput => z.1) := PrimrecWitness.fst
  have u : PrimrecWitness (fun z : CenterInput => z.2.1) :=
    PrimrecWitness.fst.comp PrimrecWitness.snd
  have b : PrimrecWitness (fun z : CenterInput => z.2.2) :=
    PrimrecWitness.snd.comp PrimrecWitness.snd
  have one : PrimrecWitness (fun _ : CenterInput => oneCoeff) := ⟨Primrec.const _⟩
  have sub : PrimrecWitness (fun z : Coefficients × Coefficients => fieldSub z.1 z.2) :=
    ⟨_root_.Polygon.CodedMotion.fieldSub_primrec⟩
  have plus : PrimrecWitness (fun z : Coefficients × Coefficients => add z.1 z.2) :=
    ⟨_root_.Polygon.CodedMotion.codeAddPrimrec⟩
  have mul : PrimrecWitness (fun z : ℕ × Coefficients × Coefficients =>
      multiply z.1 z.2.1 z.2.2) := ⟨_root_.Polygon.CodedMotion.codeMultiplyPrimrec⟩
  have inv : PrimrecWitness (fun z : ℕ × Coefficients => inverseCode z.1 z.2) :=
    ⟨inverseCode_primrec⟩
  have product {f g : CenterInput → Coefficients} (hf : PrimrecWitness f) (hg : PrimrecWitness g) :
      PrimrecWitness (fun z => multiply z.1 (f z) (g z)) :=
    mul.comp (PrimrecWitness.pair d (PrimrecWitness.pair hf hg))
  have t := sub.comp (PrimrecWitness.pair one (PrimrecWitness.fst.comp u))
  have s := PrimrecWitness.snd.comp u
  have bx := PrimrecWitness.fst.comp b
  have by' := PrimrecWitness.snd.comp b
  have denom := plus.comp (PrimrecWitness.pair (product t t) (product s s))
  have reciprocal := inv.comp (PrimrecWitness.pair d denom)
  have realPart := sub.comp (PrimrecWitness.pair (product t bx) (product s by'))
  have imagPart := plus.comp (PrimrecWitness.pair (product s bx) (product t by'))
  exact (PrimrecWitness.pair (product reciprocal realPart) (product reciprocal imagPart)).proof.of_eq
    (by rintro ⟨d,u,b⟩; rfl)

private theorem one_coeff (d : ℕ) : value d oneCoeff = 1 := by
  have identity := iterateMotion_correct d identityMotion 0 (1,0)
  have z : value d zeroCoeff = 0 := (model d).zero_correct
  simpa only [iterateMotion,evalMotion,evalForm,Function.iterate_zero,id_eq,identityMotion,
    z,mul_one,mul_zero,add_zero] using congrArg Prod.fst identity

theorem offsetCenter_correct (d : ℕ) (u b : FieldPoint) (different : evalCoefficient d u ≠ 1) :
    evalCoefficient d (offsetCenter (d,u,b)) =
      evalCoefficient d b / (1 - evalCoefficient d u) := by
  have eqU : ((1 : ℂ) - evalCoefficient d u).re = 1 - value d u.1 := rfl
  have imU : ((1 : ℂ) - evalCoefficient d u).im = -value d u.2 := by
    simp [evalCoefficient]
  let den := add (multiply d (fieldSub oneCoeff u.1) (fieldSub oneCoeff u.1)) (multiply d u.2 u.2)
  have valueDen : value d den = normSq (1 - evalCoefficient d u) := by
    simp only [den,value_add,value_multiply,_root_.Polygon.CodedMotion.fieldSub_correct,one_coeff,Complex.normSq_apply,eqU,imU]
    ring
  have denNonzero : value d den ≠ 0 := by
    rw [valueDen]
    exact mt normSq_eq_zero.mp (sub_ne_zero.mpr different.symm)
  have inv : value d (inverseCode d den) = (normSq (1-evalCoefficient d u))⁻¹ := by
    rw [inverseCode_correct _ _ denNonzero,valueDen]
  apply Complex.ext
  · change value d (multiply d (inverseCode d den) _) =
      (evalCoefficient d b / (1-evalCoefficient d u)).re
    rw [value_multiply,inv,_root_.Polygon.CodedMotion.fieldSub_correct,value_multiply,value_multiply,
      _root_.Polygon.CodedMotion.fieldSub_correct,one_coeff,Complex.div_re,eqU,imU]
    simp only [div_eq_mul_inv,evalCoefficient]
    ring
  · change value d (multiply d (inverseCode d den) _) =
      (evalCoefficient d b / (1-evalCoefficient d u)).im
    rw [value_multiply,inv,value_add,value_multiply,value_multiply,
      _root_.Polygon.CodedMotion.fieldSub_correct,one_coeff,Complex.div_im,eqU,imU]
    simp only [div_eq_mul_inv,evalCoefficient]
    ring

set_option maxHeartbeats 1000000 in
theorem outside_coded_interior_support (d : ℕ) (rows : Rows)
    (nonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (center : PlaneCoord) (outside : center ∉ interior (closedCodePolygon d rows)) :
    ∃ r ∈ rows, rowGap d r center ≤ 0 ∧
      ∀ x ∈ closedCodePolygon d rows,
        0 ≤ ((⟨-value d r.2.1,-value d r.1⟩ : ℂ) *
          ((⟨x.1,x.2⟩ : ℂ)-(⟨center.1,center.2⟩ : ℂ))).im := by
  rw [interior_closedCodePolygon _ _ nonzero] at outside
  have bad : ∃ r ∈ rows, rowGap d r center ≤ 0 := by
    by_contra! h
    apply outside
    change ∀ r ∈ rows.map (rowConstraint d), r.1 center < r.2
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have pos := h s hs
    rwa [rowGap_eq_sub,sub_pos] at pos
  obtain ⟨r,hr,hcenter⟩ := bad
  refine ⟨r,hr,hcenter,?_⟩
  intro x hx
  have inside := hx r hr
  change 0 ≤ _ - (_ * _ + _ * _) at inside
  change _ - (_ * _ + _ * _) ≤ 0 at hcenter
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im]
  linarith only [inside,hcenter]

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec

abbrev MotionCode := ℕ × Motion

def coefficientEq (d : ℕ) (a b : Coefficients) : Bool := le d a b && le d b a

theorem coefficientEq_correct (d : ℕ) (a b : Coefficients) :
    coefficientEq d a b = true ↔ value d a = value d b := by
  have order (a b : Coefficients) : le d a b = true ↔ value d a ≤ value d b :=
    (model d).le_correct _ _
  unfold coefficientEq
  rw [Bool.and_eq_true, order, order]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem coefficientEq_primrec :
    Primrec (fun x : ℕ × Coefficients × Coefficients => coefficientEq x.1 x.2.1 x.2.2) := by
  let Input := ℕ × Coefficients × Coefficients
  have order : PrimrecWitness (fun x : Input => le x.1 x.2.1 x.2.2) :=
    ⟨_root_.PolygonBase.QuadraticCode.pLe⟩
  have swap : PrimrecWitness (fun x : Input => (x.1,x.2.2,x.2.1)) :=
    PrimrecWitness.pair PrimrecWitness.fst
      (PrimrecWitness.pair (PrimrecWitness.snd.comp PrimrecWitness.snd)
        (PrimrecWitness.fst.comp PrimrecWitness.snd))
  have both : PrimrecWitness (fun p : Bool × Bool => p.1 && p.2) := ⟨Primrec.and⟩
  exact (both.comp (PrimrecWitness.pair order (order.comp swap))).proof

def formEq (d : ℕ) (a b : Form) : Bool :=
  coefficientEq d a.1 b.1 && coefficientEq d a.2.1 b.2.1 && coefficientEq d a.2.2 b.2.2

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem formEq_primrec :
    Primrec (fun x : ℕ × Form × Form => formEq x.1 x.2.1 x.2.2) := by
  let Input := ℕ × Form × Form
  have d : Primrec (fun x : Input => x.1) := fst
  have a : Primrec (fun x : Input => x.2.1) := fst.comp snd
  have b : Primrec (fun x : Input => x.2.2) := snd.comp snd
  have compare {x y : Input → Coefficients} (hx : Primrec x) (hy : Primrec y) :
      Primrec (fun z => coefficientEq z.1 (x z) (y z)) := by
    have pack := pair d (pair hx hy)
    exact (coefficientEq_primrec.comp pack).of_eq fun _ => rfl
  have first : Primrec (fun z : Input => coefficientEq z.1 z.2.1.1 z.2.2.1) :=
    compare (fst.comp a) (fst.comp b)
  have second : Primrec (fun z : Input => coefficientEq z.1 z.2.1.2.1 z.2.2.2.1) :=
    compare (fst.comp (snd.comp a)) (fst.comp (snd.comp b))
  have third : Primrec (fun z : Input => coefficientEq z.1 z.2.1.2.2 z.2.2.2.2) :=
    compare (snd.comp (snd.comp a)) (snd.comp (snd.comp b))
  exact (Primrec.and.comp (Primrec.and.comp first second) third).of_eq fun _ => rfl

def isIdentityMotion (input : MotionCode) : Bool :=
  formEq input.1 input.2.1 identityMotion.1 && formEq input.1 input.2.2 identityMotion.2

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem isIdentityMotion_primrec : Primrec isIdentityMotion := by
  have first : Primrec (fun z : MotionCode => (z.1,z.2.1,identityMotion.1)) :=
    pair fst (pair (fst.comp snd) (const identityMotion.1))
  have second : Primrec (fun z : MotionCode => (z.1,z.2.2,identityMotion.2)) :=
    pair fst (pair (snd.comp snd) (const identityMotion.2))
  exact (Primrec.and.comp (formEq_primrec.comp first) (formEq_primrec.comp second)).of_eq fun _ => rfl

private theorem formEq_correct (d : ℕ) (a b : Form) :
    formEq d a b = true ↔ ∀ z : PlaneCoord, evalForm d a z = evalForm d b z := by
  simp only [formEq,Bool.and_eq_true,coefficientEq_correct]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩ z
    simp only [evalForm,h1,h2,h3]
  · intro h
    have h0 := h (0,0)
    have h1 := h (1,0)
    have h2 := h (0,1)
    simp only [evalForm,mul_zero,mul_one,zero_add,add_zero] at h0 h1 h2
    rw [h0] at h1 h2
    exact ⟨⟨add_right_cancel h1, add_right_cancel h2⟩,h0⟩

theorem isIdentityMotion_correct (input : MotionCode) :
    isIdentityMotion input = true ↔ ∀ x, evalMotion input.1 input.2 x = x := by
  rcases input with ⟨d,f⟩
  simp only [isIdentityMotion,Bool.and_eq_true,formEq_correct]
  constructor
  · rintro ⟨a,b⟩ x
    have same : evalMotion d f x = evalMotion d identityMotion x := Prod.ext (a x) (b x)
    have identity : evalMotion d identityMotion x = x := iterateMotion_correct d f 0 x
    exact same.trans identity
  · intro all
    have identity (x : PlaneCoord) : evalMotion d identityMotion x = x :=
      iterateMotion_correct d f 0 x
    constructor
    · intro x
      exact congrArg Prod.fst ((all x).trans (identity x).symm)
    · intro x
      exact congrArg Prod.snd ((all x).trans (identity x).symm)

def testsPeriod (input : MotionCode) (n : ℕ) : Bool :=
  isIdentityMotion (input.1,iterateMotion input.1 input.2 n)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem testsPeriod_primrec : Primrec₂ testsPeriod :=
  (isIdentityMotion_primrec.comp
    (pair (fst.comp fst) (iterateMotion_primrec.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))))).to₂

theorem testsPeriod_correct (d : ℕ) (f : Motion) (g : (PlaneCoord) ≃ (PlaneCoord))
    (agree : evalMotion d f = g) (n : ℕ) :
    testsPeriod (d,f) n = true ↔ g^n = 1 := by
  rw [testsPeriod,isIdentityMotion_correct]
  simp only [iterateMotion_correct,agree]
  constructor
  · intro h
    apply Equiv.ext
    intro x
    rw [Equiv.Perm.coe_pow]
    exact h x
  · intro eq x
    rw [← Equiv.Perm.coe_pow,eq]
    rfl

def shortRotationPeriod (input : MotionCode) : ℕ :=
  bif testsPeriod input 1 then 1
  else bif testsPeriod input 2 then 2
  else bif testsPeriod input 4 then 4
  else bif testsPeriod input 8 then 8
  else 0

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem shortRotationPeriod_primrec : Primrec shortRotationPeriod :=
  Primrec.cond (testsPeriod_primrec.comp Primrec.id (const 1)) (const 1)
    (Primrec.cond (testsPeriod_primrec.comp Primrec.id (const 2)) (const 2)
    (Primrec.cond (testsPeriod_primrec.comp Primrec.id (const 4)) (const 4)
    (Primrec.cond (testsPeriod_primrec.comp Primrec.id (const 8)) (const 8) (const 0))))

set_option maxHeartbeats 1000000 in
theorem shortRotationPeriod_correct (d : ℕ) (f : Motion) (g : (PlaneCoord) ≃ (PlaneCoord))
    (agree : evalMotion d f = g) (order : orderOf g = 0 ∨ orderOf g ∣ 8) :
    shortRotationPeriod (d,f) = orderOf g := by
  have check (n : ℕ) : testsPeriod (d,f) n = true ↔ orderOf g ∣ n :=
    (testsPeriod_correct d f g agree n).trans orderOf_dvd_iff_pow_eq_one.symm
  have equality (n q : ℕ) (hq : orderOf g = q) :
      testsPeriod (d,f) n = decide (q ∣ n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,check,hq]
  have options : orderOf g = 0 ∨ orderOf g = 1 ∨ orderOf g = 2 ∨
      orderOf g = 4 ∨ orderOf g = 8 := by
    rcases order with h | h
    · exact Or.inl h
    · generalize he : orderOf g = k at h ⊢
      have bound := Nat.le_of_dvd (by decide) h
      interval_cases k
      all_goals first | decide | norm_num at h
  rcases options with h | h | h | h | h <;>
    simp only [shortRotationPeriod,equality 1 _ h,equality 2 _ h,equality 4 _ h,equality 8 _ h,h]
  all_goals decide

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode EffectivePlane Primrec

abbrev BoundCode := ℕ × Coefficients × Coefficients

private def coeffUpperBound (d : ℕ) (a : Coefficients) : ℕ :=
  a.1.1 + a.2.1 * (d + 1)

private theorem ratValue_le_num (r : RationalCode.Code) :
    (RationalCode.value r : ℝ) ≤ (r.1 : ℝ) := by
  have den : (1 : ℝ) ≤ (RationalCode.denominator r : ℝ) := by
    simp [RationalCode.denominator]
  simp only [RationalCode.value, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
  apply (div_le_iff₀ (by linarith : 0 < (RationalCode.denominator r : ℝ))).2
  nlinarith only [mul_nonneg (Nat.cast_nonneg r.1) (sub_nonneg.mpr den), Nat.cast_nonneg (α := ℝ) r.2.1]

private theorem value_le_bound (d : ℕ) (a : Coefficients) :
    value d a ≤ (coeffUpperBound d a : ℝ) := by
  have root : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith only [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d : ℝ)]
  have leTerm := mul_le_mul_of_nonneg_right (ratValue_le_num a.2) (Real.sqrt_nonneg (d : ℝ))
  have leRoot := mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α := ℝ) a.2.1)
  change (RationalCode.value a.1 : ℝ) + (RationalCode.value a.2 : ℝ) * Real.sqrt (d : ℝ) ≤ _
  exact (add_le_add (ratValue_le_num a.1) (leTerm.trans leRoot)).trans_eq
    (by simp [coeffUpperBound])

private def explicitHorizon (input : BoundCode) : ℕ :=
  coeffUpperBound input.1 (multiply input.1 input.2.2 (Polygon.FieldCode.inverseCode input.1 input.2.1)) + 1

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem explicitHorizon_primrec : Primrec explicitHorizon := by
  have d : Primrec (fun x : BoundCode => x.1) := fst
  have a : Primrec (fun x : BoundCode => x.2.1) := fst.comp snd
  have b : Primrec (fun x : BoundCode => x.2.2) := snd.comp snd
  have q := _root_.Polygon.CodedMotion.codeMultiplyPrimrec.comp
    (pair d (pair b (Polygon.FieldCode.inverseCode_primrec.comp d a)))
  exact succ.comp (nat_add.comp (fst.comp (fst.comp q))
    (nat_mul.comp (fst.comp (snd.comp q)) (succ.comp d)))

theorem find_numeric_horizon :
    ∃ H : BoundCode → ℕ, Computable H ∧
      ∀ input, 0 < value input.1 input.2.1 →
        value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1 := by
  refine ⟨explicitHorizon, explicitHorizon_primrec.to_comp, ?_⟩
  rintro ⟨d,a,b⟩ pos
  apply (div_lt_iff₀ pos).mp
  rw [div_eq_mul_inv, ← Polygon.FieldCode.inverseCode_correct d a pos.ne', ← value_multiply]
  have h := value_le_bound d (multiply d b (Polygon.FieldCode.inverseCode d a))
  simp only [explicitHorizon, Nat.cast_add, Nat.cast_one]
  linarith only [h]

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase QuadraticCode EffectivePlane Primrec

def absCoefficient (d : ℕ) (r : Coefficients) : Coefficients :=
  bif le d r zeroCoeff then negate r else r

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem absCoefficient_primrec : Primrec₂ absCoefficient := by
  let T := ℕ × Coefficients
  have pack : Primrec (fun x : T => (x.1,x.2,zeroCoeff)) := pair fst (pair snd (const zeroCoeff))
  have code : Primrec (fun x : T => le x.1 x.2 zeroCoeff) := (_root_.PolygonBase.QuadraticCode.pLe.comp pack).of_eq fun _ => rfl
  exact (Primrec.cond code (_root_.Polygon.CodedMotion.codeNegatePrimrec.comp snd) snd).to₂

theorem absCoefficient_correct (d : ℕ) (r : Coefficients) :
    value d (absCoefficient d r) = |value d r| := by
  have test : le d r zeroCoeff = true ↔ value d r ≤ 0 := by
    have law := (model d).le_correct r zeroCoeff
    have zero : value d zeroCoeff = 0 := (model d).zero_correct
    change le d r zeroCoeff = true ↔ value d r ≤ value d zeroCoeff at law
    rwa [zero] at law
  by_cases h : value d r ≤ 0
  · simp only [absCoefficient,(test.mpr h),Bool.cond_true,value_negate,abs_of_nonpos h]
  · have falseCase := Bool.eq_false_iff.mpr (fun yes => h (test.mp yes))
    simp only [absCoefficient,falseCase,Bool.cond_false,abs_of_nonneg (le_of_not_ge h)]

abbrev InsideInput := ℕ × FieldPoint × Rows

def pointStrict (input : InsideInput) : Bool :=
  input.2.2.all fun r => !(le input.1 r.2.2.1 (dot input.1 (r.1,r.2.1) input.2.1))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem pointStrict_primrec : Primrec pointStrict := by
  let T := InsideInput × SignRow
  have d : Primrec (fun z : T => z.1.1) := fst.comp fst
  have r : Primrec (fun z : T => z.2) := snd
  have a : Primrec (fun z : T => (z.2.1,z.2.2.1)) := pair (fst.comp r) (fst.comp (snd.comp r))
  have x : Primrec (fun z : T => z.1.2.1) := fst.comp (snd.comp fst)
  have atX : Primrec (fun z : T => dot z.1.1 (z.2.1,z.2.2.1) z.1.2.1) := _root_.Polygon.CodedMotion.primrec_dot d a x
  have b : Primrec (fun z : T => z.2.2.2.1) := fst.comp (snd.comp (snd.comp r))
  have bundle : Primrec (fun z : T => (z.1.1,z.2.2.2.1,dot z.1.1 (z.2.1,z.2.2.1) z.1.2.1)) :=
    pair d (pair b atX)
  have test := Primrec.not.comp (_root_.PolygonBase.QuadraticCode.pLe.comp bundle)
  exact _root_.Polygon.CodedMotion.allPrimrec (snd.comp snd) test.to₂

theorem pointStrict_correct (d : ℕ) (z : FieldPoint) (rows : Rows)
    (nz : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0) :
    pointStrict (d,z,rows) = true ↔ fieldPoint d z ∈ interior (closedCodePolygon d rows) := by
  rw [interior_closedCodePolygon _ _ nz]
  simp only [pointStrict,List.all_eq_true]
  constructor
  · intro h
    change ∀ r ∈ rows.map (rowConstraint d), r.1 (fieldPoint d z) < r.2
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have found := h r hr
    have no : ¬ le d r.2.2.1 (dot d (r.1,r.2.1) z) = true := by
      intro yes
      simp [yes] at found
    have v := not_le.mp (no ∘ ((model d).le_correct _ _).mpr)
    change value d (dot d (r.1,r.2.1) z) < value d r.2.2.1 at v
    rw [_root_.Polygon.CodedMotion.dot_code_correct] at v
    exact v
  · intro h r hr
    change ∀ r ∈ rows.map (rowConstraint d), r.1 (fieldPoint d z) < r.2 at h
    have lt := h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have no : ¬ le d r.2.2.1 (dot d (r.1,r.2.1) z) = true := by
      intro yes
      have ord := ((model d).le_correct _ _).mp yes
      change value d r.2.2.1 ≤ value d (dot d (r.1,r.2.1) z) at ord
      rw [_root_.Polygon.CodedMotion.dot_code_correct] at ord
      exact (not_le.mpr lt) ord
    rw [Bool.eq_false_iff.mpr no]
    rfl

abbrev RotationTestInput := Rows × RotationPlacement

noncomputable def fixedRotationTest (horizon : BoundCode → ℕ) (input : RotationTestInput) : Bool :=
  let rows := input.1
  let (d,u,_,_) := input.2
  let f := placeRotation input.2
  let q := shortRotationPeriod (d,f)
  let offset : FieldPoint := (f.1.2.2,f.2.2.2)
  let center := offsetCenter (d,u,offset)
  bif (coefficientEq d u.1 oneCoeff && coefficientEq d u.2 zeroCoeff) || q == 1 then false else
    bif q == 0 then
      bif pointStrict (d,center,rows) then false else
        windowDecision (d,f,horizon (d,absCoefficient d u.2,(natRat 4,zeroRat)),rows)
    else periodicFixedDecision (d,f,q,rows)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem fixedRotationTest_computable (horizon : BoundCode → ℕ) (total : Computable horizon) :
    Computable (fixedRotationTest horizon) := by
  let T := RotationTestInput
  open Computable in
  have rs : Computable (fun x : T => x.1) := fst
  have input : Computable (fun x : T => x.2) := snd
  have d := fst.comp input
  have u := fst.comp (snd.comp input)
  have f := placeRotation_primrec.to_comp.comp input
  have q := shortRotationPeriod_primrec.to_comp.comp (pair d f)
  have constantPart : Computable (fun f : Motion => (f.1.2.2,f.2.2.2)) :=
    pair (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))
  have chart := offsetCenter_primrec.to_comp.comp (pair d (pair u (constantPart.comp f)))
  have centerTest := pointStrict_primrec.to_comp.comp (pair d (pair chart rs))
  have nonzeroAngle := absCoefficient_primrec.to_comp.comp d (snd.comp u)
  have bound := total.comp (pair d (pair nonzeroAngle (const (natRat 4,zeroRat))))
  have periodic := periodicFixedDecision_computable.comp (pair d (pair f (pair q rs)))
  have exterior := windowDecision_computable.comp (pair d (pair f (pair bound rs)))
  have one := Primrec.beq.to_comp.comp q (const 1)
  have orderZero := Primrec.beq.to_comp.comp q (const 0)
  have reOne := _root_.Polygon.CodedMotion.coefficientEq_primrec.to_comp.comp (pair d (pair (fst.comp u) (const oneCoeff)))
  have imZero := _root_.Polygon.CodedMotion.coefficientEq_primrec.to_comp.comp (pair d (pair (snd.comp u) (const zeroCoeff)))
  have reject := Primrec.or.to_comp.comp (Primrec.and.to_comp.comp reOne imZero) one
  exact (cond reject (const false) (cond orderZero (cond centerTest (const false) exterior) periodic)).of_eq
    (by rintro ⟨rs,d,u,a,b⟩; rfl)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec

def applyMotionCode (d : ℕ) (f : Motion) (z : FieldPoint) : FieldPoint :=
  let place (r : Form) := add (dot d (r.1,r.2.1) z) r.2.2
  (place f.1,place f.2)

theorem applyMotionCode_correct (d : ℕ) (f : Motion) (z : FieldPoint) :
    fieldPoint d (applyMotionCode d f z) = evalMotion d f (fieldPoint d z) := by
  ext <;> simp [fieldPoint,applyMotionCode,evalMotion,evalForm,value_add,_root_.Polygon.CodedMotion.dot_code_correct]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem applyMotionCode_primrec :
    Primrec (fun p : ℕ × Motion × FieldPoint => applyMotionCode p.1 p.2.1 p.2.2) := by
  let T := ℕ × Motion × FieldPoint
  have d : Primrec (fun p : T => p.1) := fst
  have f : Primrec (fun p : T => p.2.1) := fst.comp snd
  have x : Primrec (fun p : T => p.2.2) := snd.comp snd
  have row {r : T → Form} (hr : Primrec r) :
      Primrec (fun p : T => add (dot p.1 ((r p).1,(r p).2.1) p.2.2) (r p).2.2) :=
    _root_.Polygon.CodedMotion.codeAddPrimrec.comp (_root_.Polygon.CodedMotion.primrec_dot d (pair (fst.comp hr) (fst.comp (snd.comp hr))) x)
      (snd.comp (snd.comp hr))
  exact pair (row (fst.comp f)) (row (snd.comp f))

def pointWeak (input : InsideInput) : Bool :=
  input.2.2.all fun r => le input.1 (dot input.1 (r.1,r.2.1) input.2.1) r.2.2.1

theorem pointWeak_correct (d : ℕ) (x : FieldPoint) (rows : Rows) :
    pointWeak (d,x,rows) = true ↔ fieldPoint d x ∈ closedCodePolygon d rows := by
  simp only [pointWeak,List.all_eq_true]
  change (∀ r ∈ rows, le d (dot d (r.1,r.2.1) x) r.2.2.1 = true) ↔ ∀ r ∈ rows, 0 ≤ rowGap d r (fieldPoint d x)
  have compare (r : SignRow) :
      le d (dot d (r.1,r.2.1) x) r.2.2.1 = true ↔ 0 ≤ rowGap d r (fieldPoint d x) := by
    have law := (model d).le_correct (dot d (r.1,r.2.1) x) r.2.2.1
    change _ ↔ value d (dot d (r.1,r.2.1) x) ≤ value d r.2.2.1 at law
    rw [_root_.Polygon.CodedMotion.dot_code_correct] at law
    exact law.trans sub_nonneg.symm
  simp only [compare]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem pointWeak_primrec : Primrec pointWeak := by
  let T := InsideInput × SignRow
  have d : Primrec (fun z : T => z.1.1) := fst.comp fst
  have r : Primrec (fun z : T => z.2) := snd
  have a : Primrec (fun z : T => (z.2.1,z.2.2.1)) := pair (fst.comp r) (fst.comp (snd.comp r))
  have x : Primrec (fun z : T => z.1.2.1) := fst.comp (snd.comp fst)
  have atX : Primrec (fun z : T => dot z.1.1 (z.2.1,z.2.2.1) z.1.2.1) := _root_.Polygon.CodedMotion.primrec_dot d a x
  have b : Primrec (fun z : T => z.2.2.2.1) := fst.comp (snd.comp (snd.comp r))
  have arg : Primrec (fun z : T => (z.1.1,dot z.1.1 (z.2.1,z.2.2.1) z.1.2.1,z.2.2.2.1)) :=
    pair d (pair atX b)
  exact _root_.Polygon.CodedMotion.allPrimrec (snd.comp snd) (_root_.PolygonBase.QuadraticCode.pLe.comp arg).to₂

abbrev ReverseTestInput := Rows × List RatPointCode × MotionCode

def pointToField (z : RatPointCode) : FieldPoint := ((z.1,zeroRat),(z.2,zeroRat))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem pointToField_primrec : Primrec pointToField :=
  pair (pair fst (const zeroRat)) (pair snd (const zeroRat))

def sendsVerticesInside (z : ReverseTestInput) : Bool :=
  z.2.1.all fun v => pointWeak (z.2.2.1,applyMotionCode z.2.2.1 z.2.2.2 (pointToField v),z.1)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem sendsVerticesInside_primrec : Primrec sendsVerticesInside := by
  let T := ReverseTestInput × RatPointCode
  have d : Primrec (fun x : T => x.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have f : Primrec (fun x : T => x.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have rows : Primrec (fun x : T => x.1.1) := fst.comp fst
  have z : Primrec (fun x : T => pointToField x.2) := pointToField_primrec.comp snd
  have packed := pair d (pair f z)
  have placed := applyMotionCode_primrec.comp packed
  have test := pointWeak_primrec.comp (pair d (pair placed rows))
  exact _root_.Polygon.CodedMotion.allPrimrec (fst.comp snd) test.to₂

def motionDrift (z : MotionCode) : Coefficients :=
  let squared := composeMotion z.1 z.2 z.2
  let x := squared.1.2.2
  let y := squared.2.2.2
  bif coefficientEq z.1 x zeroCoeff then absCoefficient z.1 y else absCoefficient z.1 x

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem motionDrift_primrec : Primrec motionDrift := by
  have sqInput : Primrec (fun z : MotionCode => (z.1,z.2,z.2)) := pair fst (pair snd snd)
  have s : Primrec (fun z : MotionCode => composeMotion z.1 z.2 z.2) :=
    (composeMotion_primrec.comp sqInput).of_eq fun _ => rfl
  have x : Primrec (fun f : Motion => f.1.2.2) := snd.comp (snd.comp fst)
  have y : Primrec (fun f : Motion => f.2.2.2) := snd.comp (snd.comp snd)
  have driftZero := _root_.Polygon.CodedMotion.coefficientEq_primrec.comp (pair fst (pair (x.comp s) (const zeroCoeff)))
  exact (Primrec.cond driftZero (absCoefficient_primrec.comp fst (y.comp s))
    (absCoefficient_primrec.comp fst (x.comp s))).of_eq fun _ => rfl

noncomputable def fixedReversingTest (horizon : BoundCode → ℕ)
    (diameter : List RatPointCode → Coefficients) (z : ReverseTestInput) : Bool :=
  let motion := z.2.2
  bif testsPeriod motion 2 then sendsVerticesInside z else
    let rounds := horizon (motion.1,motionDrift motion,diameter z.2.1)
    windowDecision (motion.1,motion.2,2*rounds,z.1)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem fixedReversingTest_computable (horizon : BoundCode → ℕ)
    (diameter : List RatPointCode → Coefficients)
    (total : Computable horizon) (bounding : Computable diameter) :
    Computable (fixedReversingTest horizon diameter) := by
  open Computable in
  let T := ReverseTestInput
  have motion : Computable (fun z : T => z.2.2) := snd.comp snd
  have d := fst.comp motion
  have f := snd.comp motion
  have delta := motionDrift_primrec.to_comp.comp motion
  have vertices : Computable (fun z : T => z.2.1) := fst.comp snd
  have width := bounding.comp vertices
  have n := total.comp (pair d (pair delta width))
  have window := windowDecision_computable.comp (pair d (pair f (pair
    (Primrec.nat_mul.to_comp.comp (const 2) n) fst)))
  exact cond (testsPeriod_primrec.to_comp.comp motion (const 2))
    sendsVerticesInside_primrec.to_comp window

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec
open scoped ComplexConjugate

abbrev GlidePlacement := RotationPlacement × SignRow × SignRow × Bool

def rationalMidpoint (a b : RatPointCode) : FieldPoint :=
  let m := _root_.Polygon.CodedMotion.midpointRat a b
  (_root_.Polygon.CodedMotion.liftRatRayCode m.1,_root_.Polygon.CodedMotion.liftRatRayCode m.2)

private theorem rationalMidpoint_primrec : Primrec₂ rationalMidpoint := by
  have lift : Primrec _root_.Polygon.CodedMotion.liftRatRayCode := pair Primrec.id (const zeroRat)
  exact (pair (lift.comp (fst.comp _root_.Polygon.CodedMotion.midpointRat_primrec)) (lift.comp (snd.comp _root_.Polygon.CodedMotion.midpointRat_primrec))).to₂

def glideFromSupports (input : GlidePlacement) : Motion :=
  let (d,u,a,b) := input.1
  let m := rationalMidpoint a b
  let v := axisColumn u input.2.2.2
  let first := axisInterception (d,m,v,input.2.1)
  let second := axisInterception (d,m,v,input.2.2.1)
  shiftAlong (d,reflectionAtMidpoint input.1,v,fieldSub second first)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem glideFromSupports_primrec : Primrec glideFromSupports := by
  let T := GlidePlacement
  let m (x : T) := rationalMidpoint x.1.2.2.1 x.1.2.2.2
  let v (x : T) := axisColumn x.1.2.1 x.2.2.2
  have d : Primrec (fun x : T => x.1.1) := fst.comp fst
  have u : Primrec (fun x : T => x.1.2.1) := fst.comp (snd.comp fst)
  have tail : Primrec (fun x : T => x.1.2.2) := snd.comp (snd.comp fst)
  have mid : Primrec m := rationalMidpoint_primrec.comp (fst.comp tail) (snd.comp tail)
  have direction : Primrec v := axisColumn_primrec.comp u (snd.comp (snd.comp snd))
  have point {r : T → SignRow} (hr : Primrec r) : Primrec (fun x => axisInterception (x.1.1,m x,v x,r x)) := by
    have input := pair d (pair mid (pair direction hr))
    exact axisInterception_primrec.comp input
  have step : Primrec (fun x : T => fieldSub (axisInterception (x.1.1,m x,v x,x.2.2.1))
      (axisInterception (x.1.1,m x,v x,x.2.1))) :=
    _root_.Polygon.CodedMotion.fieldSub_primrec.comp (point (fst.comp (snd.comp snd))) (point (fst.comp snd))
  have packed : Primrec (fun x : T => (x.1.1,reflectionAtMidpoint x.1,v x,
      fieldSub (axisInterception (x.1.1,m x,v x,x.2.2.1)) (axisInterception (x.1.1,m x,v x,x.2.1)))) :=
    pair d (pair (reflectionAtMidpoint_primrec.comp fst) (pair direction step))
  exact (shiftAlong_primrec.comp packed).of_eq (by rintro ⟨⟨d,u,a,b⟩,l,r,c⟩; rfl)

theorem glideFromSupports_correct (d : ℕ) (u : FieldPoint) (a b : RatPointCode)
    (l r : SignRow) (column : Bool) (x : PlaneCoord)
    (firstNonzero : value d (dot d (l.1,l.2.1) (axisColumn u column)) ≠ 0)
    (secondNonzero : value d (dot d (r.1,r.2.1) (axisColumn u column)) ≠ 0) :
    let m := rationalMidpoint a b
    let v := axisColumn u column
    let center := (complexPoint a + complexPoint b) / (↑(2:ℝ) : ℂ)
    let first := rowGap d l (fieldPoint d m) / value d (dot d (l.1,l.2.1) v)
    let second := rowGap d r (fieldPoint d m) / value d (dot d (r.1,r.2.1) v)
    planeAsComplex (evalMotion d (glideFromSupports ((d,u,a,b),l,r,column)) x) =
      evalCoefficient d u * conj (planeAsComplex x-center)+center+
        (↑(second-first):ℂ)*evalCoefficient d v := by
  dsimp only
  unfold glideFromSupports
  dsimp only
  rw [shiftAlong_correct]
  have reflect := reflectionAtMidpoint_correct d u a b x
  dsimp only at reflect
  simp only [planeAsComplex_apply,complexPoint]
  rw [← reflect]
  simp only [_root_.Polygon.CodedMotion.fieldSub_correct,axisInterception_correct _ _ _ _ firstNonzero,
    axisInterception_correct _ _ _ _ secondNonzero]
  apply Complex.ext <;>
    simp [evalCoefficient,Complex.mul_re,Complex.mul_im,Prod.fst_add,Prod.snd_add]

end Polygon.CodedMotion

namespace PolygonBase

open Complex
open scoped ComplexConjugate


private theorem normalized_ratio_eq (p q : ℚ × ℚ) (hp : 0 < lengthSquared p) :
    normalizedRatio p q = normalize q * conj (normalize p) := by
  have hreal : 0 ≤ (lengthSquared p : ℝ) := by exact_mod_cast hp.le
  unfold normalizedRatio normalize
  rw [Rat.cast_mul, Real.sqrt_mul hreal, Complex.ofReal_mul,complexRat_ray,
    map_div₀,Complex.conj_ofReal,div_mul_div_comm]
  rw [mul_comm (↑(Real.sqrt (lengthSquared p : ℝ)) : ℂ)]


end PolygonBase

namespace Polygon

open Complex PolygonBase

open scoped ComplexConjugate
private theorem parallelUnits {r s : ℂ} (nr : ‖r‖=1) (ns : ‖s‖=1)
    (hz : normalForm r s = 0) : s = r ∨ s = -r := by
  have norm (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,h,one_pow,Complex.ofReal_one]
  have eq : s * conj r = r * conj s := by
    rw [normalForm_apply] at hz
    apply Complex.ext <;> simp only [mul_re,mul_im,conj_re,conj_im] <;> linarith only [hz]
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linear_combination s*r*eq - s^2*(norm r nr) + r^2*(norm s ns)


private theorem norm_normalized (p : ℚ × ℚ) (hp : 0 < lengthSquared p) : ‖normalize p‖ = 1 := by
  have hreal : (0:ℝ) < (lengthSquared p : ℝ) := by exact_mod_cast hp
  have denom := Real.sqrt_pos.2 hreal
  rw [PolygonBase.normalize,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos denom,Complex.norm_def,← rat_length,
    div_self denom.ne']


end Polygon

namespace Polygon.CodedMotion

open PolygonBase QuadraticCode Primrec

def distinctDirections (vertices : List RatPointCode) : List RatPointCode :=
  vertices.flatMap fun p => vertices.filterMap fun q =>
    bif samePoint p q then none else some (displacement p q)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
theorem distinctDirections_primrec : Primrec distinctDirections := by
  let T := List RatPointCode × RatPointCode
  have step : Primrec₂ (fun (x : T) (q : RatPointCode) =>
      bif samePoint x.2 q then none else some (displacement x.2 q)) := by
    have p : Primrec (fun x : T × RatPointCode => x.1.2) := snd.comp fst
    have q : Primrec (fun x : T × RatPointCode => x.2) := snd
    have diff := pair (_root_.Polygon.CodedMotion.ratSub_primrec.comp (fst.comp q) (fst.comp p))
      (_root_.Polygon.CodedMotion.ratSub_primrec.comp (snd.comp q) (snd.comp p))
    exact Primrec.cond (_root_.Polygon.CodedMotion.samePoint_primrec.comp p q) (const none) (option_some.comp diff)
  exact list_flatMap Primrec.id (listFilterMap fst step).to₂

def rotations (vertices : List RatPointCode) : List RotationPlacement :=
  let rays := distinctDirections vertices
  rays.flatMap fun a => rays.flatMap fun b =>
    let u := rayCoefficient a b
    vertices.flatMap fun p => vertices.map fun q => (u.1,u.2,p,q)

private def orderedPairs (a : List A) (b : List B) : List (A × B) :=
  a.flatMap fun x => b.map fun y => (x,y)

private theorem orderedPairs_primrec {A B : Type*} [Primcodable A] [Primcodable B] :
    Primrec₂ (orderedPairs : List A → List B → List (A × B)) := by
  let U := List A × List B
  let T := U × A
  have bs : Primrec (fun x : T => x.1.2) := snd.comp fst
  have mk : Primrec₂ (fun (x : T) (y : B) => (x.2,y)) := (pair (snd.comp fst) snd).to₂
  exact (list_flatMap fst (list_map bs mk).to₂).to₂

private theorem mem_orderedPairs {A B : Type*} {s : List A} {t : List B} {a : A} {b : B} :
    (a,b) ∈ orderedPairs s t ↔ a ∈ s ∧ b ∈ t := by
  simp [orderedPairs,List.mem_flatMap,List.mem_map]


private def placementSeeds (coeff : A → A → ℕ × FieldPoint) (directions : List A)
    (vertices : List RatPointCode) : List (RotationPlacement × A × A) :=
  (orderedPairs (orderedPairs directions directions) (orderedPairs vertices vertices)).map fun z =>
    let u := coeff z.1.1 z.1.2
    ((u.1,u.2,z.2.1,z.2.2),z.1.1,z.1.2)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem placementSeeds_primrec {A : Type*} [Primcodable A]
    {coeff : A → A → ℕ × FieldPoint} {sides : List RatPointCode → List A}
    (build : Primrec sides) (coefficient : Primrec₂ coeff) :
    Primrec (fun v => placementSeeds coeff (sides v) v) := by
  let T := (A × A) × (RatPointCode × RatPointCode)
  have rays := orderedPairs_primrec.comp build build
  have points := orderedPairs_primrec.comp (Primrec.id : Primrec (id : List RatPointCode → List RatPointCode)) Primrec.id
  have rayA : Primrec (fun z : T => z.1.1) := fst.comp fst
  have rayB : Primrec (fun z : T => z.1.2) := snd.comp fst
  have u := coefficient.comp rayA rayB
  have fill := pair (pair (fst.comp u) (pair (snd.comp u) (snd : Primrec (fun z : T => z.2))))
    (pair rayA rayB)
  exact list_map (orderedPairs_primrec.comp rays points) (fill.comp₂ Primrec₂.right)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
private theorem placementRecords_primrec {coeff : RatPointCode → RatPointCode → ℕ × FieldPoint}
    (h : Primrec₂ coeff) :
    Primrec (fun v => (placementSeeds coeff (distinctDirections v) v).map Prod.fst) :=
  list_map (placementSeeds_primrec distinctDirections_primrec h) (fst.comp₂ Primrec₂.right)

theorem rotations_primrec : Primrec rotations := by
  refine (placementRecords_primrec rayCoefficient_primrec).of_eq ?_
  intro v
  simp [placementSeeds, rotations, orderedPairs, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

theorem rotation_membership (vertices : List RatPointCode) (a b p q : RatPointCode)
    (ha : a ∈ distinctDirections vertices) (hb : b ∈ distinctDirections vertices)
    (hp : p ∈ vertices) (hq : q ∈ vertices) :
    ((rayCoefficient a b).1,(rayCoefficient a b).2,p,q) ∈ rotations vertices := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
    ⟨b,hb,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩⟩⟩

theorem ray_coefficient_unit (p q : RatPointCode)
    (hp : 0 < lengthSquared (decodeRatPoint p)) (hq : 0 < lengthSquared (decodeRatPoint q)) :
    ‖evalCoefficient (rayCoefficient p q).1 (rayCoefficient p q).2‖ = 1 := by
  rw [rayCoefficient_correct p q hp hq,_root_.PolygonBase.normalized_ratio_eq _ _ hp,norm_mul,Complex.norm_conj,
    _root_.Polygon.norm_normalized _ hp,_root_.Polygon.norm_normalized _ hq,one_mul]

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open PolygonBase Primrec

def supportNormal (r : SignRow) : RatPointCode := (r.1.1,r.2.1.1)

private theorem supportNormal_primrec : Primrec supportNormal :=
  pair (fst.comp fst) (fst.comp (fst.comp snd))

def glidePlacements (vertices : List RatPointCode) : List GlidePlacement :=
  let rows := supportRows vertices
  (orderedPairs (orderedPairs rows rows) (orderedPairs vertices vertices)).flatMap fun z =>
    let l := z.1.1
    let r := z.1.2
    let u := reflectionCoefficient (supportNormal l) (supportNormal r)
    let p : RotationPlacement := (u.1,u.2,z.2.1,z.2.2)
    [(p,l,r,false),(p,l,r,true)]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in

theorem glidePlacements_primrec : Primrec glidePlacements := by
  let coeff (l r : SignRow) := reflectionCoefficient (supportNormal l) (supportNormal r)
  have h : Primrec₂ coeff := (reflectionCoefficient_primrec.comp
    (supportNormal_primrec.comp fst) (supportNormal_primrec.comp snd)).to₂
  let T := RotationPlacement × SignRow × SignRow
  have attach (b : Bool) : Primrec (fun z : T => (z.1,z.2.1,z.2.2,b)) :=
    pair fst (pair (fst.comp snd) (pair (snd.comp snd) (const b)))
  have fill := list_cons.comp (attach false) (list_cons.comp (attach true) (const []))
  refine (list_flatMap (placementSeeds_primrec supportRows_primrec h) (fill.comp₂ Primrec₂.right)).of_eq ?_
  intro v
  simp [placementSeeds, glidePlacements, coeff, List.flatMap_map]

theorem gliding_supports_mem (vertices : List RatPointCode) {l r : SignRow} {p q : RatPointCode}
    (hl : l ∈ supportRows vertices) (hr : r ∈ supportRows vertices)
    (hp : p ∈ vertices) (hq : q ∈ vertices) (column : Bool) :
    let u := reflectionCoefficient (supportNormal l) (supportNormal r)
    ((u.1,u.2,p,q),l,r,column) ∈ glidePlacements vertices := by
  apply List.mem_flatMap.mpr
  refine ⟨((l,r),(p,q)),mem_orderedPairs.mpr
    ⟨mem_orderedPairs.mpr ⟨hl,hr⟩,mem_orderedPairs.mpr ⟨hp,hq⟩⟩,?_⟩
  cases column <;> simp

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode Primrec

def coordinateBudget (v : RatPointCode) : ℕ := (v.1.1 + v.1.2.1) + (v.2.1 + v.2.2.1)

def vertexBudget (vertices : List RatPointCode) : ℕ :=
  vertices.foldr (fun x n => coordinateBudget x+n) 0

def vertexDiameterBound (vertices : List RatPointCode) : Coefficients :=
  (natRat (2*vertexBudget vertices),zeroRat)

theorem vertexDiameterBound_primrec : Primrec vertexDiameterBound := by
  have get : Primrec (fun z : RationalCode.Code => z.1+z.2.1) := nat_add.comp fst (fst.comp snd)
  have cost : Primrec coordinateBudget := nat_add.comp (get.comp fst) (get.comp snd)
  have step : Primrec₂ (fun (_ : List RatPointCode) (z : RatPointCode × ℕ) => coordinateBudget z.1+z.2) :=
    ((nat_add.comp (cost.comp fst) snd).comp snd).to₂
  have bound : Primrec vertexBudget := list_foldr Primrec.id (const 0) step
  have naturalCode : Primrec natRat := pair Primrec.id (const (0,0))
  exact pair (naturalCode.comp (nat_mul.comp (const 2) bound)) (const zeroRat)

theorem vertexDiameterBound_value (d : ℕ) (vertices : List RatPointCode) :
    value d (vertexDiameterBound vertices) = 2*(vertexBudget vertices:ℝ) := by
  have zero : RationalCode.value zeroRat = 0 := by simp [zeroRat,RationalCode.value]
  simp [vertexDiameterBound,value,ratPair,Quadratic.value,natRat_correct,zero]

private theorem rational_value_budget (z : RationalCode.Code) :
    |(RationalCode.value z : ℝ)| ≤ (z.1:ℝ)+z.2.1 := by
  have valueEq : (RationalCode.value z : ℝ) =
      ((z.1:ℝ)-(z.2.1:ℝ))/(RationalCode.denominator z:ℝ) := by
    simp [RationalCode.value]
  rw [valueEq]
  have gt : (0:ℝ) < RationalCode.denominator z := by unfold RationalCode.denominator; positivity
  have ge : (1:ℝ) ≤ RationalCode.denominator z := by simp [RationalCode.denominator]
  rw [abs_div,abs_of_pos gt,div_le_iff₀ gt]
  have triangle : |(z.1:ℝ)-z.2.1| ≤ (z.1:ℝ)+z.2.1 := by
    rw [abs_le]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) z.1,Nat.cast_nonneg (α := ℝ) z.2.1]
  calc
    _ ≤ (z.1:ℝ)+z.2.1 := triangle
    _ = ((z.1:ℝ)+z.2.1)*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ge (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem coordinate_le_vertexBudget (vertices : List RatPointCode) (x : RatPointCode)
    (mem : x ∈ vertices) : coordinateBudget x ≤ vertexBudget vertices := by
  induction vertices with
  | nil => contradiction
  | cons v tail ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst v
      exact Nat.le_add_right _ _
    · exact (ih later).trans (Nat.le_add_left _ _)

theorem hull_in_vertex_box (vertices : List RatPointCode) :
    ∀ z ∈ convexHull ℝ (complexPoint '' {v | v ∈ vertices}),
      |z.re| ≤ (vertexBudget vertices:ℝ) ∧ |z.im| ≤ (vertexBudget vertices:ℝ) := by
  let B : ℝ := vertexBudget vertices
  let box := Complex.reCLM ⁻¹' Icc (-B) B ∩ Complex.imCLM ⁻¹' Icc (-B) B
  have convex : Convex ℝ box := ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  have contained : complexPoint '' {v | v ∈ vertices} ⊆ box := by
    rintro _ ⟨v,hv,rfl⟩
    have size : (coordinateBudget v:ℝ) ≤ B := by
      change (coordinateBudget v:ℝ) ≤ (vertexBudget vertices:ℝ)
      exact_mod_cast coordinate_le_vertexBudget vertices v hv
    rw [coordinateBudget,Nat.cast_add,Nat.cast_add,Nat.cast_add] at size
    have reBound : |(complexPoint v).re| ≤ B := by
      simp only [complexPoint,_root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint]
      linarith only [rational_value_budget v.1,size,Nat.cast_nonneg (α := ℝ) v.2.1,
        Nat.cast_nonneg (α := ℝ) v.2.2.1]
    have imBound : |(complexPoint v).im| ≤ B := by
      simp only [complexPoint,_root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint]
      linarith only [rational_value_budget v.2,size,Nat.cast_nonneg (α := ℝ) v.1.1,
        Nat.cast_nonneg (α := ℝ) v.1.2.1]
    exact ⟨abs_le.mp reBound,abs_le.mp imBound⟩
  intro z hz
  have p := convexHull_min contained convex hz
  exact ⟨abs_le.mpr p.1,abs_le.mpr p.2⟩

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase QuadraticCode

def polygonSearchOutcome (H : BoundCode → ℕ) (v : List RatPointCode) : Prop :=
  fullHull v = true ∧
    ((∃ c ∈ rotations v, fixedRotationTest H (supportRows v,c) = true) ∨
     (∃ c ∈ glidePlacements v, fixedReversingTest H vertexDiameterBound
       (supportRows v,v,c.1.1,glideFromSupports c) = true))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
private theorem computable_test_disjunction {V : Type*} [Primcodable V] (test : V → Bool)
    (ct : Computable test) {p q : V → Prop}
    (cp : ComputablePred p) (cq : ComputablePred q) :
    ComputablePred (fun v => test v = true ∧ (p v ∨ q v)) := by
  obtain ⟨a,ca,ha⟩ := ComputablePred.computable_iff.mp cp
  obtain ⟨b,cb,hb⟩ := ComputablePred.computable_iff.mp cq
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun v => test v && (a v || b v),
    Primrec.and.to_comp.comp ct (Primrec.or.to_comp.comp ca cb),?_⟩
  funext v
  apply propext
  have h1 := congrFun ha v
  have h2 := congrFun hb v
  change test v = true ∧ (p v ∨ q v) ↔ (test v && (a v || b v)) = true
  rw [h1,h2]
  simp only [Bool.and_eq_true,Bool.or_eq_true]

private def defaultPlacement : RotationPlacement := (0,(oneCoeff,zeroCoeff),(zeroRat,zeroRat),(zeroRat,zeroRat))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
private theorem rotations_computable_search (H : BoundCode → ℕ) (total : Computable H) :
    ComputablePred (fun v : List RatPointCode =>
      ∃ c ∈ rotations v, fixedRotationTest H (supportRows v,c) = true) := by
  let V := List RatPointCode
  have pack : Computable (fun p : V × RotationPlacement => (supportRows p.1,p.2)) :=
    Computable.pair (supportRows_primrec.to_comp.comp Computable.fst) Computable.snd
  exact finite_candidate_search_computable defaultPlacement rotations _ rotations_primrec.to_comp
    ((fixedRotationTest_computable H total).comp pack).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
private theorem glides_computable_search (H : BoundCode → ℕ) (total : Computable H) :
    ComputablePred (fun v : List RatPointCode =>
      ∃ c ∈ glidePlacements v, fixedReversingTest H vertexDiameterBound
        (supportRows v,v,c.1.1,glideFromSupports c) = true) := by
  open Computable in
  have pack : Computable (fun p : List RatPointCode × GlidePlacement =>
      (supportRows p.1,p.1,p.2.1.1,glideFromSupports p.2)) :=
    pair (supportRows_primrec.to_comp.comp fst) (pair fst
      (pair (fst.comp (fst.comp snd)) (glideFromSupports_primrec.to_comp.comp snd)))
  have reverse := fixedReversingTest_computable H vertexDiameterBound total vertexDiameterBound_primrec.to_comp
  let row : SignRow := (zeroCoeff,zeroCoeff,zeroCoeff,false)
  exact finite_candidate_search_computable (defaultPlacement,row,row,false) glidePlacements _
    glidePlacements_primrec.to_comp (reverse.comp pack).to₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
theorem polygonSearchOutcome_computable (H : BoundCode → ℕ) (total : Computable H) :
    ComputablePred (polygonSearchOutcome H) :=
  computable_test_disjunction fullHull fullHull_primrec.to_comp (rotations_computable_search H total)
    (glides_computable_search H total)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
theorem registered_computability_from_search (H : BoundCode → ℕ) (total : Computable H)
    (geometricProof : ∀ v : List RatPointCode,
      let P := convexHull ℝ (complexPoint '' {x | x ∈ v})
      polygonSearchOutcome H v ↔ (interior P).Nonempty ∧
        ∃ g : ℂ ≃ᵢ ℂ, RegularSplit g.toHomeomorph P) :
    ComputablePred (fun vertices : List RegistryCode.RegistryVertex =>
      let P := convexHull ℝ (RegistryCode.registeredVertex '' {v | v ∈ vertices})
      (interior P).Nonempty ∧ ∃ g : RegistryPlane ≃ᵢ RegistryPlane, RegularSplit g.toHomeomorph P) := by
  obtain ⟨f,hf,id⟩ := ComputablePred.computable_iff.mp (polygonSearchOutcome_computable H total)
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun x => f (x.map RegistryCode.encodeVertex),hf.comp RegistryCode.encodeVertices_primrec.to_comp,?_⟩
  funext v
  apply propext
  exact (registered_split_in_complex v).trans ((geometricProof _).symm.trans (Iff.of_eq (congrFun id _)))

end Polygon.CodedMotion

namespace Polygon

open Set

private def forgetTopology {X : Type*} [TopologicalSpace X] :
    (X ≃ₜ X) →* Equiv.Perm X where
  toFun := Homeomorph.toEquiv
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem dense_window_unambiguous {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    {A B : Set X} (closedA : IsClosed A) (closedB : IsClosed B)
    (interiors : Disjoint (interior A) (interior B)) (n : ℕ) :
    Dense {x | ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → orbitPoint g.toEquiv x j ∉ A∩B} := by
  let moves : List (X ≃ₜ X) := (List.range (2*n+1)).map (fun k : ℕ => g^((k:ℤ)-n))
  apply (PolygonBase.dense_unambiguous closedA closedB interiors moves).mono
  intro x hx j low high
  let k := (j+n).toNat
  have hbound : k < 2*n+1 := by omega
  have heq : (k:ℤ)-n = j := by omega
  have hi : g^j ∈ moves := by
    apply List.mem_map.mpr
    exact ⟨k,List.mem_range.mpr hbound,by rw [heq]⟩
  have orbit : (g^j) x = orbitPoint g.toEquiv x j := by
    have h := (forgetTopology (X := X)).map_zpow g j
    exact congrArg (fun v : Equiv.Perm X => v x) h
  exact orbit ▸ hx (g^j) hi

end Polygon

namespace Polygon

open Set
open scoped BigOperators

theorem orbit_product_neg (a : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) (last : a m = - a 0) :
    (∏ i ∈ Finset.range m, a (i+1)) = -(∏ i ∈ Finset.range m, a i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Finset.prod_range_succ (fun i => a (i+1)), Finset.prod_range_succ' a n, last]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def linearProduct {I : Type*} [Fintype I] (f : I → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∏ i, f i x

theorem linearProduct_smul {I : Type*} [Fintype I] (f : I → E →L[ℝ] ℝ)
    (t : ℝ) (x : E) :
    linearProduct f (t • x) = t ^ Fintype.card I * linearProduct f x := by
  simp only [linearProduct, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem linearProduct_neg_of_odd {I : Type*} [Fintype I]
    (F : I → E → ℝ) (move : E → E) (x : E) (odd : Odd (Fintype.card I))
    (flips : ∀ i, F i (move x) = -F i x) :
    (∏ i, F i (move x)) = -(∏ i, F i x) := by
  calc
    (∏ i, F i (move x)) = ∏ i, (-1 : ℝ) * F i x := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [flips i, neg_mul, one_mul]
    _ = -(∏ i, F i x) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, odd.neg_one_pow, neg_one_mul]

theorem connected_closure_of_radial {U : Set E} (hasU : U.Nonempty)
    (radial : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t ≤ 1 → t • x ∈ U) :
    IsConnected (closure U) := by
  obtain ⟨x, hx⟩ := hasU
  have origin : (0 : E) ∈ closure U := by
    apply closure_mono (t := U) ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ 0 x))
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add]
    exact radial x hx b hb (by linarith)
  have star : StarConvex ℝ 0 (insert 0 U) := by
    apply (starConvex_iff_forall_pos (mem_insert _ _)).mpr
    intro y hy a b ha hb hab
    rw [smul_zero, zero_add]
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact by simp
    · exact mem_insert_of_mem 0 (radial y hy b hb (by linarith))
  have same : closure (insert (0 : E) U) = closure U := by
    apply Subset.antisymm
    · exact closure_minimal (insert_subset_iff.mpr ⟨origin, subset_closure⟩) isClosed_closure
    · exact closure_mono (subset_insert _ _)
  rw [← same]
  exact (star.isPathConnected (mem_insert _ _)).isConnected.closure

theorem positive_sector_connected {I : Type*} [Fintype I]
    (f : I → E →L[ℝ] ℝ) {C : Set E} (convexC : Convex ℝ C) (center : (0 : E) ∈ interior C)
    (hasPositive : (interior C ∩ {x | 0 < linearProduct f x}).Nonempty) :
    IsConnected (closure (interior C ∩ {x | 0 < linearProduct f x})) := by
  apply connected_closure_of_radial hasPositive
  intro x hx t ht ht1
  constructor
  · have h := convexC.interior center hx.1 (show 0 ≤ 1-t by linarith) ht.le (by ring)
    simpa only [smul_zero, zero_add] using h
  · change 0 < linearProduct f (t • x)
    rw [linearProduct_smul]
    exact mul_pos (pow_pos ht _) hx.2

end Polygon

namespace Polygon

open Set
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem simple_zero_positive_factor {U : Set E} (openU : IsOpen U) {x : E} (hx : x ∈ U)
    (f : E →L[ℝ] ℝ) (openF : IsOpenMap f) (zeroF : f x = 0)
    (Q : E → ℝ) (continuousQ : Continuous Q) (positiveQ : 0 < Q x) :
    x ∈ closure (U ∩ {z | 0 < f z * Q z}) ∩ closure (U ∩ {z | f z * Q z < 0}) := by
  let W := U ∩ {z | 0 < Q z}
  have openW : IsOpen W := openU.inter (isOpen_lt continuous_const continuousQ)
  have hxW : x ∈ W := ⟨hx, positiveQ⟩
  have hp : x ∈ closure (f ⁻¹' Ioi 0) := by
    rw [← openF.preimage_closure_eq_closure_preimage f.continuous, closure_Ioi]
    simp [zeroF]
  have hn : x ∈ closure (f ⁻¹' Iio 0) := by
    rw [← openF.preimage_closure_eq_closure_preimage f.continuous, closure_Iio]
    simp [zeroF]
  constructor
  · apply closure_mono _ (openW.inter_closure ⟨hxW, hp⟩)
    rintro z ⟨⟨hzU,hzQ⟩,hzf⟩
    refine ⟨hzU, ?_⟩
    change 0 < f z * Q z
    exact mul_pos hzf hzQ
  · apply closure_mono _ (openW.inter_closure ⟨hxW, hn⟩)
    rintro z ⟨⟨hzU,hzQ⟩,hzf⟩
    refine ⟨hzU, ?_⟩
    change f z * Q z < 0
    exact mul_neg_of_neg_of_pos hzf hzQ

theorem simple_zero_product_contact {I : Type*} [Fintype I]
    (f : I → E →L[ℝ] ℝ) (i : I) (openF : IsOpenMap (f i))
    {U : Set E} (openU : IsOpen U) {x : E} (hx : x ∈ U)
    (zeroF : f i x = 0) (other : ∀ j ≠ i, f j x ≠ 0) :
    x ∈ closure (U ∩ {z | 0 < linearProduct f z}) ∩
      closure (U ∩ {z | linearProduct f z < 0}) := by
  classical
  let Q : E → ℝ := fun z => ∏ j ∈ Finset.univ.erase i, f j z
  have cQ : Continuous Q := continuous_finsetProd _ fun j _ => (f j).continuous
  have nzQ : Q x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => other j (Finset.ne_of_mem_erase hj)
  have product (z) : linearProduct f z = f i z * Q z := by
    change (∏ j, f j z) = f i z * ∏ j ∈ Finset.univ.erase i, f j z
    rw [mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rcases lt_or_gt_of_ne nzQ with negativeQ | positiveQ
  · have h := simple_zero_positive_factor openU hx (f i) openF zeroF
      (-Q) cQ.neg (by simpa using negativeQ)
    constructor
    · apply closure_mono _ h.2
      rintro z ⟨hzU,hz⟩
      refine ⟨hzU, ?_⟩
      change 0 < linearProduct f z
      rw [product]
      change f i z * (-Q z) < 0 at hz
      simpa using hz
    · apply closure_mono _ h.1
      rintro z ⟨hzU,hz⟩
      refine ⟨hzU, ?_⟩
      change linearProduct f z < 0
      rw [product]
      change 0 < f i z * (-Q z) at hz
      simpa using hz
  · have h := simple_zero_positive_factor openU hx (f i) openF zeroF Q cQ positiveQ
    constructor
    · apply closure_mono _ h.1
      rintro z ⟨hzU,hz⟩
      refine ⟨hzU, ?_⟩
      change 0 < linearProduct f z
      rwa [product]
    · apply closure_mono _ h.2
      rintro z ⟨hzU,hz⟩
      refine ⟨hzU, ?_⟩
      change linearProduct f z < 0
      rwa [product]

theorem core_boundary_contact {I : Type*} [Fintype I]
    (f : I → E →L[ℝ] ℝ) (i : I) (openF : IsOpenMap (f i))
    {C : Set E} (convexC : Convex ℝ C) (center : (0:E) ∈ interior C)
    {x : E} (hx : x ∈ C) (zeroF : f i x = 0) (other : ∀ j ≠ i, f j x ≠ 0) :
    x ∈ closure (interior C ∩ {z | 0 < linearProduct f z}) ∩
      closure (interior C ∩ {z | linearProduct f z < 0}) := by
  let U : Set E := interior C ∩ {z | 0 < linearProduct f z}
  let V : Set E := interior C ∩ {z | linearProduct f z < 0}
  have segment : openSegment ℝ 0 x ⊆ closure U ∩ closure V := by
    intro y hy
    have inCore := convexC.openSegment_interior_self_subset_interior center hx hy
    rw [openSegment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [smul_zero, zero_add] at inCore ⊢
    apply simple_zero_product_contact f i openF isOpen_interior inCore
    · rw [map_smul, zeroF, smul_zero]
    · intro j hj
      rw [map_smul, smul_eq_mul]
      exact mul_ne_zero ht.1.ne' (other j hj)
  change x ∈ closure U ∩ closure V
  rw [← (isClosed_closure.inter isClosed_closure : IsClosed (closure U ∩ closure V)).closure_eq]
  exact closure_mono segment (segment_subset_closure_openSegment (right_mem_segment ℝ 0 x))

end Polygon

namespace Polygon

open Set

theorem recover_color_with_core {X : Type*} [TopologicalSpace X] {D U A C : Set X}
    (dense : Dense D) (openU : IsOpen U) (regularA : closure (interior A) = A)
    (closedC : IsClosed C)
    (fits : ∀ x ∈ D, x ∉ C → (x ∈ U ↔ x ∈ interior A)) :
    C ∪ closure U = C ∪ A := by
  have closedA : IsClosed A := regularA ▸ isClosed_closure
  apply Subset.antisymm
  · apply union_subset subset_union_left
    have below : U ∩ D ⊆ C ∪ A := by
      rintro x ⟨hx,hD⟩
      by_cases hC : x ∈ C
      · exact Or.inl hC
      · exact Or.inr (interior_subset ((fits x hD hC).mp hx))
    have incl := closure_minimal below (closedC.union closedA)
    rwa [closure_open_inter_dense openU dense] at incl
  · apply union_subset subset_union_left
    have below : interior A ∩ D ⊆ C ∪ closure U := by
      rintro x ⟨hx,hD⟩
      by_cases hC : x ∈ C
      · exact Or.inl hC
      · exact Or.inr (subset_closure ((fits x hD hC).mpr hx))
    have incl := closure_minimal below (closedC.union isClosed_closure)
    rwa [closure_open_inter_dense isOpen_interior dense,regularA] at incl

theorem invariant_core_touches_both {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    {A B C P : Set X} (nonempty : C.Nonempty) (inside : C ⊆ P) (invariant : g '' C = C)
    (cover : A ∪ B = P) (move : g '' A = B) :
    (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty := by
  obtain ⟨x,hx⟩ := nonempty
  have both := cover.symm ▸ inside hx
  rcases both with ha | hb
  · exact ⟨⟨x,hx,ha⟩,⟨g x,invariant ▸ mem_image_of_mem _ hx,move ▸ mem_image_of_mem _ ha⟩⟩
  · have existsA : x ∈ g '' A := move.symm ▸ hb
    have existsC := invariant.symm ▸ hx
    obtain ⟨y,hy,gy⟩ := existsA
    obtain ⟨z,hz,gz⟩ := existsC
    have eq := g.injective (gy.trans gz.symm)
    exact ⟨⟨y,eq.symm ▸ hz,hy⟩,⟨x,hx,hb⟩⟩

theorem symmetric_core_center_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (convexC : Convex ℝ C) (nonempty : (interior C).Nonempty)
    (reflection : ∀ x ∈ interior C, -x ∈ interior C) : (0:E) ∈ interior C := by
  obtain ⟨x,hx⟩ := nonempty
  have middle := convexC.interior hx (reflection x hx)
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_neg,add_neg_cancel] using middle

end Polygon

section
noncomputable section

namespace Polygon

open Set
open scoped BigOperators

theorem circle_even_order_half_power (u : Circle) (m : ℕ) (hm : 0 < m)
    (order : orderOf u = 2 * m) : u ^ m = -1 := by
  have full : u ^ (2 * m) = 1 := order ▸ pow_orderOf_eq_one u
  have square : ((u : ℂ) ^ m) ^ 2 = (1 : ℂ) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, ← Circle.coe_pow, full, Circle.coe_one, one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with one | negative
  · have eq : u ^ m = 1 := Circle.ext (by simpa only [Circle.coe_pow, Circle.coe_one] using one)
    have div := order ▸ orderOf_dvd_of_pow_eq_one eq
    have leq := Nat.le_of_dvd hm div
    omega
  · exact Circle.ext (by simpa using negative)

private theorem circle_infinite : Infinite Circle := by
  let _ : Infinite (Ico (0 : ℝ) Real.pi) := Ico.infinite Real.pi_pos
  have inj := Circle.exp_injOn_Ico (a := 0) (b := Real.pi) (by linarith [Real.pi_pos])
  exact Infinite.of_injective (fun t : Ico (0 : ℝ) Real.pi => Circle.exp t.val)
    fun x y eq => Subtype.ext (inj x.property y.property eq)

private theorem rotation_quotient_infinite (u : Circle) (finite : IsOfFinOrder u) :
    Infinite (Circle ⧸ Subgroup.zpowers u) := by
  apply not_finite_iff_infinite.mp
  intro fin
  have fU : Finite (Subgroup.zpowers u) := Set.finite_coe_iff.mpr finite.finite_zpowers
  exact (not_finite_iff_infinite.mpr circle_infinite)
    ((finite_iff_subgroup_quotient (Subgroup.zpowers u)).mpr ⟨fU,fin⟩)

private theorem odd_representing_superset {Q : Type*} [Infinite Q] (needed : Finset Q) :
    ∃ reps : Finset Q, needed ⊆ reps ∧ Odd reps.card := by
  classical
  by_cases h : Odd needed.card
  · exact ⟨needed, Finset.Subset.refl _, h⟩
  obtain ⟨q, hq⟩ := needed.exists_notMem
  refine ⟨insert q needed, Finset.subset_insert _ _, ?_⟩
  rw [Finset.card_insert_of_notMem hq]
  exact Nat.odd_add_one.mpr h

theorem odd_projective_core_directions (u : Circle) (m : ℕ) (hm : 0 < m)
    (order : orderOf u = 2*m) (contacts : Finset Circle) :
    ∃ orbitClasses : Finset (Circle ⧸ Subgroup.zpowers u), Odd orbitClasses.card ∧
      ∃ representative : orbitClasses → Circle,
        (∀ i, (representative i : Circle ⧸ Subgroup.zpowers u) = i.val) ∧
        ∀ d ∈ contacts, ∃ i : orbitClasses, ∃ j : Fin m,
          d = u ^ j.val * representative i ∨ d = -(u ^ j.val * representative i) := by
  classical
  let H := Subgroup.zpowers u
  let Q := Circle ⧸ H
  have hfin := orderOf_pos_iff.mp (by rw [order]; omega)
  let _ : Infinite Q := rotation_quotient_infinite u hfin
  let needed := contacts.image (fun d : Circle => (d : Q))
  obtain ⟨classes, included, odd⟩ := odd_representing_superset needed
  have onto : ∀ q : Q, ∃ d : Circle, (d : Q) = q := QuotientGroup.mk_surjective
  choose chooseRep chooseRep_spec using onto
  let rep : classes → Circle := fun i => chooseRep i.val
  have rep_class (i : classes) : (rep i : Q) = i.val := chooseRep_spec _
  refine ⟨classes, odd, rep, rep_class, ?_⟩
  intro d hd
  have includedD := included (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
  let i : classes := ⟨d, includedD⟩
  have equal : (d : Q) = rep i := (rep_class i).symm
  have member := QuotientGroup.eq_iff_div_mem.mp equal
  obtain ⟨j,hj,key⟩ := Finset.mem_image.mp (hfin.mem_zpowers_iff_mem_range_orderOf.mp member)
  have j_lt : j < 2*m := by simpa [order] using Finset.mem_range.mp hj
  have d_eq := div_eq_iff_eq_mul.mp key.symm
  by_cases j_small : j < m
  · exact ⟨i,⟨j,j_small⟩,Or.inl d_eq⟩
  · have diff_lt : j-m < m := by omega
    have split_pow : u ^ j = u ^ (j-m) * u ^ m := by
      rw [← pow_add, show j-m+m = j by omega]
    refine ⟨i,⟨j-m,diff_lt⟩,Or.inr ?_⟩
    rw [d_eq, split_pow, circle_even_order_half_power u m hm order]
    simp

theorem projective_core_direction_unique {I : Type*}
    (u : Circle) (m : ℕ) (hm : 0 < m) (order : orderOf u = 2*m)
    (rep : I → Circle)
    (distinct : Function.Injective fun i => (rep i : Circle ⧸ Subgroup.zpowers u))
    {i k : I} {j l : Fin m}
    (same : u ^ j.val * rep i = u ^ l.val * rep k ∨
      u ^ j.val * rep i = -(u ^ l.val * rep k)) : i = k ∧ j = l := by
  let label := QuotientGroup.mk' (Subgroup.zpowers u)
  have u_class : label u = 1 :=
    (QuotientGroup.eq_one_iff u).mpr (Subgroup.mem_zpowers u)
  have pow_class (n : ℕ) (d : Circle) : label (u ^ n*d) = label d := by
    rw [map_mul, map_pow, u_class, one_pow, one_mul]
  obtain ⟨n,hn,eq,alt⟩ : ∃ n < 2*m, u^j.val*rep i = u^n*rep k ∧ (n=l.val ∨ m ≤ n) := by
    rcases same with h|h
    · exact ⟨l.val,by omega,h,Or.inl rfl⟩
    refine ⟨m+l.val,by omega,?_,Or.inr (by omega)⟩
    rw [h,pow_add,circle_even_order_half_power u m hm order,neg_one_mul,neg_mul]
  have hh : i = k := distinct (show label (rep i) = label (rep k) from by
    simpa only [pow_class] using congrArg label eq)
  subst k
  have je : j.val = n := pow_injOn_Iio_orderOf (x := u)
    (show j.val < orderOf u by omega) (show n < orderOf u by omega) (mul_right_cancel eq)
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem half_orbit_core_product_flip {I : Type*} [Fintype I] (u : Circle) (m : ℕ)
    (hm : 0 < m) (order : orderOf u = 2*m) (odd : Odd (Fintype.card I))
    (f : I → ℂ →L[ℝ] ℝ) (x : ℂ) :
    (∏ i, ∏ j ∈ Finset.range m, f i ((u : ℂ)^j*((u : ℂ)*x))) =
      -(∏ i, ∏ j ∈ Finset.range m, f i ((u : ℂ)^j*x)) := by
  have half : (u : ℂ) ^ m = -1 := by
    have coe := congrArg (fun z : Circle => (z : ℂ)) (circle_even_order_half_power u m hm order)
    simpa only [Circle.coe_pow, Circle.coe_neg, Circle.coe_one] using coe
  apply linearProduct_neg_of_odd
    (fun i z => ∏ j ∈ Finset.range m, f i ((u : ℂ)^j*z)) (fun z => (u : ℂ)*z) x odd
  intro i
  have endpoint : f i ((u : ℂ)^m*x) = -f i ((u : ℂ)^0*x) := by
    simp [half]
  rw [← orbit_product_neg (fun j => f i ((u : ℂ)^j*x)) hm.ne' endpoint]
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_succ, mul_assoc]

end Polygon
end

namespace Polygon

open Set Complex

theorem conjugated_rotation_iteration {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ ℂ) (g : X ≃ₜ X) (u : Circle) (agree : ∀ x, h (g x) = (u:ℂ)*h x)
    (n : ℕ) (x : X) : h (g^[n] x) = (u:ℂ)^n * h x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',agree,ih,pow_succ',mul_assoc]

theorem conjugated_rotation_power {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ ℂ) (g : X ≃ₜ X) (u : Circle) (agree : ∀ x, h (g x) = (u:ℂ)*h x) (n : ℕ) :
    g.toEquiv^n = 1 ↔ u^n = 1 := by
  have v (x : X) : h ((g.toEquiv^n) x) = (u:ℂ)^n * h x := by
    rw [Equiv.Perm.coe_pow]
    exact conjugated_rotation_iteration h g u agree n x
  constructor
  · intro eq
    have atOne := v (h.symm 1)
    rw [eq,Equiv.Perm.one_apply,h.apply_symm_apply,mul_one] at atOne
    apply Subtype.ext
    simpa only [Circle.coe_pow,Circle.coe_one] using atOne.symm
  · intro eq
    have cast := congrArg (fun z : Circle => (z:ℂ)) eq
    simp only [Circle.coe_pow,Circle.coe_one] at cast
    apply Equiv.ext
    intro x
    apply h.injective
    rw [v,cast,one_mul]
    rfl

theorem aligned_even_rotation_core_center {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ ℂ) (g : X ≃ₜ X) (u : Circle) (agree : ∀ x, h (g x) = (u:ℂ)*h x)
    (q : ℕ) (positive : 0 < q) (order : orderOf u = q) (even : q%2=0)
    {C : Set X} (full : (interior C).Nonempty) (convex : Convex ℝ (h '' C))
    (stable : g '' interior C = interior C) : (0:ℂ) ∈ interior (h '' C) := by
  have hq : q = 2*(q/2) := by omega
  have hpos : 0 < q/2 := by omega
  have half := congrArg (fun z : Circle => (z:ℂ))
    (circle_even_order_half_power u (q/2) hpos (order.trans hq))
  simp only [Circle.coe_pow,Circle.coe_neg,Circle.coe_one] at half
  have stays (n : ℕ) (x : X) (inside : x ∈ interior C) : g^[n] x ∈ interior C := by
    induction n with
    | zero => exact inside
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact stable ▸ mem_image_of_mem g ih
  apply symmetric_core_center_interior convex
  · rw [← h.image_interior]
    exact full.image h
  · rw [← h.image_interior]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨g^[q/2] x,stays _ x hx,?_⟩
    rw [conjugated_rotation_iteration h g u agree,half,neg_one_mul]

end Polygon

namespace Polygon.CodedMotion

open Complex PolygonBase

theorem displacement_value (p q : RatPointCode) :
    complexRat (decodeRatPoint (displacement p q)) = complexPoint q - complexPoint p := by
  apply Complex.ext <;>
    simp [_root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint,complexPoint,displacement,ratSub_correct,Rat.cast_sub]

private theorem samePoint_value (p q : RatPointCode) :
    samePoint p q = true ↔ complexPoint p = complexPoint q := by
  simp only [samePoint,coordinateEq,Bool.and_eq_true,decide_eq_true_eq,RationalCode.compareLE_correct]
  simp [complexPoint,_root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint,Complex.ext_iff,le_antisymm_iff]

theorem displacement_mem_directions (vertices : List RatPointCode) {p q : RatPointCode}
    (hp : p ∈ vertices) (hq : q ∈ vertices) (distinct : complexPoint p ≠ complexPoint q) :
    displacement p q ∈ distinctDirections vertices := by
  have no := Bool.eq_false_iff.mpr (fun h => distinct ((samePoint_value p q).mp h))
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_filterMap.mpr ⟨q,hq,by simp [no]⟩⟩

theorem distinct_direction_nonzero (vertices : List RatPointCode) {a : RatPointCode}
    (inPool : a ∈ distinctDirections vertices) : 0 < lengthSquared (decodeRatPoint a) := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp inPool
  obtain ⟨q,_,eq⟩ := List.mem_filterMap.mp hp
  cases same : samePoint p q
  · have aEq : displacement p q = a := Option.some.inj (by simpa only [same,Bool.cond_false] using eq)
    have nonzero : complexRat (decodeRatPoint a) ≠ 0 := by
      rw [← aEq,displacement_value]
      apply sub_ne_zero.mpr
      intro equal
      have impossible := (samePoint_value p q).mpr equal.symm
      rw [same] at impossible
      contradiction
    have positive : 0 < (lengthSquared (decodeRatPoint a):ℝ) := by
      rw [rat_length]
      exact lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp nonzero))
    exact_mod_cast positive
  · simp only [same,Bool.cond_true,reduceCtorEq] at eq


theorem reverse_displacement_changes_ratio (p q : ℚ × ℚ) :
    normalizedRatio p (-q.1,-q.2) = -normalizedRatio p q := by
  have same : lengthSquared (-q.1,-q.2) = lengthSquared q := by simp [lengthSquared]
  have neg : complexRat (rayNumerator p (-q.1,-q.2)) = -complexRat (rayNumerator p q) := by
    apply Complex.ext <;>
      simp [_root_.Polygon.CodedMotion.complexRat_coordinates,rayNumerator,Rat.cast_mul,Rat.cast_add,Rat.cast_sub] <;> ring
  rw [normalizedRatio,normalizedRatio,same,neg,neg_div]

end Polygon.CodedMotion

namespace Polygon

open Set Function

theorem dense_circle_natural_powers (u : Circle) (hu : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) :
    DenseRange (fun n : ℕ => u ^ n) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  let _ : Fact (0 < T) := ⟨hT⟩
  let e := AddCircle.homeomorphCircle hT.ne'
  let angle := e.symm u
  have he : AddCircle.toCircle angle = u :=
    (AddCircle.homeomorphCircle_apply hT.ne' angle).symm.trans (e.apply_symm_apply u)
  have horder : addOrderOf angle = 0 := by
    by_contra h
    have hp : u ^ addOrderOf angle = 1 := by
      rw [← he, ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
    exact hu _ (Nat.pos_of_ne_zero h) hp
  have hd := AddCircle.denseRange_zsmul_iff.mpr horder
  apply denseRange_zpow_iff_pow.mp
  apply (e.surjective.denseRange.dense_image e.continuous hd).mono
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, ((AddCircle.homeomorphCircle_apply hT.ne' _).trans
    ((AddCircle.toCircle_zsmul angle n).trans (congrArg (· ^ n) he))).symm⟩

theorem infinite_rotation_center_not_interior (u : Circle)
    (order : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) (g : ℂ ≃ₜ ℂ) (center : ℂ)
    (formula : ∀ z, g z = center + (u : ℂ)*(z-center))
    {A B P : Set ℂ} (transport : g '' A = B) (cover : A ∪ B = P)
    (regularA : closure (interior A) = A) (regularB : closure (interior B) = B)
    (disjoint : Disjoint (interior A) (interior B)) :
    center ∉ interior P := by
  intro hc
  have fixed : g center = center := by simp [formula]
  have centerA : center ∈ A := by
    have member := cover ▸ interior_subset hc
    rcases member with inA | inB
    · exact inA
    · obtain ⟨y,hy,hyc⟩ := (transport.symm ▸ inB : center ∈ g '' A)
      exact (g.injective (hyc.trans fixed.symm)) ▸ hy
  obtain ⟨r,positive,ballIn⟩ := Metric.isOpen_iff.mp isOpen_interior center hc
  let D := Metric.ball center r
  have both : (closure (interior A) ∩ D).Nonempty :=
    ⟨center, regularA.symm ▸ centerA, Metric.mem_ball_self positive⟩
  obtain ⟨x,hx,hxD⟩ := (closure_inter_open_nonempty_iff Metric.isOpen_ball).mp both
  let f (v : Circle) := center + (v:ℂ)*(x-center)
  have inside (v : Circle) : f v ∈ interior P := by
    apply ballIn
    change dist (f v) center < r
    rw [dist_eq_norm,show f v-center = (v:ℂ)*(x-center) by simp [f],norm_mul,v.norm_coe,one_mul]
    simpa only [D,Metric.mem_ball,dist_eq_norm] using hxD
  have step (v : Circle) : f (u*v) = g (f v) := by
    simp only [formula,f,Circle.coe_mul,add_sub_cancel_left,mul_assoc]
  have move : g '' interior A = interior B := by rw [g.image_interior,transport]
  have clA := regularA ▸ isClosed_closure
  have disj : Disjoint (interior A) B := regularB ▸ disjoint.closure_right isOpen_interior
  have even (n : ℕ) : f ((u^2)^n) ∈ A := by
    induction n with
    | zero => simpa [f] using (interior_subset hx : x ∈ A)
    | succ n ih =>
      have all := inside ((u^2)^(n+1))
      rw [pow_succ',show u^2*(u^2)^n = u*(u*(u^2)^n) by rw [pow_two,mul_assoc],step,step] at all ⊢
      by_contra outside
      have sub : interior P \ A ⊆ B := by
        rintro z ⟨hz,hz'⟩
        exact (show z ∈ A ∪ B from cover.symm ▸ interior_subset hz).resolve_left hz'
      have hit : g (g (f ((u^2)^n))) ∈ interior B := interior_mono sub ((isOpen_interior.sdiff clA).interior_eq.symm ▸ ⟨all,outside⟩)
      rw [← move] at hit
      obtain ⟨z,hz,eq⟩ := hit
      exact Set.disjoint_left.mp disj (g.injective eq ▸ hz) (transport ▸ mem_image_of_mem g ih)
  have dense := dense_circle_natural_powers (u^2) (fun n hn e =>
    order (2*n) (Nat.mul_pos (by decide) hn) ((pow_mul u 2 n).trans e))
  have hf : Continuous f := continuous_const.add (continuous_subtype_val.mul continuous_const)
  have mem : f u ∈ A := clA.closure_subset (map_mem_closure hf (dense u) (by
    rintro _ ⟨n,rfl⟩
    exact even n))
  have sep : Disjoint A (interior B) := regularA ▸ disjoint.closure_left isOpen_interior
  exact Set.disjoint_left.mp sep mem (by
    rw [← move]
    exact ⟨x,hx,formula x⟩)

end Polygon

namespace Polygon.CodedMotion

open Set PolygonBase QuadraticCode

theorem closed_support_hull_convex (d : ℕ) (vertices : List RatPointCode) :
    Convex ℝ (closedCodePolygon d (supportRows vertices)) := by
  rw [closedCode_as_weakCell]
  exact weakCell_convex _

theorem full_support_hull_regular (d : ℕ) (vertices : List RatPointCode) (full : fullHull vertices = true) :
    closure (interior (closedCodePolygon d (supportRows vertices))) = closedCodePolygon d (supportRows vertices) := by
  have closed : IsClosed (closedCodePolygon d (supportRows vertices)) := by
    rw [closedCode_as_weakCell]
    exact weakCell_closed _
  have nonempty : (interior (closedCodePolygon d (supportRows vertices))).Nonempty := by
    have inside := (fullHull_correct vertices).mp full
    rw [← supported_hull_identity vertices d full, ← planeAsComplex.image_interior,image_nonempty] at inside
    exact inside
  rw [(closed_support_hull_convex d vertices).closure_interior_eq_closure_of_nonempty_interior nonempty,
    closed.closure_eq]

theorem supported_rows_nonzero (d : ℕ) (vertices : List RatPointCode) :
    ∀ r ∈ supportRows vertices, (rowConstraint d r).1 ≠ 0 := by
  intro r hr vanish
  obtain ⟨p,hp,q,hq,admissible,rfl⟩ := (mem_supportRows vertices r).mp hr
  have distinct := (admissibleSupport_correct vertices p q).mp admissible |>.1
  let w := complexPoint q - complexPoint p
  have eq (z : ℂ) := supportRowGap d p q (planeAsComplex.symm z)
  have a := eq (w*Complex.I)
  have b := eq 0
  rw [rowGap_eq_sub,vanish,planeAsComplex.apply_symm_apply] at a b
  have h : normalForm w (w*Complex.I) = 0 := by
    simpa only [map_zero,sub_zero,sub_eq_self] using a.symm.trans b
  have val : normalForm w (w*Complex.I) = Complex.normSq w := by simp [Complex.normSq_apply]
  exact distinct (sub_eq_zero.mp (Complex.normSq_eq_zero.mp (val.symm.trans h))).symm

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase


open QuadraticCode

private theorem boundarySide (v : List RatPointCode) (full : fullHull v = true)
    (S : Set ℂ) (idS : S = complexPoint '' {p | p ∈ v}) {a : ℂ}
    (ha : a ∈ convexHull ℝ S) (out : a ∉ interior (convexHull ℝ S)) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      let f := normalForm (q-p)
      f p = f a ∧ (∀ z ∈ convexHull ℝ S, f z ≤ f a) ∧
        ∀ z ∈ interior (convexHull ℝ S), f z < f a := by
  subst S
  rw [← supported_hull_identity v 0 full] at ha out ⊢
  rw [← planeAsComplex.image_interior] at out ⊢
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨r,hr,bad,_⟩ := outside_coded_interior_support 0 _ (supported_rows_nonzero 0 v)
    x (fun h => out ⟨x,h,rfl⟩)
  obtain ⟨p,hp,q,hq,good,rfl⟩ := (mem_supportRows v r).mp hr
  let f := normalForm (complexPoint q-complexPoint p)
  have gap := supportRowGap 0 p q
  have eq := sub_eq_zero.mp ((gap x).symm.trans (le_antisymm bad (hx _ hr)))
  refine ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,((admissibleSupport_correct v p q).mp good).1,eq,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (sub_nonneg.mp ((gap y) ▸ hy _ hr : 0 ≤ f (complexPoint p)-f (planeAsComplex y))).trans eq.le
  · rintro _ ⟨y,hy,rfl⟩
    rw [interior_closedCodePolygon _ _ (supported_rows_nonzero 0 v)] at hy
    have h : 0 < rowGap 0 (supportRow p q) y := by
      rw [rowGap_eq_sub,sub_pos]
      exact hy _ (List.mem_map.mpr ⟨_,hr,rfl⟩)
    rw [gap] at h
    exact (sub_pos.mp h).trans_le eq.le

open Filter
open scoped Topology

set_option maxHeartbeats 1400000 in
theorem finite_rotation_candidates_cover (vertices : List RatPointCode) (full : fullHull vertices = true)
    (g : ℂ ≃ₜ ℂ) (u c : ℂ) (unit : ‖u‖ = 1) (different : u ≠ 1)
    (turn : ∀ z, g z = c+u*(z-c))
    (split : RegularSplit g (convexHull ℝ (complexPoint '' {v | v ∈ vertices}))) :
    ∃ input ∈ rotations vertices,
      evalCoefficient input.1 input.2.1 = u ∧
      ∀ x : PlaneCoord, planeAsComplex (evalMotion input.1 (placeRotation input) x) = g (planeAsComplex x) := by
  classical
  let s := complexPoint '' {v | v ∈ vertices}
  let P := convexHull ℝ s
  have finite : s.Finite := Set.Finite.image _ (List.finite_toSet vertices)
  have fullP : (interior P).Nonempty := (fullHull_correct vertices).mp full
  obtain ⟨A,B,conA,_,_,_,regA,regB,cover,disj,move⟩ := split
  have coverP : A ∪ B = P := cover
  have distG (y : ℂ) : ‖g y-c‖ = ‖y-c‖ := by rw [turn,add_sub_cancel_left,norm_mul,unit,one_mul]
  have image (z : ℂ) (hz : z ∈ A) : g z ∈ B := move ▸ mem_image_of_mem g hz
  have incA := coverP ▸ subset_union_left
  have incB := coverP ▸ subset_union_right
  have clA := regA ▸ isClosed_closure
  have clB := regB ▸ isClosed_closure
  have compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) finite
  obtain ⟨a,ha,maximal⟩ := (compact.of_isClosed_subset clA incA).exists_isMaxOn conA.nonempty
    (by fun_prop : ContinuousOn (fun z : ℂ => ‖z-c‖) A)
  have bound : P ⊆ Metric.closedBall c ‖a-c‖ := by
    rw [← coverP,← move]
    rintro y (h|⟨z,h,rfl⟩) <;> rw [Metric.mem_closedBall,dist_eq_norm]
    · exact maximal h
    · rw [distG]; exact maximal h
  have extreme (z : ℂ) (hz : z ∈ P) (e : ‖z-c‖ = ‖a-c‖) : z ∈ P.extremePoints ℝ := by
    apply inter_extremePoints_subset_extremePoints_of_subset bound
    exact ⟨hz,by rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere,Metric.mem_sphere,dist_eq_norm]; exact e⟩
  have vertex (z : ℂ) (hz : z ∈ P) (e : ‖z-c‖ = ‖a-c‖) : z ∈ s :=
    extremePoints_convexHull_subset (extreme z hz e)
  have va := vertex a (incA ha) rfl
  have rb := distG a
  have vb := vertex _ (incB (image a ha)) rb
  have ne : a ≠ g a := by
    intro eq
    rw [turn] at eq
    have product : (u-1)*(a-c)=0 := by linear_combination -eq
    have h := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr different))
    rw [h,sub_self,norm_zero,Metric.closedBall_zero] at bound
    exact fullP.ne_empty (subset_empty_iff.mp (by simpa only [interior_singleton] using interior_mono bound))
  have affine (y : ℂ) : u*(y-a) = g y-g a := by rw [turn y,turn a]; ring
  have parallel :
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ ∃ r ∈ s, ∃ w ∈ s, r ≠ w ∧
        normalForm (w-r) (u*(q-p)) = 0 := by
    by_cases after : g a ∈ A
    · refine ⟨a,va,g a,vb,ne,g a,vb,_,vertex _ (incB (image _ after))
        ((distG (g a)).trans rb),g.injective.ne ne,?_⟩
      rw [affine]; simp [mul_comm]
    by_cases before : a ∈ B
    · rw [← move] at before
      obtain ⟨p,hp,h⟩ := before
      have np : p ≠ a := fun eq => ne (h.symm.trans (congrArg g eq))
      have rad := (distG p).symm.trans (congrArg (fun z => ‖z-c‖) h)
      refine ⟨p,vertex p (incA hp) rad,a,va,np,a,va,g a,vb,ne,?_⟩
      rw [show u*(a-p) = g a-g p by rw [turn,turn]; ring,h]
      simp [mul_comm]
    obtain ⟨p,hp,q,hq,np,eq,_,strict⟩ :=
      boundarySide vertices full s rfl (incA ha) (fun h => Set.disjoint_left.mp (disjoint_interior_extremePoints P) h (extreme _ (incA ha) rfl))
    let f := normalForm (q-p)
    have existsW : ∃ w ∈ s, w ≠ a ∧ f w = f a := by
      by_cases e : p = a
      · exact ⟨q,hq,fun h => np (e.trans h.symm),by
          rw [← e]; simp [f]; ring⟩
      exact ⟨p,hp,e,eq⟩
    obtain ⟨w,hw,nw,ew⟩ := existsW
    let d := w-a
    have fd : f d = 0 := by rw [show d = w-a from rfl,map_sub,ew,sub_self]
    let Z := fun t : ℝ => a + t • d
    have walk (t : ℝ) (ht : t ∈ Icc 0 1) : Z t ∈ P := by
      apply (convex_convexHull ℝ s).segment_subset (incA ha) (subset_convexHull ℝ s hw)
      rw [segment_eq_image']
      exact ⟨t,ht,rfl⟩
    have safe (t : ℝ) : Z t ∉ interior P := by
      intro h
      have lt : f (Z t) < f a := strict _ h
      unfold Z at lt
      rw [map_add,map_smul,fd,smul_zero,add_zero] at lt
      exact (lt_irrefl _) lt
    have co : Continuous Z := by unfold Z; fun_prop
    have ev : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (Z t ∉ B ∧ g (Z t) ∉ A) ∧ Z (2*t) ∉ B := by
      refine (((clB.isOpen_compl.preimage co).inter
        (clA.isOpen_compl.preimage (g.continuous.comp co))).inter
          (clB.isOpen_compl.preimage (co.comp ((continuous_const (y := (2:ℝ))).mul continuous_id)))).mem_nhds ?_
      simpa [Z,Function.comp_def] using And.intro (And.intro before after) before
    have pos0 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (1/2:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨t,⟨pos,small⟩,⟨off,off'⟩,off2⟩ := (pos0.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    have carry (k : ℝ) (hk : k ∈ Icc 0 1) (n : Z k ∉ B) : g (Z k) ∈ P := by
      have mem := walk k hk
      rw [← coverP] at mem
      exact incB (image _ (mem.resolve_right n))
    have gy := carry t ⟨pos.le,by linarith⟩ off
    have outer : g (Z t) ∉ interior P := by
      intro inside
      have core : g (Z t) ∈ interior B := by
        refine interior_maximal ?_ (isOpen_interior.inter clA.isOpen_compl) ⟨inside,off'⟩
        rintro y ⟨h,n⟩
        have mem := interior_subset h
        rw [← coverP] at mem
        exact mem.resolve_left n
      rw [← move,← g.image_interior] at core
      obtain ⟨y,hy,he⟩ := core
      exact safe t ((g.injective he) ▸ interior_mono incA hy)
    obtain ⟨r,hr,l,hl,nr,e2,weak,_⟩ := boundarySide vertices full s rfl gy outer
    let j := normalForm (l-r)
    have diff (k : ℝ) : j (g (Z k)) = j (g a)+ k*j (u*d) := by
      have form : g (Z k) = g a + k • (u*d) := by
        rw [turn,turn]
        simp only [Z,Complex.real_smul]
        ring
      rw [form,map_add,map_smul,smul_eq_mul]
    have upper : j (g (Z (2*t))) ≤ j (g (Z t)) :=
      weak _ (carry _ ⟨by linarith,by linarith⟩ off2)
    have lower : j (g a) ≤ j (g (Z t)) := weak _ (incB (image _ ha))
    rw [diff,diff] at upper
    rw [diff] at lower
    exact ⟨a,va,w,hw,nw.symm,r,hr,l,hl,nr,
      (mul_eq_zero.mp (show t * j (u*d) = 0 by linarith only [upper,lower])).resolve_left pos.ne'⟩
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,np,_,⟨r,hr,rfl⟩,_,⟨w,hw,rfl⟩,nr,jd⟩ := parallel
  have lp := displacement_mem_directions vertices hp hq np
  have rp := displacement_mem_directions vertices hr hw nr
  let P₁ := displacement p q
  let Q := displacement r w
  let R := normalizedRatio (decodeRatPoint P₁) (decodeRatPoint Q)
  have sign : R = u ∨ R = -u := by
    have hray := ray_coefficient_unit P₁ Q (distinct_direction_nonzero vertices lp)
      (distinct_direction_nonzero vertices rp)
    rw [rayCoefficient_correct _ _ (distinct_direction_nonzero vertices lp)
      (distinct_direction_nonzero vertices rp)] at hray
    have ortho : normalForm u (complexRat (rayNumerator (decodeRatPoint P₁) (decodeRatPoint Q))) = 0 := by
      rw [complexRat_ray,displacement_value,displacement_value]
      rw [normalForm_apply,Complex.mul_re,Complex.mul_im] at jd
      simp only [normalForm_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      linear_combination -jd
    have hr0 : normalForm u R = 0 := by
      unfold R normalizedRatio
      rw [div_eq_inv_mul,← Complex.ofReal_inv,← Complex.real_smul,map_smul,ortho,smul_zero]
    exact parallelUnits unit hray hr0
  obtain ⟨b,hb,ratio⟩ : ∃ b ∈ distinctDirections vertices,
      u = normalizedRatio (decodeRatPoint P₁) (decodeRatPoint b) := by
    rcases sign with h|h
    · exact ⟨Q,rp,h.symm⟩
    refine ⟨_,displacement_mem_directions vertices hw hr nr.symm,?_⟩
    have back : decodeRatPoint (displacement w r) = (-(decodeRatPoint Q).1,-(decodeRatPoint Q).2) := by
      apply Prod.ext <;> simp [Q,decodeRatPoint,displacement,ratSub_correct,neg_sub]
    change normalizedRatio (decodeRatPoint P₁) (decodeRatPoint Q) = -u at h
    rw [back,reverse_displacement_changes_ratio,h,neg_neg]
  obtain ⟨a0,ha0,ea⟩ := va
  obtain ⟨b0,hb0,eb⟩ := vb
  have p0 := distinct_direction_nonzero vertices lp
  have q0 := distinct_direction_nonzero vertices hb
  let W := rayCoefficient P₁ b
  have coeff : evalCoefficient W.1 W.2 = u := (rayCoefficient_correct P₁ b p0 q0).trans ratio.symm
  refine ⟨(W.1,W.2,a0,b0),rotation_membership vertices P₁ b a0 b0 lp hb ha0 hb0,
    coeff,?_⟩
  intro z
  have eval := placeRotation_correct W.1 W.2 a0 b0 z
  dsimp only at eval
  rw [coeff] at eval
  calc
    _ = u*(planeAsComplex z-complexPoint a0)+complexPoint b0 := by
      simpa only [planeAsComplex_apply,complexPoint] using eval
    _ = g (planeAsComplex z) := by rw [ea,eb,affine]; ring

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

private theorem periodic_representative {X : Type*} (g : Equiv.Perm X) {q : ℕ}
    (hq : 0 < q) (period : g^q = 1) (x : X) (j : ℤ) :
    ∃ k : ℕ, k < q ∧ orbitPoint g x j = orbitPoint g x k ∧
      orbitPoint g x ((k:ℤ)-q) = orbitPoint g x k := by
  have pos : (0:ℤ) < q := by exact_mod_cast hq
  have hn := Int.emod_nonneg j pos.ne'
  have hl := Int.emod_lt_of_pos j pos
  refine ⟨(j%(q:ℤ)).toNat,by omega,?_,?_⟩
  · have eq := Int.emod_add_ediv_mul j (q:ℤ)
    unfold orbitPoint
    rw [Int.toNat_of_nonneg hn]
    conv_lhs => rw [← eq,zpow_add,mul_comm (j/(q:ℤ)) (q:ℤ),zpow_mul,zpow_natCast,period,one_zpow,mul_one]
  · unfold orbitPoint
    rw [zpow_sub,zpow_natCast,zpow_natCast,period,inv_one,mul_one]

theorem periodic_closed_core_is_orbit (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1) :
    closedCodePolygon d (windowRows (d,motion,q,rows)) =
      {x | ∀ j : ℤ, orbitPoint g.toEquiv x j ∈ closedCodePolygon d rows} := by
  ext x
  let P := closedCodePolygon d rows
  have one (f : Motion) :
      (∀ r ∈ (pulledBlocks d f q rows).flatten, 0 ≤ rowGap d r x) ↔
        ∀ k < q, (evalMotion d f)^[k+1] x ∈ P := by
    have flat (b : List Rows) : (∀ r ∈ b.flatten, 0 ≤ rowGap d r x) ↔
        ∀ l ∈ b, ∀ r ∈ l, 0 ≤ rowGap d r x := by
      simp only [List.mem_flatten]
      grind
    rw [flat]
    simp only [pulledBlocks,List.forall_mem_map,List.mem_range,pullbackRows,rowGap_pullback,iterateMotion_correct]
    rfl
  change (∀ r ∈ (rows ++ (pulledBlocks d (transposeInverse d motion) q rows).flatten) ++
        (pulledBlocks d motion q rows).flatten, 0 ≤ rowGap d r x) ↔ _
  simp only [List.mem_append,or_imp,forall_and,one]
  rw [agree,inverse]
  constructor
  · rintro ⟨⟨center,_⟩,front⟩ j
    obtain ⟨k,hk,h,_⟩ := periodic_representative _ hq period x j
    rw [h,orbitPoint,zpow_natCast,Equiv.Perm.coe_pow]
    cases k with
    | zero => exact center
    | succ i => exact front i (by omega)
  · intro all
    refine ⟨⟨by change x ∈ P; simpa [orbitPoint] using all 0,?_⟩,?_⟩
    · intro k _
      have h := all (-(↑(k+1:ℕ):ℤ))
      rw [orbitPoint,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow] at h
      exact h
    · intro k _
      have h := all (k+1:ℕ)
      rw [orbitPoint,zpow_natCast,Equiv.Perm.coe_pow] at h
      exact h

theorem periodic_core_invariant (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1) :
    g '' closedCodePolygon d (windowRows (d,motion,q,rows)) =
      closedCodePolygon d (windowRows (d,motion,q,rows)) := by
  rw [periodic_closed_core_is_orbit d motion hq rows g agree inverse period]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩ j
    change orbitPoint g.toEquiv (g.toEquiv x) j ∈ _
    rw [orbitPoint_forward]
    exact hx (j+1)
  · intro x hx
    refine ⟨g.symm x,?_,g.apply_symm_apply x⟩
    intro j
    change orbitPoint g.toEquiv (g.toEquiv.symm x) j ∈ _
    rw [orbitPoint_backward]
    exact hx (j-1)

theorem periodic_exterior_has_gaps (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1)
    (x : PlaneCoord) (inside : x ∈ closedCodePolygon d rows)
    (outsideCore : x ∉ closedCodePolygon d (windowRows (d,motion,q,rows))) :
    let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) x
    false ∈ readPast occ 0 q ∧ false ∈ readFuture occ 0 q := by
  rw [periodic_closed_core_is_orbit d motion hq rows g agree inverse period] at outsideCore
  obtain ⟨j,hj⟩ := not_forall.mp outsideCore
  obtain ⟨k,hk,h,back⟩ := periodic_representative _ hq period x j
  rw [h] at hj
  have hp : 0 < k := Nat.pos_of_ne_zero (by intro e; exact hj (by simpa [orbitPoint,e] using inside))
  constructor
  · refine List.mem_map.mpr ⟨q-k-1,List.mem_range.mpr (by omega),Bool.eq_false_iff.mpr ?_⟩
    rw [ne_eq,occupancy_true,show 0-((↑(q-k-1:ℕ):ℤ)+1) = k-(q:ℤ) by omega,back]
    exact hj
  · refine List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),Bool.eq_false_iff.mpr ?_⟩
    rw [ne_eq,occupancy_true,show 0+((↑(k-1:ℕ):ℤ)+1) = k by omega]
    exact hj

theorem exteriorCells_sub (input : WindowInput) :
    ∀ c ∈ periodicExteriorCells input, c ∈ windowCells input := by
  intro c hc
  obtain ⟨m,hm,_,selected⟩ := (mem_periodicExteriorCells input c).mp hc
  exact List.mem_filterMap.mpr ⟨m,hm,selected⟩

theorem all_bits_iff_generic_core (input : WindowInput) (m : List Bool) (z : PlaneCoord)
    (hm : m ∈ masks (windowRows input).length)
    (hz : z ∈ openRegion input.1 (signedRows (windowRows input) m)) :
    m.all id = true ↔ z ∈ closedCodePolygon input.1 (windowRows input) := by
  rw [exact_mask_of_signedRegion input.1 _ m z (mem_masks.mp hm) hz]
  simp only [List.all_map, Function.comp_apply, id_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h r hr => (h r hr).le, fun h r hr => ?_⟩
  exact lt_of_le_of_ne (h r hr) ((mem_windowGeneric input z).mp (cell_is_generic input m z hz) r hr).symm

theorem exteriorCell_avoids_core (input : WindowInput) (c : WindowCell)
    (hc : c ∈ periodicExteriorCells input) :
    Disjoint (closure (openRegion input.1 c.1))
      (interior (closedCodePolygon input.1 (windowRows input))) := by
  obtain ⟨m,hm,bits,selected⟩ := (mem_periodicExteriorCells input c).mp hc
  have built : (bif blockOccupied input.2.2.2.length 0 m &&
        check (model input.1) (signedRows (windowRows input) m) then
      some (signedRows (windowRows input) m,
        windowVerdict (maskWindow input.2.2.2.length input.2.2.1 m).1
          (maskWindow input.2.2.2.length input.2.2.1 m).2)
      else none) = some c := selected
  have rowEq : c.1 = signedRows (windowRows input) m := by
    cases b : blockOccupied input.2.2.2.length 0 m && check (model input.1) (signedRows (windowRows input) m)
    · simp only [b,Bool.cond_false,reduceCtorEq] at built
    · exact congrArg Prod.fst (Option.some.inj (by simpa only [b,Bool.cond_true] using built)).symm
  apply Disjoint.closure_left _ isOpen_interior
  exact Set.disjoint_left.mpr fun z hz hCore =>
    Bool.false_ne_true (bits.symm.trans
      ((all_bits_iff_generic_core input m z hm (rowEq ▸ hz)).mpr (interior_subset hCore)))

theorem generic_window_mask (d : ℕ) (motion : Motion) (q : ℕ) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (z : PlaneCoord) (hP : z ∈ closedCodePolygon d rows)
    (hGeneric : z ∈ windowGeneric (d,motion,q,rows)) :
    ∃ m ∈ masks (windowRows (d,motion,q,rows)).length,
      z ∈ openRegion d (signedRows (windowRows (d,motion,q,rows)) m) ∧
      maybeCell (d,motion,q,rows) m = some
        (signedRows (windowRows (d,motion,q,rows)) m, windowVerdict
        (readPast (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q)
        (readFuture (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q)) := by
  let input : WindowInput := (d,motion,q,rows)
  have free := (mem_windowGeneric input z).mp hGeneric
  obtain ⟨m,hm,hz⟩ := generic_point_has_cell d (windowRows input) z
    (fun j => free _ (List.getElem_mem j.isLt))
  have sem := window_trace_correct d motion g agree inverse q rows m z hm hz
  let s := signedRows (windowRows input) m
  have possible : check (model d) (signedRows (windowRows (d,motion,q,rows)) m) = true :=
    (feasible_iff_openRegion_nonempty _ _ (signedRows_are_strict _ _)).mpr ⟨z,hz⟩
  refine ⟨m,hm,hz,?_⟩
  unfold maybeCell
  dsimp only
  rw [sem.2]
  rw [sem.1.mpr hP,possible]
  rfl

theorem periodic_exterior_has_exact_mask (d : ℕ) (motion : Motion) (q : ℕ) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (z : PlaneCoord) (hP : z ∈ closedCodePolygon d rows)
    (hGeneric : z ∈ windowGeneric (d,motion,q,rows))
    (hOutside : z ∉ closedCodePolygon d (windowRows (d,motion,q,rows))) :
    ∃ c ∈ periodicExteriorCells (d,motion,q,rows), z ∈ openRegion d c.1 ∧
      (c.2.1,c.2.2) = windowVerdict
        (readPast (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q)
        (readFuture (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q) := by
  obtain ⟨m,hm,hz,hcell⟩ := generic_window_mask d motion q rows g agree inverse z hP hGeneric
  have notAll := Bool.eq_false_iff.mpr fun h =>
    hOutside ((all_bits_iff_generic_core (d,motion,q,rows) m z hm hz).mp h)
  exact ⟨_,(mem_periodicExteriorCells _ _).mpr ⟨m,hm,notAll,hcell⟩,hz,rfl⟩

theorem window_has_exact_mask (d : ℕ) (motion : Motion) (q : ℕ) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (z : PlaneCoord) (hP : z ∈ closedCodePolygon d rows)
    (hGeneric : z ∈ windowGeneric (d,motion,q,rows)) :
    ∃ c ∈ windowCells (d,motion,q,rows), z ∈ openRegion d c.1 ∧
      (c.2.1,c.2.2) = windowVerdict
        (readPast (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q)
        (readFuture (orbitOccupancy g.toEquiv (closedCodePolygon d rows) z) 0 q) := by
  obtain ⟨m,hm,hz,hcell⟩ := generic_window_mask d motion q rows g agree inverse z hP hGeneric
  exact ⟨_,List.mem_filterMap.mpr ⟨m,hm,hcell⟩,hz,rfl⟩

noncomputable def exteriorRows (input : WindowInput) (color : Bool) : List Rows :=
  colorCells (periodicExteriorCells input) color

noncomputable def openExteriorColor (input : WindowInput) (color : Bool) : Set PlaneCoord :=
  coloredRegion input.1 (periodicExteriorCells input) color

theorem cell_region_membership (d : ℕ) (cells : List WindowCell) (b : Bool) (z : PlaneCoord) :
    z ∈ (⋃ i : Fin (colorCells cells b).length, openRegion d (colorCells cells b)[i]) ↔
      ∃ c ∈ cells, z ∈ openRegion d c.1 ∧ c.2.2 = b := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨c,hc,eq,hb⟩ := (colorCells_membership _ _ _).mp (List.getElem_mem i.isLt)
    exact ⟨c,hc,eq.symm ▸ hi,hb⟩
  · rintro ⟨c,hc,hz,hb⟩
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((colorCells_membership _ _ _).mpr ⟨c,hc,rfl,hb⟩)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,eq.symm ▸ hz⟩

theorem exteriorRows_membership (input : WindowInput) (b : Bool) (r : Rows) :
    r ∈ exteriorRows input b ↔ ∃ c ∈ periodicExteriorCells input, c.1 = r ∧ c.2.2 = b :=
  colorCells_membership _ _ _

theorem exterior_color_membership (input : WindowInput) (b : Bool) (z : PlaneCoord) :
    z ∈ openExteriorColor input b ↔
      ∃ c ∈ periodicExteriorCells input, z ∈ openRegion input.1 c.1 ∧ c.2.2 = b :=
  cell_region_membership _ _ _ _

private theorem mem_openColor_exists (input : WindowInput) (b : Bool) (x : PlaneCoord) :
    x ∈ openColor input b ↔
      ∃ c ∈ windowCells input, x ∈ openRegion input.1 c.1 ∧ c.2.2 = b :=
  cell_region_membership _ _ _ _

theorem exteriorColor_open (input : WindowInput) (color : Bool) :
    IsOpen (openExteriorColor input color) := isOpen_iUnion fun _ => strict_cell_open _

theorem exterior_colors_disjoint (input : WindowInput) :
    Disjoint (openExteriorColor input false) (openExteriorColor input true) := by
  have mono (b : Bool) : openExteriorColor input b ⊆ openColor input b := by
    intro x hx
    obtain ⟨c,hc,pt,hb⟩ := (exterior_color_membership input b x).mp hx
    have inAll := exteriorCells_sub input c hc
    have mem : c.1 ∈ colorCells (windowCells input) b := List.mem_filterMap.mpr ⟨c,inAll,by simp [hb]⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,eq.symm ▸ pt⟩
  exact (openColors_disjoint input).mono (mono false) (mono true)

theorem exteriorRow_nonempty (input : WindowInput) (color : Bool)
    (i : Fin (exteriorRows input color).length) :
    (openRegion input.1 (exteriorRows input color)[i]).Nonempty := by
  obtain ⟨c,hc,eq,_⟩ := (exteriorRows_membership input color _).mp (List.getElem_mem i.isLt)
  obtain ⟨_,_,_,hne,_⟩ := windowCells_have_mask input c (exteriorCells_sub input c hc)
  rwa [eq] at hne

theorem core_exterior_graph_correct (input : WindowInput) (color : Bool)
    (feasible : periodicCoreFeasible input = true) :
    connectedRegions input.1 (strictCoreRows input :: exteriorRows input color) = true ↔
      IsConnected (closedCodePolygon input.1 (windowRows input) ∪ closure (openExteriorColor input color)) := by
  let core := strictCoreRows input
  let exterior := exteriorRows input color
  have strict : ∀ r ∈ core, r.2.2.2 = true := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have coreNonempty : (openRegion input.1 core).Nonempty :=
    (feasible_iff_openRegion_nonempty _ _ strict).mp feasible
  have totalNonempty (i : Fin ((core :: exterior).length)) :
      (openRegion input.1 (core :: exterior)[i]).Nonempty := by
    cases i using Fin.cases with
    | zero => exact coreNonempty
    | succ i => exact exteriorRow_nonempty input color i
  have cover :
      (⋃ i : Fin (core::exterior).length, openRegion input.1 (core::exterior)[i]) =
        openRegion input.1 core ∪ openExteriorColor input color := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨0,h⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨i.succ,hi⟩
  have coreClosure : closure (openRegion input.1 core) =
      closedCodePolygon input.1 (windowRows input) := by
    have nonemptyRows : (openRegion input.1 (windowRows input)).Nonempty := by
      rw [← strictCoreRows_open input]
      exact coreNonempty
    rw [strictCoreRows_open,closedCode_as_weakCell]
    exact closure_strictCell _ nonemptyRows
  have graph := connectedRegions_correct input.1 (core :: exterior) totalNonempty
  rwa [cover,closure_union,coreClosure] at graph

abbrev Plane := PlaneCoord

private theorem windowCell_has_valid_bits (input : WindowInput) (c : WindowCell)
    (member : c ∈ windowCells input) :
    ∃ m ∈ masks (windowRows input).length,
      blockOccupied input.2.2.2.length 0 m = true ∧
      c.1 = signedRows (windowRows input) m ∧
      let w := maskWindow input.2.2.2.length input.2.2.1 m
      (c.2.1,c.2.2) = windowVerdict w.1 w.2 := by
  obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp member
  obtain ⟨occupied,_,eq,verdict⟩ := accepted_cell_data input m c hc
  exact ⟨m,hm,occupied,eq,verdict⟩

private theorem exterior_open_point_outside (input : WindowInput) (c : WindowCell)
    (hc : c ∈ periodicExteriorCells input) {x : Plane} (hx : x ∈ openRegion input.1 c.1) :
    x ∉ closedCodePolygon input.1 (windowRows input) := by
  obtain ⟨m,hm,notFull,selected⟩ := (mem_periodicExteriorCells input c).mp hc
  have source := (accepted_cell_data input m c selected).2.2.1
  intro h
  exact Bool.false_ne_true (notFull.symm.trans
    ((all_bits_iff_generic_core input m x hm (source ▸ hx)).mpr h))

private theorem windowCell_color_correct (d : ℕ) (motion : Motion) (n : ℕ) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) {A B : Set Plane}
    (closedA : IsClosed A) (closedB : IsClosed B) (cover : A ∪ B = closedCodePolygon d rows)
    (transport : g '' A = B) (c : WindowCell) (hc : c ∈ windowCells (d,motion,n,rows))
    {x : Plane} (hx : x ∈ openRegion d c.1)
    (gaps : x ∈ closedCodePolygon d rows →
      let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) x
      false ∈ readPast occ 0 n ∧ false ∈ readFuture occ 0 n)
    (unambiguous : ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → orbitPoint g.toEquiv x j ∉ A ∩ B) :
    c.2.1 = true ∧ (x ∈ interior A ↔ c.2.2 = true) ∧ (x ∈ interior B ↔ c.2.2 = false) := by
  obtain ⟨mask,hmask,cnt,source,v⟩ := windowCell_has_valid_bits (d,motion,n,rows) c hc
  have sem (z : Plane) (hz : z ∈ openRegion d c.1) :=
    window_trace_correct d motion g agree inverse n rows mask z hmask (source ▸ hz)
  have inside := interior_maximal (fun z hz => (sem z hz).1.mp cnt) (strict_cell_open _) hx
  obtain ⟨past,future⟩ := gaps (interior_subset inside)
  have correct := unambiguous_orbit_computes_color g x n cover transport closedA closedB
    inside past future unambiguous
  dsimp only at v
  rw [(sem x hx).2] at v
  have first := congrArg Prod.fst v
  have second := congrArg Prod.snd v
  change c.2.1 = _ at first
  change c.2.2 = _ at second
  rw [first,second]
  exact correct

private theorem window_color_geometry (d : ℕ) (motion : Motion) (n : ℕ) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (nonzero : ∀ r ∈ windowRows (d,motion,n,rows), (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (C : Set Plane) (closedC : IsClosed C) (coreP : C ⊆ closedCodePolygon d rows)
    (invariant : g '' C = C) (cells : List WindowCell)
    (sub : ∀ c ∈ cells, c ∈ windowCells (d,motion,n,rows))
    (outside : ∀ c ∈ cells, ∀ x ∈ openRegion d c.1, x ∉ C)
    (fits : ∀ x ∈ closedCodePolygon d rows ∩ windowGeneric (d,motion,n,rows), x ∉ C →
      ∃ c ∈ cells, x ∈ openRegion d c.1 ∧ (c.2.1,c.2.2) = windowVerdict
        (readPast (orbitOccupancy g.toEquiv (closedCodePolygon d rows) x) 0 n)
        (readFuture (orbitOccupancy g.toEquiv (closedCodePolygon d rows) x) 0 n))
    (gaps : ∀ x ∈ closedCodePolygon d rows ∩ windowGeneric (d,motion,n,rows), x ∉ C →
      let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) x
      false ∈ readPast occ 0 n ∧ false ∈ readFuture occ 0 n)
    (valid : cells.all (fun c => c.2.1) = true) :
    let U := coloredRegion d cells true
    let V := coloredRegion d cells false
    closure U ∪ closure V ∪ C = closedCodePolygon d rows ∧ g '' closure U = closure V := by
  let input : WindowInput := (d,motion,n,rows)
  let P := closedCodePolygon d rows
  let G := windowGeneric input
  let U := coloredRegion d cells true
  let V := coloredRegion d cells false
  have denseG : Dense G := windowGeneric_dense input nonzero
  have mem (b : Bool) (x : Plane) : x ∈ coloredRegion d cells b ↔
      ∃ c ∈ cells, x ∈ openRegion d c.1 ∧ c.2.2 = b := cell_region_membership _ _ _ _
  have mono (b : Bool) : coloredRegion d cells b ⊆ openColor input b := by
    intro x hx
    obtain ⟨c,hc,pt,hb⟩ := (mem b x).mp hx
    exact (mem_openColor_exists input b x).mpr ⟨c,sub c hc,pt,hb⟩
  have disjoint : Disjoint V U := (openColors_disjoint input).mono (mono false) (mono true)
  have fromColor (b : Bool) (x : Plane) (hx : x ∈ coloredRegion d cells b) : x ∈ P ∧ x ∉ C := by
    obtain ⟨c,hc,inside,_⟩ := (mem b x).mp hx
    obtain ⟨m,hm,occupied,source,_⟩ := windowCell_has_valid_bits input c (sub c hc)
    exact ⟨(window_trace_correct d motion g agree inverse n rows m x hm (source ▸ inside)).1.mp occupied,
      outside c hc x inside⟩
  have lower : P ∩ G ⊆ U ∪ V ∪ C := by
    intro x hx
    by_cases inC : x ∈ C
    · exact Or.inr inC
    obtain ⟨c,hc,pt,_⟩ := fits x hx inC
    cases b : c.2.2
    · exact Or.inl (Or.inr ((mem false x).mpr ⟨c,hc,pt,b⟩))
    · exact Or.inl (Or.inl ((mem true x).mpr ⟨c,hc,pt,b⟩))
  have closedP : IsClosed P := by
    change IsClosed (closedCodePolygon d rows)
    rw [← regular]
    exact isClosed_closure
  have cover : closure U ∪ closure V ∪ C = P := by
    apply Subset.antisymm
    · exact union_subset (union_subset
        (closure_minimal (fun x h => (fromColor true x h).1) closedP)
        (closure_minimal (fun x h => (fromColor false x h).1) closedP)) coreP
    · have below := closure_mono (inter_subset_inter_left G (s := interior P) (t := P) interior_subset |>.trans lower)
      rwa [closure_open_inter_dense isOpen_interior denseG,regular,closure_union,closure_union,closedC.closure_eq] at below
  refine ⟨cover,?_⟩
  have stable (x : Plane) (hx : x ∉ C) : g x ∉ C ∧ g.symm x ∉ C := by
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := (invariant.symm ▸ h : g x ∈ g '' C)
      exact hx (g.injective eq ▸ hy)
    · intro h
      exact hx (invariant ▸ (show x ∈ g '' C from ⟨g.symm x,h,g.apply_symm_apply x⟩))
  apply forced_exterior_transport g (isOpen_iUnion fun _ => strict_cell_open _)
    (isOpen_iUnion fun _ => strict_cell_open _) (windowGeneric_open input) denseG
    (fun x => x ∉ C) stable (fromColor true) (fromColor false)
  intro x hx hC
  let occ := orbitOccupancy g.toEquiv P x
  have filled : occ 0 = true := (occupancy_true _ _ _ _).mpr (by simpa [orbitPoint] using hx.1)
  obtain ⟨past,future⟩ := gaps x hx hC
  obtain ⟨run,_,_⟩ := run_of_window_gaps occ 0 n filled past future
  obtain ⟨c,hc,pt,verdict⟩ := fits x hx hC
  have top := congrArg Prod.fst verdict
  have color := congrArg Prod.snd verdict
  have even := (window_matches_run run past future).1.mp (top ▸ List.all_eq_true.mp valid c hc)
  have cEven : c.2.2 = true ↔ (0-run.left)%2=0 := by
    rw [color]
    exact (window_matches_run run past future).2
  have cOdd : c.2.2 = false ↔ (0-run.left)%2=1 := by
    simp only [Bool.eq_false_iff,ne_eq,cEven]
    omega
  refine ⟨run,even,?_,?_⟩
  · rw [← cEven]
    by_cases b : c.2.2 = true
    · exact iff_of_true ((mem true x).mpr ⟨c,hc,pt,b⟩) b
    · have h := (mem false x).mpr ⟨c,hc,pt,Bool.eq_false_iff.mpr b⟩
      exact iff_of_false (Set.disjoint_left.mp disjoint h) b
  · rw [← cOdd]
    by_cases b : c.2.2 = false
    · exact iff_of_true ((mem false x).mpr ⟨c,hc,pt,b⟩) b
    · have eq : c.2.2 = true := by cases h : c.2.2 <;> simp_all
      have h := (mem true x).mpr ⟨c,hc,pt,eq⟩
      exact iff_of_false (fun h' => Set.disjoint_left.mp disjoint h' h) b

theorem windowDecision_gives_partition (d : ℕ) (motion : Motion) (n : ℕ) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (nonzero : ∀ r ∈ windowRows (d,motion,n,rows), (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (gaps : ∀ z ∈ closedCodePolygon d rows ∩ windowGeneric (d,motion,n,rows),
      let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) z
      false ∈ readPast occ 0 n ∧ false ∈ readFuture occ 0 n)
    (yes : windowDecision (d,motion,n,rows) = true) :
    RegularSplit g (closedCodePolygon d rows) := by
  let input : WindowInput := (d,motion,n,rows)
  have flags : (windowCells input).all (fun c => c.2.1) = true ∧
      connectedRegions d (colorCells (windowCells input) false) = true ∧
      connectedRegions d (colorCells (windowCells input) true) = true := by
    simpa only [windowDecision,Bool.and_eq_true,and_assoc] using yes
  have graph := windowDecision_connected input yes
  obtain ⟨cover,transport⟩ := window_color_geometry d motion n rows g agree inverse nonzero regular
    ∅ isClosed_empty (empty_subset _) (image_empty _) (windowCells input) (fun _ h => h)
    (fun _ _ _ _ h => h) (fun x hx _ => window_has_exact_mask d motion n rows g agree inverse x hx.1 hx.2)
    (fun x hx _ => gaps x hx) flags.1
  have cover' : closure (openColor input true ∪ openColor input false) = closedCodePolygon d rows := by
    rw [closure_union]
    simpa only [union_empty,openColor] using cover
  exact closed_color_partition g (openColor_open input true) (openColor_open input false)
    (openColors_disjoint input).symm cover'
    (closure_nonempty_iff.mp graph.2.nonempty) graph.2 graph.1 transport

theorem periodic_exterior_colors_correct (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (nonzero : ∀ r ∈ windowRows (d,motion,q,rows), (rowConstraint d r).1 ≠ 0)
    (valid : (periodicExteriorCells (d,motion,q,rows)).all (fun c => c.2.1) = true) :
    let input : WindowInput := (d,motion,q,rows)
    let U := openExteriorColor input true
    let V := openExteriorColor input false
    let C := closedCodePolygon d (windowRows input)
    closure U ∪ closure V ∪ C = closedCodePolygon d rows ∧ g '' closure U = closure V := by
  let input : WindowInput := (d,motion,q,rows)
  let C := closedCodePolygon d (windowRows input)
  have closed : IsClosed C := by
    change IsClosed (closedCodePolygon d (windowRows input))
    rw [closedCode_as_weakCell]
    exact weakCell_closed _
  have coreP : C ⊆ closedCodePolygon d rows := by
    intro z hz
    change z ∈ closedCodePolygon d (windowRows (d,motion,q,rows)) at hz
    rw [periodic_closed_core_is_orbit d motion hq rows g agree inverse period] at hz
    simpa [orbitPoint] using hz 0
  exact window_color_geometry d motion q rows g agree inverse nonzero regular C closed coreP
    (periodic_core_invariant d motion hq rows g agree inverse period) (periodicExteriorCells input)
    (exteriorCells_sub input) (fun c hc _ hx => exterior_open_point_outside input c hc hx)
    (fun x hx out => periodic_exterior_has_exact_mask d motion q rows g agree inverse x hx.1 hx.2 out)
    (fun x hx out => periodic_exterior_has_gaps d motion hq rows g agree inverse period x hx.1 out) valid

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase

theorem nonempty_periodic_core_forces_even (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q)
    (rows : Rows) (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (period : g.toEquiv^q = 1) (rowsNonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (corePresent : periodicCoreFeasible (d,motion,q,rows) = true)
    {A B : Set (PlaneCoord)} (closedA : IsClosed A) (closedB : IsClosed B)
    (cover : A ∪ B = closedCodePolygon d rows) (disjoint : Disjoint (interior A) (interior B))
    (transport : g '' A = B) : q%2=0 := by
  let input : WindowInput := (d,motion,q,rows)
  have gOnto := agree.symm ▸ g.surjective
  have invOnto := inverse.symm ▸ g.symm.surjective
  have nz := nonzero_windowRows d motion q rows gOnto invOnto rowsNonzero
  let C := closedCodePolygon d (windowRows input)
  have full : (interior C).Nonempty := (periodicCoreFeasible_iff_interior input nz).mp corePresent
  have dense := dense_window_unambiguous g closedA closedB disjoint q
  obtain ⟨x,inside,clear⟩ := dense.inter_open_nonempty (interior C) isOpen_interior full
  have all : ∀ j : ℤ, orbitPoint g.toEquiv x j ∈ closedCodePolygon d rows := by
    have inC : x ∈ closedCodePolygon d (windowRows (d,motion,q,rows)) := interior_subset inside
    rwa [periodic_closed_core_is_orbit d motion hq rows g agree inverse period] at inC
  let path (j : ℕ) := orbitPoint g.toEquiv x (j:ℤ)
  have closes : path q = path 0 := by
    unfold path orbitPoint
    rw [zpow_natCast,zpow_natCast,period,pow_zero]
  apply occupied_cycle_even g.toEquiv transport path hq closes
  · intro k _
    simpa only [path,Nat.cast_add,Nat.cast_one] using orbitPoint_step g.toEquiv x (k:ℤ)
  · intro k hk
    exact clear (k+1:ℕ) (by omega) (by omega)
  · intro k _
    rw [cover]
    exact all (k+1:ℕ)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

theorem periodic_core_tests_necessary (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1)
    (nonzero : ∀ r ∈ windowRows (d,motion,q,rows), (rowConstraint d r).1 ≠ 0)
    (feasible : periodicCoreFeasible (d,motion,q,rows) = true)
    {A B : Set Plane} (connectedA : IsConnected A) (connectedB : IsConnected B)
    (regularA : closure (interior A) = A) (regularB : closure (interior B) = B)
    (cover : A ∪ B = closedCodePolygon d rows)
    (interiors : Disjoint (interior A) (interior B)) (transport : g '' A = B) :
    let input : WindowInput := (d,motion,q,rows)
    (periodicExteriorCells input).all (fun c => c.2.1) = true ∧
    connectedRegions d (strictCoreRows input :: exteriorRows input true) = true ∧
    connectedRegions d (strictCoreRows input :: exteriorRows input false) = true := by
  let input : WindowInput := (d,motion,q,rows)
  let P := closedCodePolygon d rows
  let C := closedCodePolygon d (windowRows input)
  let G := windowGeneric input
  let D := G ∩ {x | ∀ j : ℤ, -(q:ℤ) ≤ j → j ≤ q → orbitPoint g.toEquiv x j ∉ A∩B}
  have closedA : IsClosed A := regularA ▸ isClosed_closure
  have closedB : IsClosed B := regularB ▸ isClosed_closure
  have denseD : Dense D := (windowGeneric_dense input nonzero).inter_of_isOpen_left
    (dense_window_unambiguous g closedA closedB interiors q) (windowGeneric_open input)
  have onCell (c : WindowCell) (hc : c ∈ periodicExteriorCells input)
      (x : Plane) (hx : x ∈ openRegion d c.1) (unambiguous : x ∈ D) :
      c.2.1 = true ∧ (x ∈ interior A ↔ c.2.2 = true) ∧ (x ∈ interior B ↔ c.2.2 = false) := by
    exact windowCell_color_correct d motion q rows g agree inverse closedA closedB cover transport c
      (exteriorCells_sub input c hc) hx
      (fun inside => periodic_exterior_has_gaps d motion hq rows g agree inverse period x inside
        (exterior_open_point_outside input c hc hx)) unambiguous.2
  have valid : (periodicExteriorCells input).all (fun c => c.2.1) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨_,_,_,nonempty,_⟩ := windowCells_have_mask input c (exteriorCells_sub input c hc)
    obtain ⟨x,hx,unambiguous⟩ := denseD.inter_open_nonempty _ (strict_cell_open _) nonempty
    exact (onCell c hc x hx unambiguous).1
  have closedC : IsClosed C := by
    change IsClosed (closedCodePolygon d (windowRows input))
    rw [closedCode_as_weakCell]
    exact weakCell_closed _
  have fullC : (interior C).Nonempty := (periodicCoreFeasible_iff_interior input nonzero).mp feasible
  have insideC : C ⊆ P := by
    intro x hx
    change x ∈ closedCodePolygon d (windowRows (d,motion,q,rows)) at hx
    rw [periodic_closed_core_is_orbit d motion hq rows g agree inverse period] at hx
    simpa [orbitPoint] using hx 0
  have convexC : Convex ℝ C := by
    change Convex ℝ (closedCodePolygon d (windowRows input))
    rw [closedCode_as_weakCell]
    exact weakCell_convex _
  have connectedC := convexC.isConnected (fullC.mono interior_subset)
  obtain ⟨contactA,contactB⟩ := invariant_core_touches_both g (fullC.mono interior_subset) insideC
    (periodic_core_invariant d motion hq rows g agree inverse period) cover transport
  have enlarged (b : Bool) (F : Set Plane) (regularF : closure (interior F) = F)
      (contained : F ⊆ P)
      (correct : ∀ c ∈ periodicExteriorCells input, ∀ x ∈ openRegion d c.1, x ∈ D →
        (x ∈ interior F ↔ c.2.2 = b)) :
      C ∪ closure (openExteriorColor input b) = C ∪ F := by
    apply recover_color_with_core denseD (exteriorColor_open input b) regularF closedC
    intro x hx outside
    rw [exterior_color_membership]
    constructor
    · rintro ⟨c,hc,point,eq⟩
      exact (correct c hc x point hx).mpr eq
    · intro hint
      obtain ⟨c,hc,point,_⟩ := periodic_exterior_has_exact_mask d motion q rows g agree inverse x
        (contained (interior_subset hint)) hx.1 outside
      exact ⟨c,hc,point,(correct c hc x point hx).mp hint⟩
  have asub : A ⊆ P := by
    intro x hx
    change x ∈ closedCodePolygon d rows
    rw [← cover]
    exact Or.inl hx
  have bsub : B ⊆ P := by
    intro x hx
    change x ∈ closedCodePolygon d rows
    rw [← cover]
    exact Or.inr hx
  have colorsA := enlarged true A regularA asub (fun c hc x hx hd => (onCell c hc x hx hd).2.1)
  have colorsB := enlarged false B regularB bsub (fun c hc x hx hd => (onCell c hc x hx hd).2.2)
  refine ⟨valid,(core_exterior_graph_correct input true feasible).mpr ?_,
    (core_exterior_graph_correct input false feasible).mpr ?_⟩
  · rw [colorsA]
    exact connectedC.union contactA connectedA
  · rw [colorsB]
    exact connectedC.union contactB connectedB

end Polygon.CodedMotion

namespace Polygon

open Set PolygonBase
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem core_polynomial_partition {I : Type*} [Fintype I]
    (f : I → E →L[ℝ] ℝ) (nonzero : ∀ i, f i ≠ 0)
    (g : E ≃ₜ E) (flip : ∀ z, linearProduct f (g z) = -linearProduct f z)
    {C D : Set E} (convexC : Convex ℝ C) (center : (0:E) ∈ interior C)
    (regularC : closure (interior C) = C)
    (preserve : g '' interior C = interior C)
    (contacts : ∀ d ∈ D, d ∈ C ∧ ∃ i, f i d = 0 ∧ ∀ j ≠ i, f j d ≠ 0) :
    ∃ A B : Set E, IsConnected A ∧ IsConnected B ∧
      (interior A).Nonempty ∧ (interior B).Nonempty ∧
      closure (interior A) = A ∧ closure (interior B) = B ∧
      A ∪ B = C ∧ Disjoint (interior A) (interior B) ∧ g '' A = B ∧ D ⊆ A ∩ B := by
  classical
  let U := interior C ∩ {z | 0 < linearProduct f z}
  let V := interior C ∩ {z | linearProduct f z < 0}
  let G : Set E := {z | ∀ i, f i z ≠ 0}
  have denseG : Dense G := by
    let rows : List (LinearConstraint E) := Finset.univ.toList.map fun i => (f i, 0)
    have nz : ∀ r ∈ rows, r.1 ≠ 0 := by
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact nonzero i
    have eq : awayFromLines rows = G := by
      ext z
      simp [awayFromLines, G, rows]
    rw [← eq]
    exact dense_awayFromLines rows nz
  have good : interior C ∩ G ⊆ U ∪ V := by
    rintro z ⟨hzC,hzG⟩
    have nz : linearProduct f z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hzG i
    rcases lt_or_gt_of_ne nz with low | high
    · exact Or.inr ⟨hzC,low⟩
    · exact Or.inl ⟨hzC,high⟩
  have continuously : Continuous (linearProduct f) :=
    continuous_finsetProd _ fun i _ => (f i).continuous
  have openU : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const continuously)
  have openV : IsOpen V := isOpen_interior.inter (isOpen_lt continuously continuous_const)
  have eq : g '' U = V := by
    ext y
    constructor
    · rintro ⟨z,⟨hzC,hzP⟩,rfl⟩
      have hp : 0 < linearProduct f z := hzP
      exact ⟨preserve ▸ mem_image_of_mem g hzC, by change linearProduct f (g z) < 0; rw [flip]; linarith⟩
    · rintro ⟨hyC,hyP⟩
      obtain ⟨z,hzC,rfl⟩ := (preserve.symm ▸ hyC : y ∈ g '' interior C)
      have hp : linearProduct f (g z) < 0 := hyP
      rw [flip] at hp
      exact ⟨z,⟨hzC,by change 0 < linearProduct f z; linarith⟩,rfl⟩
  have hasU : U.Nonempty := by
    obtain ⟨z,hz,hzG⟩ := closure_nonempty_iff.mp
      ⟨0, denseG.open_subset_closure_inter isOpen_interior center⟩
    rcases good ⟨hz,hzG⟩ with pos | neg
    · exact ⟨z,pos⟩
    · exact ((eq.symm ▸ (show V.Nonempty from ⟨z,neg⟩)) : (g '' U).Nonempty).of_image
  have hasV := eq ▸ hasU.image g
  have cover : closure (U ∪ V) = C := by
    apply Subset.antisymm
    · apply closure_minimal _ (regularC ▸ isClosed_closure)
      rintro z (⟨hz,_⟩|⟨hz,_⟩) <;> exact interior_subset hz
    · have := closure_mono good
      rwa [closure_open_inter_dense isOpen_interior denseG, regularC] at this
  have connectedU := positive_sector_connected f convexC center hasU
  have closureEq : g '' closure U = closure V := by rw [g.image_closure, eq]
  have disjoint : Disjoint U V := Set.disjoint_left.mpr fun z hU hV =>
    lt_asymm (show 0 < linearProduct f z from hU.2) (show linearProduct f z < 0 from hV.2)
  refine ⟨closure U,closure V,connectedU,closureEq ▸ connectedU.image g g.continuous.continuousOn,?_,?_ ,
    regular_closed_from_open openU,regular_closed_from_open openV,?_,
    disjoint_closed_color_interiors openV disjoint,closureEq,?_⟩
  · exact hasU.mono (interior_maximal subset_closure openU)
  · exact hasV.mono (interior_maximal subset_closure openV)
  · simpa only [closure_union] using cover
  · intro d hd
    obtain ⟨hdC,i,zeroF,others⟩ := contacts d hd
    obtain ⟨v,hv⟩ : ∃ v, f i v ≠ 0 := by
      by_contra! zero
      exact nonzero i (ContinuousLinearMap.ext zero)
    have onto : Function.Surjective (f i) := by
      intro y
      refine ⟨(y/f i v) • v, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    have openF : IsOpenMap (f i) :=
      (f i).toLinearMap.isOpenMap_of_finiteDimensional onto
    exact core_boundary_contact f i openF convexC center hdC zeroF others

end Polygon

namespace Polygon

open Complex Set PolygonBase
open scoped BigOperators

private noncomputable def normalizeContact (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)])⟩

private theorem scaledContact (z : ℂ) (nz : z ≠ 0) :
    z = ‖z‖ • (normalizeContact z nz : ℂ) := by
  change z = ‖z‖ • (z / (‖z‖ : ℂ))
  rw [Complex.real_smul]
  field_simp [norm_ne_zero_iff.mpr nz]

private theorem unitParallel (r s : Circle) (h : normalForm (r:ℂ) (s:ℂ) = 0) :
    s = r ∨ s = -r := by
  rcases parallelUnits (Circle.norm_coe _) (Circle.norm_coe _) h with h|h
  · exact Or.inl (Circle.ext h)
  · exact Or.inr (Circle.ext (by simpa only [Circle.coe_neg] using h))

private theorem orbitDirection (u r : Circle) (j : ℕ) (z : ℂ) (nz : z ≠ 0) :
    normalForm (r:ℂ) ((u:ℂ)^j*z) = 0 ↔
      normalizeContact z nz = (u⁻¹)^j*r ∨ normalizeContact z nz = -((u⁻¹)^j*r) := by
  let d := normalizeContact z nz
  have mulScale : (u:ℂ)^j*z = ‖z‖ • ((u^j*d : Circle):ℂ) := by
    calc
      (u:ℂ)^j*z = (u:ℂ)^j*(‖z‖ • (d:ℂ)) := congrArg _ (scaledContact z nz)
      _ = _ := by simp only [Circle.coe_mul,Circle.coe_pow,Complex.real_smul]; ring
  have zeroScale : normalForm (r:ℂ) ((u:ℂ)^j*z) = 0 ↔
      normalForm (r:ℂ) ((u^j*d : Circle):ℂ) = 0 := by
    rw [mulScale,map_smul,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (norm_ne_zero_iff.mpr nz)
  have invStep (s : Circle) (ht : u^j*d = s) : d = (u⁻¹)^j*s := by
    rw [← ht,inv_pow,← mul_assoc,inv_mul_cancel,one_mul]
  constructor
  · intro h
    rcases unitParallel r _ (zeroScale.mp h) with h | h
    · exact Or.inl (invStep _ h)
    · exact Or.inr (by simpa only [mul_neg] using invStep _ h)
  · intro h
    apply zeroScale.mpr
    have unit_mul : u^j*(u⁻¹)^j = 1 := by rw [inv_pow,mul_inv_cancel]
    rcases h with h | h
    · change d = _ at h
      rw [h,← mul_assoc,unit_mul,one_mul,normalForm_apply]
      ring
    · change d = _ at h
      rw [h,mul_neg,← mul_assoc,unit_mul,one_mul,Circle.coe_neg,map_neg,normalForm_apply]
      ring

theorem finite_rotation_core_partition (u : Circle) (m : ℕ) (hm : 0 < m)
    (order : orderOf u = 2*m) (g : ℂ ≃ₜ ℂ) (agree : ∀ x, g x = (u:ℂ)*x)
    {C : Set ℂ} (convexC : Convex ℝ C) (center : (0:ℂ) ∈ interior C)
    (regularC : closure (interior C) = C) (preserve : g '' interior C = interior C)
    (contacts : Finset ℂ) (inside : ∀ x ∈ contacts, x ∈ C) (nonnull : ∀ x ∈ contacts, x ≠ 0) :
    ∃ A B : Set ℂ, IsConnected A ∧ IsConnected B ∧
      (interior A).Nonempty ∧ (interior B).Nonempty ∧
      closure (interior A) = A ∧ closure (interior B) = B ∧
      A ∪ B = C ∧ Disjoint (interior A) (interior B) ∧ g '' A = B ∧ ↑contacts ⊆ A∩B := by
  classical
  let normalized := contacts.attach.image (fun x => normalizeContact x.1 (nonnull x.1 x.2))
  have inverseOrder : orderOf u⁻¹ = 2*m := (orderOf_inv u).trans order
  obtain ⟨classes,odd,rep,labels,coverage⟩ :=
    odd_projective_core_directions u⁻¹ m hm inverseOrder normalized
  let form (i : classes × Fin m) : ℂ →L[ℝ] ℝ :=
    (normalForm (rep i.1 : ℂ)).comp (ContinuousLinearMap.mul ℝ ℂ ((u:ℂ)^i.2.val))
  have formValue (i : classes × Fin m) (x : ℂ) :
      form i x = normalForm (rep i.1 : ℂ) ((u:ℂ)^i.2.val*x) := rfl
  have nonzero (i : classes × Fin m) : form i ≠ 0 := by
    intro h
    let v := (rep i.1 : ℂ)*I
    have uNZ : (u:ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)
    have tested := congrArg (fun f : ℂ →L[ℝ] ℝ => f (((u:ℂ)^i.2.val)⁻¹*v)) h
    rw [formValue,mul_inv_cancel_left₀ (pow_ne_zero _ uNZ)] at tested
    have normOne : normSq (rep i.1 : ℂ) = 1 := by rw [← Complex.sq_norm,Circle.norm_coe,one_pow]
    change normalForm (rep i.1 : ℂ) v = 0 at tested
    have hv : normalForm (rep i.1 : ℂ) v = normSq (rep i.1 : ℂ) := by
      simp [v,Complex.normSq_apply]
    rw [hv,normOne] at tested
    exact one_ne_zero tested
  have card : Odd (Fintype.card classes) := by simpa using odd
  have expansion (x : ℂ) : linearProduct form x =
      ∏ i : classes, ∏ j ∈ Finset.range m, normalForm (rep i : ℂ) ((u:ℂ)^j*x) := by
    rw [linearProduct,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Fin.prod_univ_eq_prod_range]
    rfl
  have flip (x : ℂ) : linearProduct form (g x) = -linearProduct form x := by
    rw [expansion,expansion,agree]
    exact half_orbit_core_product_flip u m hm order card (fun i => normalForm (rep i : ℂ)) x
  apply core_polynomial_partition form nonzero g flip convexC center regularC preserve
  intro x hx
  have h := coverage (normalizeContact x (nonnull x hx)) (Finset.mem_image.mpr
    ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩)
  obtain ⟨i,j,eq⟩ := h
  have zin := (orbitDirection u (rep i) j x (nonnull x hx)).mpr eq
  have inj : Function.Injective fun i : classes =>
      (rep i : Circle ⧸ Subgroup.zpowers u⁻¹) := by
    intro a b same
    apply Subtype.ext
    simpa only [labels] using same
  refine ⟨inside x hx,(i,j),zin,?_⟩
  rintro ⟨k,l⟩ different zero
  have eql := (orbitDirection u (rep k) l x (nonnull x hx)).mp zero
  have same : (u⁻¹)^j.val*rep i = (u⁻¹)^l.val*rep k ∨
      (u⁻¹)^j.val*rep i = -((u⁻¹)^l.val*rep k) := by
    rcases eq with h | h <;> rcases eql with h' | h'
    · exact Or.inl (h.symm.trans h')
    · exact Or.inr (h.symm.trans h')
    · exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg (h.symm.trans h'))
    · exact Or.inl (neg_injective (h.symm.trans h'))
  obtain ⟨iEq,jEq⟩ := projective_core_direction_unique u⁻¹ m hm inverseOrder rep inj same
  exact different (Prod.ext iEq.symm jEq.symm)

end Polygon

namespace Polygon

open Set Relation

theorem connected_replace_core {X I : Type*} [TopologicalSpace X] [Fintype I]
    (cells : I → Set X) (C K : Set X)
    (closedC : IsClosed C) (closedK : IsClosed K) (closedCells : ∀ i, IsClosed (cells i))
    (connectedC : IsConnected C) (connectedK : IsConnected K)
    (connectedCells : ∀ i, IsConnected (cells i))
    (retains : ∀ i, (C ∩ cells i).Nonempty → (K ∩ cells i).Nonempty)
    (old : IsConnected (C ∪ ⋃ i, cells i)) : IsConnected (K ∪ ⋃ i, cells i) := by
  let before : Unit ⊕ I → Set X := Sum.elim (fun _ => C) cells
  let after : Unit ⊕ I → Set X := Sum.elim (fun _ => K) cells
  have before_eq : (⋃ i, before i) = C ∪ ⋃ i, cells i := by
    ext x
    simp [before,Set.mem_iUnion,Sum.exists]
  have after_eq : (⋃ i, after i) = K ∪ ⋃ i, cells i := by
    ext x
    simp [after,Set.mem_iUnion,Sum.exists]
  have closedBefore : ∀ i, IsClosed (before i) := by
    rintro (_|i)
    · exact closedC
    · exact closedCells i
  have closedAfter : ∀ i, IsClosed (after i) := by
    rintro (_|i)
    · exact closedK
    · exact closedCells i
  have connectedBefore : ∀ i, IsConnected (before i) := by
    rintro (_|i)
    · exact connectedC
    · exact connectedCells i
  have connectedAfter : ∀ i, IsConnected (after i) := by
    rintro (_|i)
    · exact connectedK
    · exact connectedCells i
  have transport (i j : Unit ⊕ I) :
      (before i ∩ before j).Nonempty → (after i ∩ after j).Nonempty := by
    rcases i with _ | i <;> rcases j with _ | j
    · intro _
      exact connectedK.nonempty.mono fun _ hx => ⟨hx,hx⟩
    · exact retains j
    · intro h
      change (cells i ∩ C).Nonempty at h
      change (cells i ∩ K).Nonempty
      have cross : (C ∩ cells i).Nonempty := by simpa only [inter_comm C] using h
      simpa only [inter_comm K] using retains i cross
    · exact id
  rw [← after_eq]
  apply (PolygonBase.connected_union_iff_contacts after closedAfter connectedAfter).mpr
  have h := (PolygonBase.connected_union_iff_contacts before closedBefore connectedBefore).mp
    (before_eq.symm ▸ old)
  exact fun i j => ReflTransGen.mono transport i j (h i j)

end Polygon

namespace Polygon

open Set PolygonBase

theorem merge_core_and_exterior {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    {U V A₀ B₀ C P : Set X} (openU : IsOpen U) (openV : IsOpen V)
    (coreA : closure (interior A₀) = A₀) (coreB : closure (interior B₀) = B₀)
    (coreCover : A₀ ∪ B₀ = C) (coreDisjoint : Disjoint (interior A₀) (interior B₀))
    (outsideU : Disjoint U (interior C)) (outsideV : Disjoint V (interior C))
    (exteriorDisjoint : Disjoint U V) (cover : closure U ∪ closure V ∪ C = P)
    (connectedA : IsConnected (closure U ∪ A₀)) (connectedB : IsConnected (closure V ∪ B₀))
    (nonemptyA : (interior A₀).Nonempty) (nonemptyB : (interior B₀).Nonempty)
    (transportExterior : g '' closure U = closure V) (transportCore : g '' A₀ = B₀) :
    RegularSplit g P := by
  have aSub : interior A₀ ⊆ interior C := interior_mono (fun _ h => coreCover ▸ Or.inl h)
  have bSub : interior B₀ ⊆ interior C := interior_mono (fun _ h => coreCover ▸ Or.inr h)
  have colors : Disjoint (U ∪ interior A₀) (V ∪ interior B₀) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨exteriorDisjoint,outsideU.mono_right bSub⟩,⟨(outsideV.mono_right aSub).symm,coreDisjoint⟩⟩
  have aEq : closure (U ∪ interior A₀) = closure U ∪ A₀ := by rw [closure_union,coreA]
  have bEq : closure (V ∪ interior B₀) = closure V ∪ B₀ := by rw [closure_union,coreB]
  refine ⟨closure U ∪ A₀,closure V ∪ B₀,connectedA,connectedB,
    nonemptyA.mono (interior_mono (subset_union_right)),nonemptyB.mono (interior_mono (subset_union_right)),
    ?_,?_,?_,?_,?_⟩
  · rw [← aEq]
    exact regular_closed_from_open (openU.union isOpen_interior)
  · rw [← bEq]
    exact regular_closed_from_open (openV.union isOpen_interior)
  · rw [← cover,← coreCover]
    ext x
    simp only [mem_union]
    tauto
  · rw [← aEq,← bEq]
    exact disjoint_closed_color_interiors (openV.union isOpen_interior) colors
  · rw [image_union,transportExterior,transportCore]

theorem finite_incidence_contacts {X I : Type*} [Fintype I] (cells : I → Set X)
    (C : Set X) : ∃ D : Finset X, (↑D : Set X) ⊆ C ∧
      (∀ i, (C ∩ cells i).Nonempty → (↑D ∩ cells i).Nonempty) ∧
      (↑D : Set X) ⊆ ⋃ i, cells i := by
  classical
  let valid := Finset.univ.filter (fun i => (C ∩ cells i).Nonempty)
  let pick (i : valid) : X := Classical.choose ((Finset.mem_filter.mp i.2).2)
  have chosen (i : valid) : pick i ∈ C ∩ cells i.val :=
    Classical.choose_spec ((Finset.mem_filter.mp i.2).2)
  let D := valid.attach.image pick
  refine ⟨D,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (chosen i).1
  · intro i hit
    let v : valid := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
    exact ⟨pick v,Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,(chosen v).2⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem_iUnion.mpr ⟨i.val,(chosen i).2⟩

end Polygon

namespace Polygon

open Complex Set

theorem periodic_core_attaches {I J : Type*} [Fintype I] [Fintype J]
    (u : Circle) (m : ℕ) (hm : 0 < m) (order : orderOf u = 2*m)
    (g : ℂ ≃ₜ ℂ) (agree : ∀ x, g x = (u:ℂ)*x)
    {C U V P : Set ℂ} (convexC : Convex ℝ C) (center : (0:ℂ) ∈ interior C)
    (regularC : closure (interior C) = C) (preserve : g '' interior C = interior C)
    (first : I → Set ℂ) (second : J → Set ℂ)
    (closedFirst : ∀ i, IsClosed (first i)) (closedSecond : ∀ j, IsClosed (second j))
    (connectedFirst : ∀ i, IsConnected (first i)) (connectedSecond : ∀ j, IsConnected (second j))
    (outsideFirst : ∀ i, Disjoint (first i) (interior C))
    (outsideSecond : ∀ j, Disjoint (second j) (interior C))
    (openU : IsOpen U) (openV : IsOpen V) (disjoint : Disjoint U V)
    (unionU : closure U = ⋃ i, first i) (unionV : closure V = ⋃ j, second j)
    (graphU : IsConnected (C ∪ closure U)) (graphV : IsConnected (C ∪ closure V))
    (cover : closure U ∪ closure V ∪ C = P) (transport : g '' closure U = closure V) :
    RegularSplit g P := by
  classical
  obtain ⟨S,subS,retS,locS⟩ := finite_incidence_contacts first C
  obtain ⟨T,subT,retT,locT⟩ := finite_incidence_contacts second C
  let D := S ∪ T
  have inside (x : ℂ) (hx : x ∈ D) : x ∈ C :=
    (Finset.mem_union.mp hx).elim (fun h => subS h) (fun h => subT h)
  have positive (x : ℂ) (hx : x ∈ D) : x ≠ 0 := by
    rintro rfl
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (locS hx)
      exact (Set.disjoint_left.mp (outsideFirst i)) hi center
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (locT hx)
      exact (Set.disjoint_left.mp (outsideSecond i)) hi center
  obtain ⟨A₀,B₀,conA,conB,nonA,nonB,regA,regB,coreCover,coreDisjoint,move,contacts⟩ :=
    finite_rotation_core_partition u m hm order g agree convexC center regularC preserve D inside positive
  have closC := regularC ▸ isClosed_closure
  have conC := convexC.isConnected ⟨0,interior_subset center⟩
  have connU : IsConnected (closure U ∪ A₀) := by
    rw [unionU,union_comm]
    apply connected_replace_core first C A₀ closC (regA ▸ isClosed_closure)
      closedFirst conC conA connectedFirst
    · intro i h
      obtain ⟨x,hS,hi⟩ := retS i h
      have both := contacts (show x ∈ D from Finset.mem_union.mpr (Or.inl hS))
      exact ⟨x,both.1,hi⟩
    · exact unionU ▸ graphU
  have connV : IsConnected (closure V ∪ B₀) := by
    rw [unionV,union_comm]
    apply connected_replace_core second C B₀ closC (regB ▸ isClosed_closure)
      closedSecond conC conB connectedSecond
    · intro i h
      obtain ⟨x,hT,hi⟩ := retT i h
      have both := contacts (show x ∈ D from Finset.mem_union.mpr (Or.inr hT))
      exact ⟨x,both.2,hi⟩
    · exact unionV ▸ graphV
  have exteriorU : Disjoint U (interior C) := by
    refine Set.disjoint_left.mpr fun x hu hc => ?_
    have mem := unionU ▸ subset_closure hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact (Set.disjoint_left.mp (outsideFirst i)) hi hc
  have exteriorV : Disjoint V (interior C) := by
    refine Set.disjoint_left.mpr fun x hv hc => ?_
    have mem := unionV ▸ subset_closure hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact (Set.disjoint_left.mp (outsideSecond i)) hi hc
  exact merge_core_and_exterior g openU openV regA regB coreCover coreDisjoint exteriorU exteriorV
    disjoint cover connU connV nonA nonB transport move

end Polygon

namespace Polygon

open Set

theorem periodic_core_in_coordinates {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]
    (h : X ≃ₜ ℂ) (g : X ≃ₜ X) (u : Circle) (m : ℕ)
    (hm : 0 < m) (order : orderOf u = 2*m)
    (agree : ∀ x, h (g x) = (u:ℂ)*h x)
    {C U V P : Set X} (convexCore : Convex ℝ (h '' C)) (center : (0:ℂ) ∈ interior (h '' C))
    (regularC : closure (interior C) = C) (preserve : g '' interior C = interior C)
    (first : I → Set X) (second : J → Set X)
    (closedFirst : ∀ i, IsClosed (first i)) (closedSecond : ∀ j, IsClosed (second j))
    (connectedFirst : ∀ i, IsConnected (first i)) (connectedSecond : ∀ j, IsConnected (second j))
    (outsideFirst : ∀ i, Disjoint (first i) (interior C))
    (outsideSecond : ∀ j, Disjoint (second j) (interior C))
    (openU : IsOpen U) (openV : IsOpen V) (disjoint : Disjoint U V)
    (unionU : closure U = ⋃ i, first i) (unionV : closure V = ⋃ j, second j)
    (graphU : IsConnected (C ∪ closure U)) (graphV : IsConnected (C ∪ closure V))
    (cover : closure U ∪ closure V ∪ C = P) (transport : g '' closure U = closure V) :
    RegularSplit g P := by
  let G := (h.symm.trans g).trans h
  have formula (x : ℂ) : G x = (u:ℂ)*x := by
    change h (g (h.symm x)) = _
    rw [agree,h.apply_symm_apply]
  have move (S : Set X) : G '' (h '' S) = h '' (g '' S) := by
    rw [image_image,image_image]
    congr 1
    funext x
    change h (g (h.symm (h x))) = h (g x)
    rw [h.symm_apply_apply]
  have imageDisjoint {U V : Set X} (hd : Disjoint U V) : Disjoint (h '' U) (h '' V) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have same : y = x := h.injective eq
    subst y
    exact Set.disjoint_left.mp hd hx hy
  have reg : closure (interior (h '' C)) = h '' C := by
    rw [← h.image_interior,← h.image_closure,regularC]
  have stable : G '' interior (h '' C) = interior (h '' C) := by
    rw [← h.image_interior,move,preserve]
  have firstOutside i : Disjoint (h '' first i) (interior (h '' C)) := by
    rw [← h.image_interior]
    exact imageDisjoint (outsideFirst i)
  have secondOutside j : Disjoint (h '' second j) (interior (h '' C)) := by
    rw [← h.image_interior]
    exact imageDisjoint (outsideSecond j)
  have firstUnion : closure (h '' U) = ⋃ i, h '' first i := by
    rw [← h.image_closure,unionU,image_iUnion]
  have secondUnion : closure (h '' V) = ⋃ j, h '' second j := by
    rw [← h.image_closure,unionV,image_iUnion]
  have firstGraph : IsConnected (h '' C ∪ closure (h '' U)) := by
    rw [← h.image_closure,← image_union]
    exact graphU.image h h.continuous.continuousOn
  have secondGraph : IsConnected (h '' C ∪ closure (h '' V)) := by
    rw [← h.image_closure,← image_union]
    exact graphV.image h h.continuous.continuousOn
  have all : closure (h '' U) ∪ closure (h '' V) ∪ h '' C = h '' P := by
    rw [← h.image_closure,← h.image_closure,← image_union,← image_union,cover]
  have mapsColors : G '' closure (h '' U) = closure (h '' V) := by
    rw [← h.image_closure,← h.image_closure,move,transport]
  have split : RegularSplit G (h '' P) :=
    periodic_core_attaches u m hm order G formula convexCore center reg stable
      (fun i => h '' first i) (fun j => h '' second j)
      (fun i => h.isClosedMap _ (closedFirst i)) (fun j => h.isClosedMap _ (closedSecond j))
      (fun i => (connectedFirst i).image h h.continuous.continuousOn)
      (fun j => (connectedSecond j).image h h.continuous.continuousOn)
      firstOutside secondOutside (h.isOpenMap _ openU) (h.isOpenMap _ openV)
      (imageDisjoint disjoint) firstUnion secondUnion firstGraph secondGraph all mapsColors
  have back : (h.trans G).trans h.symm = g := by
    ext x
    change h.symm (h (g (h.symm (h x)))) = g x
    simp
  have backPoly : h.symm '' (h '' P) = P := by
    rw [image_image]
    simp
  simpa only [Homeomorph.symm_symm,back,backPoly] using regularSplit_transport h.symm G (h '' P) split

end Polygon

namespace Polygon.CodedMotion

open Set PolygonBase EffectivePlane QuadraticCode

theorem partition_gives_windowDecision (d : ℕ) (motion : Motion) (n : ℕ) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (nonzero : ∀ r ∈ windowRows (d,motion,n,rows), (rowConstraint d r).1 ≠ 0)
    (gaps : ∀ z ∈ closedCodePolygon d rows ∩ windowGeneric (d,motion,n,rows),
      let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) z
      false ∈ readPast occ 0 n ∧ false ∈ readFuture occ 0 n)
    {A B : Set Plane} (connectedA : IsConnected A) (connectedB : IsConnected B)
    (regularA : closure (interior A) = A) (regularB : closure (interior B) = B)
    (cover : A ∪ B = closedCodePolygon d rows)
    (interiors : Disjoint (interior A) (interior B)) (transport : g '' A = B) :
    windowDecision (d,motion,n,rows) = true := by
  let input : WindowInput := (d,motion,n,rows)
  let P := closedCodePolygon d rows
  let G := windowGeneric input
  let D := G ∩ {x | ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → orbitPoint g.toEquiv x j ∉ A∩B}
  have closedA : IsClosed A := regularA ▸ isClosed_closure
  have closedB : IsClosed B := regularB ▸ isClosed_closure
  have denseD : Dense D := (windowGeneric_dense input nonzero).inter_of_isOpen_left
    (dense_window_unambiguous g closedA closedB interiors n) (windowGeneric_open input)
  have forCell (c : WindowCell) (hc : c ∈ windowCells input)
      (x : Plane) (hx : x ∈ openRegion d c.1) (hD : x ∈ D) :
      c.2.1 = true ∧ (x ∈ interior A ↔ c.2.2 = true) ∧ (x ∈ interior B ↔ c.2.2 = false) := by
    exact windowCell_color_correct d motion n rows g agree inverse closedA closedB cover transport c hc hx
      (fun inside => gaps x ⟨inside,hD.1⟩) hD.2
  have coversGeneric (x : Plane) (hP : x ∈ P) (hG : x ∈ G) :
      ∃ c ∈ windowCells input, x ∈ openRegion d c.1 := by
    obtain ⟨c,hc,hx,_⟩ := window_has_exact_mask d motion n rows g agree inverse x hP hG
    exact ⟨c,hc,hx⟩
  have closedColor (b : Bool) (F : Set Plane) (regularF : closure (interior F) = F)
      (fits : ∀ c ∈ windowCells input, ∀ x ∈ openRegion d c.1, x ∈ D →
        (x ∈ interior F ↔ c.2.2 = b))
      (contained : F ⊆ P) : closure (openColor input b) = F := by
    apply recover_regular_closed_color regularF (openColor_open input b) denseD
    intro x hD
    rw [mem_openColor_exists]
    constructor
    · intro xF
      obtain ⟨c,hc,hx⟩ := coversGeneric x (contained (interior_subset xF)) hD.1
      exact ⟨c,hc,hx,(fits c hc x hx hD).mp xF⟩
    · rintro ⟨c,hc,hx,hb⟩
      exact (fits c hc x hx hD).mpr hb
  have aEq : closure (openColor input true) = A :=
    closedColor true A regularA (fun c hc x hx hd => (forCell c hc x hx hd).2.1)
      (fun x hx => by change x ∈ closedCodePolygon d rows; rw [← cover]; exact Or.inl hx)
  have bEq : closure (openColor input false) = B :=
    closedColor false B regularB (fun c hc x hx hd => (forCell c hc x hx hd).2.2)
      (fun x hx => by change x ∈ closedCodePolygon d rows; rw [← cover]; exact Or.inr hx)
  have valid : (windowCells input).all (fun c => c.2.1) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨_,_,_,nonempty,_⟩ := windowCells_have_mask input c hc
    obtain ⟨x,hx,hD⟩ := denseD.inter_open_nonempty _ (strict_cell_open _) nonempty
    exact (forCell c hc x hx hD).1
  have graphA : connectedRegions d (colorCells (windowCells input) true) = true :=
    (connectedRegions_correct _ _ (colorCells_nonempty input true)).mpr (aEq.symm ▸ connectedA)
  have graphB : connectedRegions d (colorCells (windowCells input) false) = true :=
    (connectedRegions_correct _ _ (colorCells_nonempty input false)).mpr (bEq.symm ▸ connectedB)
  change ((windowCells input).all (fun c => c.2.1) && _ && _) = true
  rw [valid,graphA,graphB]
  rfl

theorem periodic_window_empty_core_correct (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q)
    (rows : Rows) (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (period : g.toEquiv^q = 1) (rowsNonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (emptyCore : periodicCoreFeasible (d,motion,q,rows) = false) :
    periodicFixedDecision (d,motion,q,rows) = true ↔
      RegularSplit g (closedCodePolygon d rows) := by
  let input : WindowInput := (d,motion,q,rows)
  have motionOnto : Function.Surjective (evalMotion d motion) := agree.symm ▸ g.surjective
  have inverseOnto : Function.Surjective (evalMotion d (transposeInverse d motion)) :=
    inverse.symm ▸ g.symm.surjective
  have nonzero := nonzero_windowRows d motion q rows motionOnto inverseOnto rowsNonzero
  have noInterior : ¬ (interior (closedCodePolygon d (windowRows input))).Nonempty := by
    intro h
    have h' := (periodicCoreFeasible_iff_interior input nonzero).mpr h
    exact Bool.false_ne_true (emptyCore.symm.trans h')
  have gaps (z : Plane) (valid : z ∈ closedCodePolygon d rows ∩ windowGeneric input) :
      let occ := orbitOccupancy g.toEquiv (closedCodePolygon d rows) z
      false ∈ readPast occ 0 q ∧ false ∈ readFuture occ 0 q := by
    apply periodic_exterior_has_gaps d motion hq rows g agree inverse period z valid.1
    intro hC
    apply noInterior
    refine ⟨z,?_⟩
    rw [interior_closedCodePolygon _ _ nonzero]
    have free := (mem_windowGeneric input z).mp valid.2
    change ∀ r ∈ (windowRows input).map (rowConstraint d), r.1 z < r.2
    intro r hr
    obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
    have pos := lt_of_le_of_ne (hC r0 hr0) (free r0 hr0).symm
    rw [rowGap_eq_sub,sub_pos] at pos
    exact pos
  simp only [periodicFixedDecision,emptyCore,Bool.cond_false]
  constructor
  · exact windowDecision_gives_partition d motion q rows g agree inverse nonzero regular gaps
  · rintro ⟨A,B,conA,conB,_,_,regA,regB,cover,disjoint,transport⟩
    exact partition_gives_windowDecision d motion q rows g agree inverse nonzero gaps
      conA conB regA regB cover disjoint transport

private theorem periodic_core_test_values (input : WindowInput)
    (feasible : periodicCoreFeasible input = true) :
    periodicFixedDecision input = true ↔ input.2.2.1%2=0 ∧
      (periodicExteriorCells input).all (fun c => c.2.1) = true ∧
      connectedRegions input.1 (strictCoreRows input :: exteriorRows input true) = true ∧
      connectedRegions input.1 (strictCoreRows input :: exteriorRows input false) = true := by
  unfold periodicFixedDecision exteriorRows
  rw [feasible,Bool.cond_true]
  simp only [Bool.and_eq_true,beq_iff_eq]
  tauto

theorem periodic_coded_rotation_correct (d : ℕ) (motion : Motion) {q : ℕ} (hq : 0 < q) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm) (period : g.toEquiv^q = 1)
    (rowsNonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (h : Plane ≃ₜ ℂ) (u : Circle) (order : orderOf u = q)
    (aligned : ∀ x, h (g x) = (u:ℂ)*h x)
    (convexImage : ∀ s : Set Plane, Convex ℝ s → Convex ℝ (h '' s))
    (center : q % 2 = 0 → (interior (closedCodePolygon d (windowRows (d,motion,q,rows)))).Nonempty →
      (0:ℂ) ∈ interior (h '' closedCodePolygon d (windowRows (d,motion,q,rows)))) :
    periodicFixedDecision (d,motion,q,rows) = true ↔ RegularSplit g (closedCodePolygon d rows) := by
  let input : WindowInput := (d,motion,q,rows)
  by_cases has : periodicCoreFeasible input = true
  · have nonzero := nonzero_windowRows d motion q rows (agree.symm ▸ g.surjective)
        (inverse.symm ▸ g.symm.surjective) rowsNonzero
    rw [periodic_core_test_values input has]
    constructor
    · rintro ⟨even,valid,testA,testB⟩
      change q % 2 = 0 at even
      let C := closedCodePolygon d (windowRows input)
      let U := openExteriorColor input true
      let V := openExteriorColor input false
      have fullC : (interior C).Nonempty := (periodicCoreFeasible_iff_interior input nonzero).mp has
      have regC : closure (interior C) = C := by
        change closure (interior (closedCodePolygon d (windowRows input))) =
          closedCodePolygon d (windowRows input)
        rw [interior_closedCodePolygon _ _ nonzero,closedCode_as_weakCell]
        apply closure_strictCell
        change (openRegion d (windowRows input)).Nonempty
        rwa [← interior_closedCodePolygon _ _ nonzero]
      have convexC : Convex ℝ C := by
        change Convex ℝ (closedCodePolygon d (windowRows input))
        rw [closedCode_as_weakCell]
        exact weakCell_convex _
      have preserve : g '' interior C = interior C := by
        rw [g.image_interior]
        congr 1
        exact periodic_core_invariant d motion hq rows g agree inverse period
      have closedCells (b : Bool) (i : Fin (exteriorRows input b).length) :
          IsClosed (closure (openRegion d (exteriorRows input b)[i])) := isClosed_closure
      have connectedCells (b : Bool) (i : Fin (exteriorRows input b).length) :
          IsConnected (closure (openRegion d (exteriorRows input b)[i])) :=
        ((_root_.Polygon.cell_convex _).isConnected (exteriorRow_nonempty input b i)).closure
      have outsideCells (b : Bool) (i : Fin (exteriorRows input b).length) :
          Disjoint (closure (openRegion d (exteriorRows input b)[i])) (interior C) := by
        obtain ⟨c,hc,eq,_⟩ :=
          (exteriorRows_membership input b _).mp (List.getElem_mem i.isLt)
        have outside := exteriorCell_avoids_core input c hc
        rwa [eq] at outside
      have unions (b : Bool) : closure (openExteriorColor input b) =
          ⋃ i : Fin (exteriorRows input b).length, closure (openRegion d (exteriorRows input b)[i]) :=
        closure_iUnion_of_finite _
      have graphsA := (core_exterior_graph_correct input true has).mp testA
      have graphsB := (core_exterior_graph_correct input false has).mp testB
      have colors := periodic_exterior_colors_correct d motion hq rows g agree inverse period regular nonzero valid
      have periodEven : q = 2*(q/2) := by omega
      have qhalf : 0 < q/2 := by omega
      exact periodic_core_in_coordinates h g u (q/2) qhalf (order.trans periodEven) aligned
        (convexImage C convexC) (center even fullC) regC preserve
        (fun i : Fin (exteriorRows input true).length => closure (openRegion d (exteriorRows input true)[i]))
        (fun i : Fin (exteriorRows input false).length => closure (openRegion d (exteriorRows input false)[i]))
        (closedCells true) (closedCells false) (connectedCells true) (connectedCells false)
        (outsideCells true) (outsideCells false) (exteriorColor_open input true) (exteriorColor_open input false)
        (exterior_colors_disjoint input).symm (unions true) (unions false)
        graphsA graphsB colors.1 colors.2
    · rintro ⟨A,B,connectA,connectB,_,_,regA,regB,cover,disjoint,transport⟩
      have even := nonempty_periodic_core_forces_even d motion hq rows g agree inverse period rowsNonzero has
        (regA ▸ isClosed_closure) (regB ▸ isClosed_closure) cover disjoint transport
      exact ⟨even,periodic_core_tests_necessary d motion hq rows g agree inverse period nonzero has
        connectA connectB regA regB cover disjoint transport⟩
  · exact periodic_window_empty_core_correct d motion hq rows g agree inverse period rowsNonzero regular
      (Bool.eq_false_iff.mpr has)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase EffectivePlane

noncomputable def centeredPlaneChart (c : ℂ) : Plane ≃ₜ ℂ :=
  planeAsComplex.trans (IsometryEquiv.addRight (-c)).toHomeomorph

@[simp] theorem centeredPlaneChart_apply (c : ℂ) (x : Plane) :
    centeredPlaneChart c x = planeAsComplex x - c := rfl

theorem centeredPlaneChart_convex (c : ℂ) (P : Set Plane) (convex : Convex ℝ P) :
    Convex ℝ (centeredPlaneChart c '' P) := by
  let f := Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap.toAffineMap
  let h := (AffineEquiv.constVAdd ℝ ℂ (-c)).toAffineMap.comp f
  have imageEq : (h : Plane → ℂ) = centeredPlaneChart c := by
    funext x
    change -c + planeAsComplex x = planeAsComplex x - c
    rw [sub_eq_add_neg,add_comm]
  simpa only [imageEq] using convex.affine_image h

theorem exact_finite_rotation_decided (d : ℕ) (motion : Motion) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (rowsNonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (u : Circle) (c : ℂ) (turn : ∀ z, planeAsComplex (g z) = c+(u:ℂ)*(planeAsComplex z-c))
    (q : ℕ) (order : orderOf u = q) (positive : 0 < q) :
    periodicFixedDecision (d,motion,q,rows) = true ↔ RegularSplit g (closedCodePolygon d rows) := by
  let h := centeredPlaneChart c
  have aligned (z : Plane) : h (g z) = (u:ℂ) * h z := by
    simp only [h,centeredPlaneChart_apply,turn]
    ring
  have period : g.toEquiv^q = 1 :=
    (conjugated_rotation_power h g u aligned q).mpr (order ▸ pow_orderOf_eq_one u)
  apply periodic_coded_rotation_correct d motion positive rows g agree inverse period rowsNonzero regular
    h u order aligned (centeredPlaneChart_convex c)
  intro even full
  apply aligned_even_rotation_core_center h g u aligned q positive order even full
  · apply centeredPlaneChart_convex
    rw [closedCode_as_weakCell]
    exact weakCell_convex _
  · rw [g.image_interior]
    congr 1
    exact periodic_core_invariant d motion positive rows g agree inverse period

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Complex PolygonBase QuadraticCode

noncomputable def codedRotationOffset (code : RotationPlacement) : ℂ :=
  let f := placeRotation code
  evalCoefficient code.1 (f.1.2.2,f.2.2.2)

noncomputable def codedRotationUnit (code : RotationPlacement)
    (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) : Circle :=
  ⟨evalCoefficient code.1 code.2.1,by
    change dist (evalCoefficient code.1 code.2.1) 0 = 1
    rwa [dist_zero_right]⟩

noncomputable def interpretedRotation (code : RotationPlacement)
    (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) : Plane ≃ₜ Plane :=
  (planeAsComplex.trans
    (directMotion (codedRotationUnit code unit) (codedRotationOffset code)).toHomeomorph).trans planeAsComplex.symm

theorem interpretedRotation_formula (code : RotationPlacement)
    (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) (x : Plane) :
    planeAsComplex (interpretedRotation code unit x) =
      evalCoefficient code.1 code.2.1 * planeAsComplex x + codedRotationOffset code := by
  change planeAsComplex (planeAsComplex.symm
    (directMotion (codedRotationUnit code unit) (codedRotationOffset code) (planeAsComplex x))) = _
  rw [planeAsComplex.apply_symm_apply,directMotion_apply]
  rfl

theorem interpretedRotation_agrees (code : RotationPlacement) (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) :
    evalMotion code.1 (placeRotation code) = interpretedRotation code unit := by
  rcases code with ⟨d,u,p,q⟩
  funext x
  apply planeAsComplex.injective
  rw [interpretedRotation_formula]
  simp only [planeAsComplex_apply,codedRotationOffset]
  apply Complex.ext <;>
    simp only [evalMotion,evalForm,placeRotation,evalCoefficient,value_negate,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem interpretedRotation_inverse (code : RotationPlacement) (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) :
    evalMotion code.1 (transposeInverse code.1 (placeRotation code)) = (interpretedRotation code unit).symm := by
  rcases code with ⟨d,u,p,q⟩
  have norm : value d u.1 ^ 2 + value d u.2 ^ 2 = 1 := by
    have s := Complex.sq_norm (evalCoefficient d u)
    rw [unit,one_pow] at s
    simpa only [Complex.normSq_apply,evalCoefficient,pow_two] using s.symm
  funext x
  apply (interpretedRotation (d,u,p,q) unit).injective
  rw [(interpretedRotation (d,u,p,q) unit).apply_symm_apply,← interpretedRotation_agrees (d,u,p,q) unit]
  apply transposeInverse_correct
  · change value d u.1 ^ 2 + value d (negate u.2) ^ 2 = 1
    rw [value_negate,neg_sq]
    exact norm
  · change value d u.2 ^ 2 + value d u.1 ^ 2 = 1
    exact (add_comm _ _).trans norm
  · change value d u.1*value d u.2 + value d (negate u.2)*value d u.1 = 0
    rw [value_negate]
    ring

theorem interpretedRotation_center (code : RotationPlacement)
    (unit : ‖evalCoefficient code.1 code.2.1‖ = 1) (different : evalCoefficient code.1 code.2.1 ≠ 1) :
    let d := code.1
    let u := code.2.1
    let f := placeRotation code
    let b := (f.1.2.2,f.2.2.2)
    let c := fieldPoint d (offsetCenter (d,u,b))
    ∀ z, planeAsComplex (interpretedRotation code unit z) =
      planeAsComplex c + evalCoefficient d u * (planeAsComplex z-planeAsComplex c) := by
  dsimp only
  intro z
  let f := placeRotation code
  let c := fieldPoint code.1 (offsetCenter (code.1,code.2.1,f.1.2.2,f.2.2.2))
  let u := evalCoefficient code.1 code.2.1
  let b := codedRotationOffset code
  have eq : planeAsComplex c = b / (1-u) :=
    offsetCenter_correct _ _ _ different
  change planeAsComplex (interpretedRotation code unit z) =
    planeAsComplex c + u*(planeAsComplex z-planeAsComplex c)
  rw [interpretedRotation_formula,eq]
  change u * planeAsComplex z + b = _
  have den : 1-u ≠ 0 := sub_ne_zero.mpr different.symm
  have offset : (1-u)*(b/(1-u)) = b := by rw [mul_div_cancel₀ _ den]
  linear_combination -offset

end Polygon.CodedMotion

namespace PolygonBase

theorem linear_run_bound (x : ℕ → ℝ) (n : ℕ) {a lower upper : ℝ}
    (step : ∀ i < n, x (i+1) = x i + a) (hlo : lower ≤ x 0) (hhi : x n ≤ upper) :
    (n : ℝ) * a ≤ upper - lower := by
  have form : ∀ i ≤ n, x i = x 0 + (i : ℝ) * a := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [step i (by omega),ih (by omega),Nat.cast_succ,add_mul,one_mul]
      linarith only
  have hn := form n le_rfl
  linarith only [hlo,hhi,hn]


end PolygonBase

namespace Polygon

open Complex Set PolygonBase
open scoped ComplexConjugate

theorem complex_rotation_sample_gap {X : Type*} {P : Set X} (g : X → X) (z₀ : X → ℂ) (u : ℂ)
    (unit : ‖u‖ = 1) (line : ∀ x ∈ P, 0 ≤ (z₀ x).im)
    (turn : ∀ x, z₀ (g x) = u*z₀ x) (x : X) (nz₀ : z₀ x ≠ 0)
    (n : ℕ) (large : 4 < (n:ℝ)*|u.im|) : ∃ j ≤ n, g^[j] x ∉ P := by
  by_contra! inside
  let z := fun i : ℕ => z₀ (g^[i] x)
  have step (i : ℕ) : z (i+1) = u * z i := by rw [show z (i+1) = z₀ (g^[i+1] x) from rfl,Function.iterate_succ_apply',turn]
  have uz := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have nz (i : ℕ) : z i ≠ 0 := by
    induction i with
    | zero => exact nz₀
    | succ i ih => rw [step]; exact mul_ne_zero uz ih
  have hi : u.im ≠ 0 := by
    intro h
    norm_num [h] at large
  have pos (i : ℕ) (h : i ≤ n) := arg_nonneg_iff.mpr (show 0 ≤ (z i).im from line _ (inside i h))
  have exactStep (i : ℕ) (h : i < n) : (z (i+1)).arg = (z i).arg + u.arg := by
    have he : ((z (i+1)).arg : Real.Angle) = (((z i).arg + u.arg : ℝ) : Real.Angle) := by
      rw [step,arg_mul_coe_angle uz (nz i),Real.Angle.coe_add,add_comm]
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp he
    obtain rfl : k = 0 := IsStrictOrderedRing.int_eq_of_mul_mem_Ioo Real.two_pi_pos (by
      norm_num
      constructor <;> linarith only [hk,neg_pi_lt_arg u,arg_lt_pi_iff.mpr (Or.inr hi),
        pos i h.le,pos (i+1) h,arg_le_pi (z i),arg_le_pi (z (i+1))])
    norm_num at hk
    linarith only [hk]
  have limit : |(n:ℝ)*u.arg| ≤ Real.pi := by
    apply abs_le.mpr
    constructor
    · have h := linear_run_bound (fun i => -(z i).arg) n (a := -u.arg)
        (fun i h => by rw [exactStep i h,neg_add]) (neg_le_neg (arg_le_pi _)) (neg_nonpos.mpr (pos n le_rfl))
      linarith only [h]
    · simpa only [sub_zero] using linear_run_bound (fun i => (z i).arg) n exactStep
        (pos 0 (Nat.zero_le n)) (arg_le_pi _)
  rw [abs_mul,Nat.abs_cast] at limit
  apply large.not_ge
  have hsin : |u.im| ≤ |u.arg| := by simpa only [sin_arg,unit,div_one] using
    (Real.abs_sin_le_abs : |Real.sin u.arg| ≤ |u.arg|)
  exact (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg n)).trans (limit.trans Real.pi_lt_four.le)


end Polygon

namespace Polygon.CodedMotion

open Set Complex PolygonBase EffectivePlane QuadraticCode

private theorem window_holes_of_iterates (g : Plane ≃ₜ Plane) (P : Set Plane) (x : Plane)
    (inside : x ∈ P) (n : ℕ) (backward : ∃ j ≤ n, g.symm^[j] x ∉ P)
    (forward : ∃ j ≤ n, g^[j] x ∉ P) :
    false ∈ readPast (orbitOccupancy g.toEquiv P x) 0 n ∧
      false ∈ readFuture (orbitOccupancy g.toEquiv P x) 0 n := by
  constructor
  · obtain ⟨j,hj,hole⟩ := backward
    cases j with
    | zero => exact (hole inside).elim
    | succ j =>
      apply List.mem_map.mpr
      refine ⟨j,List.mem_range.mpr (by omega),?_⟩
      apply Bool.eq_false_iff.mpr
      change ¬ orbitOccupancy g.toEquiv P x _ = true
      rw [occupancy_true]
      unfold orbitPoint
      rw [zero_sub,← Nat.cast_succ,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
      exact hole
  · obtain ⟨j,hj,hole⟩ := forward
    cases j with
    | zero => exact (hole inside).elim
    | succ j =>
      apply List.mem_map.mpr
      refine ⟨j,List.mem_range.mpr (by omega),?_⟩
      apply Bool.eq_false_iff.mpr
      change ¬ orbitOccupancy g.toEquiv P x _ = true
      rw [occupancy_true]
      unfold orbitPoint
      rw [zero_add,← Nat.cast_succ,zpow_natCast,Equiv.Perm.coe_pow]
      exact hole

open scoped ComplexConjugate
theorem exterior_coded_rotation_correct (d : ℕ) (motion : Motion) (rows : Rows)
    (g : Plane ≃ₜ Plane) (agree : evalMotion d motion = g)
    (inverse : evalMotion d (transposeInverse d motion) = g.symm)
    (rowsNonzero : ∀ r ∈ rows, (rowConstraint d r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon d rows)) = closedCodePolygon d rows)
    (u : ℂ) (unit : ‖u‖=1) (center : Plane)
    (turn : ∀ z, planeAsComplex (g z) = planeAsComplex center + u*(planeAsComplex z-planeAsComplex center))
    (outside : center ∉ interior (closedCodePolygon d rows))
    (n : ℕ) (large : 4 < (n:ℝ)*|u.im|) :
    windowDecision (d,motion,n,rows) = true ↔ RegularSplit g (closedCodePolygon d rows) := by
  let P := closedCodePolygon d rows
  let c := planeAsComplex center
  obtain ⟨r,hr,cut,line⟩ := outside_coded_interior_support d rows rowsNonzero center outside
  let normal : ℂ := ⟨-value d r.2.1,-value d r.1⟩
  have normalNZ : normal ≠ 0 := by
    intro eq
    have real := neg_eq_zero.mp (congrArg Complex.re eq)
    have imag := neg_eq_zero.mp (congrArg Complex.im eq)
    apply rowsNonzero r hr
    apply ContinuousLinearMap.ext
    intro x
    change value d r.1*x.1+value d r.2.1*x.2 = 0
    simp [imag,real]
  let z := fun x => normal*(planeAsComplex x-c)
  have halfPlane : ∀ x ∈ P, 0 ≤ (z x).im := fun x hx => by
    simpa only [z,c,planeAsComplex_apply] using line x hx
  have forward (x : Plane) : z (g x) = u*z x := by
    simp only [z,c,turn,add_sub_cancel_left]
    ring
  have backward (x : Plane) : z (g.symm x) = conj u*z x := by
    have h := forward (g.symm x)
    rw [g.apply_symm_apply] at h
    rw [h,← mul_assoc,mul_comm (conj u),Complex.mul_conj,← Complex.sq_norm,unit,one_pow,Complex.ofReal_one,one_mul]
  have gaps (x : Plane) (hx : x ∈ P ∩ windowGeneric (d,motion,n,rows)) :
      false ∈ readPast (orbitOccupancy g.toEquiv P x) 0 n ∧
        false ∈ readFuture (orbitOccupancy g.toEquiv P x) 0 n := by
    have notCenter : planeAsComplex x ≠ c := by
      intro same
      have eq : x = center := planeAsComplex.injective same
      have generic := (mem_windowGeneric (d,motion,n,rows) x).mp hx.2 r
        (by exact List.mem_append_left _ (List.mem_append_left _ hr))
      have weak := hx.1 r hr
      rw [eq] at generic weak
      exact generic (le_antisymm cut weak)
    have nz : z x ≠ 0 := mul_ne_zero normalNZ (sub_ne_zero.mpr notCenter)
    exact window_holes_of_iterates g P x hx.1 n
      (complex_rotation_sample_gap g.symm z (conj u) (by rwa [Complex.norm_conj]) halfPlane backward x nz n
        (by simpa only [Complex.conj_im,abs_neg] using large))
      (complex_rotation_sample_gap g z u unit halfPlane forward x nz n large)
  have nz := nonzero_windowRows d motion n rows (agree.symm ▸ g.surjective)
    (inverse.symm ▸ g.symm.surjective) rowsNonzero
  refine ⟨fun yes => ?_,?_⟩
  · exact windowDecision_gives_partition d motion n rows g agree inverse nz regular gaps yes
  · rintro ⟨A,B,conA,conB,_,_,regA,regB,cover,disjoint,transport⟩
    exact partition_gives_windowDecision d motion n rows g agree inverse nz gaps
      conA conB regA regB cover disjoint transport

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode

set_option maxHeartbeats 850000 in
theorem fixed_rotation_test_correct (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (code : RotationPlacement) (rows : Rows) (unit : ‖evalCoefficient code.1 code.2.1‖ = 1)
    (notIdentity : evalCoefficient code.1 code.2.1 ≠ 1)
    (finitePeriod : (∃ k : ℕ, 0 < k ∧ evalCoefficient code.1 code.2.1 ^ k = 1) ↔
        evalCoefficient code.1 code.2.1 ^ 8 = 1)
    (rowsNonzero : ∀ r ∈ rows, (rowConstraint code.1 r).1 ≠ 0)
    (regular : closure (interior (closedCodePolygon code.1 rows)) = closedCodePolygon code.1 rows) :
    fixedRotationTest H (rows,code) = true ↔
      RegularSplit (interpretedRotation code unit) (closedCodePolygon code.1 rows) := by
  let d := code.1
  let w := code.2.1
  let f := placeRotation code
  let g := interpretedRotation code unit
  let u := codedRotationUnit code unit
  let q := shortRotationPeriod (d,f)
  let center := fieldPoint d (offsetCenter (d,w,f.1.2.2,f.2.2.2))
  let h := centeredPlaneChart (planeAsComplex center)
  let P := closedCodePolygon d rows
  have agree : evalMotion d f = g := interpretedRotation_agrees code unit
  have inv : evalMotion d (transposeInverse d f) = g.symm := interpretedRotation_inverse code unit
  have turn (z : Plane) :
      planeAsComplex (g z) = planeAsComplex center + (u:ℂ)*(planeAsComplex z-planeAsComplex center) :=
    interpretedRotation_center code unit notIdentity z
  have aligned (z : Plane) : h (g z) = (u:ℂ)*h z := by
    simp only [h,centeredPlaneChart_apply,turn,add_sub_cancel_left]
  have orderEq : orderOf g.toEquiv = orderOf u :=
    orderOf_eq_orderOf_iff.mpr (conjugated_rotation_power h g u aligned)
  have qEq : q = orderOf u := by
    refine (shortRotationPeriod_correct d f g.toEquiv agree ?_).trans orderEq
    rw [orderEq]
    by_cases zero : orderOf u = 0
    · exact Or.inl zero
    refine Or.inr (orderOf_dvd_of_pow_eq_one ?_)
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_one]
    apply finitePeriod.mp
    refine ⟨_,Nat.pos_of_ne_zero zero,?_⟩
    change (u:ℂ)^orderOf u = 1
    rw [← Circle.coe_pow,pow_orderOf_eq_one,Circle.coe_one]
  have notOne : q ≠ 1 := by
    rw [qEq,ne_eq,orderOf_eq_one_iff]
    exact fun e => notIdentity (show (u:ℂ) = 1 by rw [e,Circle.coe_one])
  have reject : ((coefficientEq d w.1 oneCoeff && coefficientEq d w.2 zeroCoeff) || q == 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    change _ = true at yes
    rw [Bool.or_eq_true,Bool.and_eq_true,coefficientEq_correct,coefficientEq_correct,beq_iff_eq] at yes
    rcases yes with ⟨re,im⟩ | one
    · exact notIdentity (Complex.ext (re.trans (_root_.Polygon.CodedMotion.one_coeff d)) (im.trans (model d).zero_correct))
    · exact notOne one
  let n := H (d,absCoefficient d w.2,(natRat 4,zeroRat))
  have formula : fixedRotationTest H (rows,code) =
      (bif q == 0 then
        bif pointStrict (d,offsetCenter (d,w,f.1.2.2,f.2.2.2),rows) then false else
          windowDecision (d,f,n,rows)
        else periodicFixedDecision (d,f,q,rows)) := by
    rcases code with ⟨d,u,a,b⟩
    unfold fixedRotationTest
    dsimp only
    rw [reject,Bool.cond_false]
  rw [formula]
  by_cases zero : q = 0
  · have qs : (q == 0) = true := beq_iff_eq.mpr zero
    rw [qs,Bool.cond_true]
    have noOrder := orderOf_eq_zero_iff'.mp (qEq.symm.trans zero)
    have nonzeroY : (u:ℂ).im ≠ 0 := by
      intro eq
      have invU : u⁻¹ = u := Circle.ext (by rw [Circle.coe_inv_eq_conj,Complex.conj_eq_iff_im.mpr eq])
      exact noOrder 2 (by decide) (by rw [pow_two]; exact (congrArg (u * ·) invU.symm).trans (mul_inv_cancel u))
    by_cases interiorCenter : center ∈ interior P
    · have test : pointStrict (d,offsetCenter (d,w,f.1.2.2,f.2.2.2),rows) = true :=
        (pointStrict_correct d _ rows rowsNonzero).mpr interiorCenter
      rw [test,Bool.cond_true]
      constructor
      · intro no
        exact (Bool.false_ne_true no).elim
      · intro split
        let G := (planeAsComplex.symm.trans g).trans planeAsComplex
        let Q := planeAsComplex '' P
        have interiorC : planeAsComplex center ∈ interior Q := by
          rw [← planeAsComplex.image_interior]
          exact mem_image_of_mem planeAsComplex interiorCenter
        have formulaG (z : ℂ) : G z = planeAsComplex center + (u:ℂ)*(z-planeAsComplex center) := by
          change planeAsComplex (g (planeAsComplex.symm z)) = _
          rw [turn,planeAsComplex.apply_symm_apply]
        obtain ⟨A,B,_,_,_,_,regA,regB,covers,disjoint,move⟩ :=
          regularSplit_transport planeAsComplex g P split
        exact (infinite_rotation_center_not_interior u noOrder G (planeAsComplex center)
          formulaG move covers regA regB disjoint interiorC).elim
    · have test : pointStrict (d,offsetCenter (d,w,f.1.2.2,f.2.2.2),rows) = false :=
        Bool.eq_false_iff.mpr (fun yes => interiorCenter ((pointStrict_correct d _ rows rowsNonzero).mp yes))
      rw [test,Bool.cond_false]
      have valueFour : value d (natRat 4,zeroRat) = 4 := by
        simp [value,Quadratic.value,ratPair,natRat_correct,show zeroRat = natRat 0 by rfl]
      have magnitude : value d (absCoefficient d w.2) = |(u:ℂ).im| := absCoefficient_correct _ _
      have enough := effective (d,absCoefficient d w.2,(natRat 4,zeroRat))
        (by rw [magnitude]; exact abs_pos.mpr nonzeroY)
      change value d (natRat 4,zeroRat) < (n:ℝ)*value d (absCoefficient d w.2) at enough
      rw [magnitude,valueFour] at enough
      exact exterior_coded_rotation_correct d f rows g agree inv rowsNonzero regular (u:ℂ) unit center
        turn interiorCenter n enough
  · have qs : (q == 0) = false := Bool.eq_false_iff.mpr (fun h => zero (beq_iff_eq.mp h))
    rw [qs,Bool.cond_false]
    exact exact_finite_rotation_decided d f rows g agree inv rowsNonzero regular u (planeAsComplex center)
      turn q qEq.symm (Nat.pos_of_ne_zero zero)

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set PolygonBase QuadraticCode
open scoped ComplexConjugate

private theorem placed_rotation_sees_unit (vertices : List RatPointCode) (code : RotationPlacement)
    (inList : code ∈ rotations vertices) :
    ‖evalCoefficient code.1 code.2.1‖ = 1 ∧
     ((∃ k : ℕ, 0 < k ∧ evalCoefficient code.1 code.2.1^k = 1) ↔ evalCoefficient code.1 code.2.1^8 = 1) := by
  obtain ⟨a,ha,b,hb,p,_,q,_,rfl⟩ := (by
    simpa only [rotations,List.mem_flatMap,List.mem_map] using inList :
      ∃ a ∈ distinctDirections vertices, ∃ b ∈ distinctDirections vertices,
        ∃ p ∈ vertices, ∃ q ∈ vertices,
          ((rayCoefficient a b).1,(rayCoefficient a b).2,p,q) = code)
  have ap := distinct_direction_nonzero vertices ha
  have bp := distinct_direction_nonzero vertices hb
  exact ⟨ray_coefficient_unit a b ap bp,by rw [rayCoefficient_correct a b ap bp]; exact rotation_can_be_checked _ _ ap bp⟩


private theorem codedSplit (d : ℕ) {v : List RatPointCode} (full : fullHull v = true) (g : ℂ ≃ₜ ℂ) :
    RegularSplit ((planeAsComplex.trans g).trans planeAsComplex.symm) (closedCodePolygon d (supportRows v)) ↔
      RegularSplit g (convexHull ℝ (complexPoint '' {p | p ∈ v})) := by
  rw [← supported_hull_identity v d full]
  let h := planeAsComplex
  let f := (h.trans g).trans h.symm
  let P := closedCodePolygon d (supportRows v)
  constructor
  · have eq : (h.symm.trans f).trans h = g := by
      ext x
      change h (h.symm (g (h (h.symm x)))) = g x
      simp
    intro split
    exact eq ▸ regularSplit_transport h f P split
  · intro split
    have back := regularSplit_transport h.symm g (h '' P) split
    have eq : h.symm '' (h '' P) = P := h.toEquiv.symm_image_image P
    rwa [eq] at back

theorem rotation_search_sound (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (vertices : List RatPointCode) (full : fullHull vertices = true)
    (code : RotationPlacement) (inList : code ∈ rotations vertices)
    (pass : fixedRotationTest H (supportRows vertices,code) = true) :
    ∃ g : ℂ ≃ᵢ ℂ, RegularSplit g.toHomeomorph
      (convexHull ℝ (complexPoint '' {v | v ∈ vertices})) := by
  obtain ⟨unit,finite⟩ := placed_rotation_sees_unit vertices code inList
  let d := code.1
  let u := code.2.1
  have different : evalCoefficient d u ≠ 1 := by
    intro eq
    have real := congrArg Complex.re eq
    have imag := congrArg Complex.im eq
    change value d u.1 = 1 at real
    change value d u.2 = 0 at imag
    have reTest := (coefficientEq_correct d u.1 oneCoeff).mpr (real.trans (_root_.Polygon.CodedMotion.one_coeff d).symm)
    have imTest := (coefficientEq_correct d u.2 zeroCoeff).mpr (imag.trans (model d).zero_correct.symm)
    rcases code with ⟨d,u,p,q⟩
    unfold fixedRotationTest at pass
    simp only at pass
    rw [reTest,imTest,Bool.and_self,Bool.true_or,Bool.cond_true] at pass
    exact Bool.false_ne_true pass
  have split := (fixed_rotation_test_correct H effective code (supportRows vertices) unit different finite
    (supported_rows_nonzero d vertices) (full_support_hull_regular d vertices full)).mp pass
  let g := directMotion (codedRotationUnit code unit) (codedRotationOffset code)
  exact ⟨g,(codedSplit d full g.toHomeomorph).mp split⟩

theorem rotation_search_complete (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (vertices : List RatPointCode) (full : fullHull vertices = true)
    (g : ℂ ≃ₜ ℂ) (u c : ℂ) (unit : ‖u‖=1) (different : u≠1)
    (turn : ∀ z, g z = c+u*(z-c))
    (split : RegularSplit g (convexHull ℝ (complexPoint '' {v | v ∈ vertices}))) :
    ∃ code ∈ rotations vertices, fixedRotationTest H (supportRows vertices,code) = true := by
  obtain ⟨code,member,coefficient,motion⟩ :=
    finite_rotation_candidates_cover vertices full g u c unit different turn split
  have nc := coefficient.symm ▸ different
  have nu : ‖evalCoefficient code.1 code.2.1‖=1 := by rwa [coefficient]
  let f := interpretedRotation code nu
  have same : (planeAsComplex.trans g).trans planeAsComplex.symm = f := by
    apply Homeomorph.ext
    intro x
    apply planeAsComplex.injective
    change planeAsComplex (planeAsComplex.symm (g (planeAsComplex x))) = planeAsComplex (f x)
    rw [planeAsComplex.apply_symm_apply,← motion,interpretedRotation_agrees code nu]
  have transported := (codedSplit code.1 full g).mpr split
  rw [same] at transported
  have finite := (placed_rotation_sees_unit vertices code member).2
  exact ⟨code,member,(fixed_rotation_test_correct H effective code (supportRows vertices) nu nc finite
    (supported_rows_nonzero code.1 vertices) (full_support_hull_regular code.1 vertices full)).mpr transported⟩

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Complex PolygonBase QuadraticCode
open scoped ComplexConjugate

noncomputable def interpretedReverse (d : ℕ) (u : FieldPoint) (f : Motion)
    (unit : ‖evalCoefficient d u‖=1) : Plane ≃ₜ Plane :=
  (planeAsComplex.trans
    (reversingMotion ⟨evalCoefficient d u,by change dist (evalCoefficient d u) 0 = 1; rwa [dist_zero_right]⟩
      (evalCoefficient d (f.1.2.2,f.2.2.2))).toHomeomorph).trans planeAsComplex.symm

theorem interpretedReverse_formula (d : ℕ) (u : FieldPoint) (f : Motion)
    (unit : ‖evalCoefficient d u‖=1) (x : Plane) :
    planeAsComplex (interpretedReverse d u f unit x) =
      evalCoefficient d u * conj (planeAsComplex x) + evalCoefficient d (f.1.2.2,f.2.2.2) := by
  let U : Circle := ⟨evalCoefficient d u,by change dist (evalCoefficient d u) 0 = 1; rwa [dist_zero_right]⟩
  change planeAsComplex (planeAsComplex.symm
    (reversingMotion U (evalCoefficient d (f.1.2.2,f.2.2.2)) (planeAsComplex x))) = _
  rw [planeAsComplex.apply_symm_apply,reversingMotion_apply]

theorem interpretedReverse_agrees (d : ℕ) (u : FieldPoint) (f : Motion)
    (unit : ‖evalCoefficient d u‖=1) (form : f = affineReflect u (f.1.2.2,f.2.2.2)) :
    evalMotion d f = interpretedReverse d u f unit := by
  funext x
  apply planeAsComplex.injective
  rw [interpretedReverse_formula]
  have eval := affineReflect_correct d u (f.1.2.2,f.2.2.2) x
  change (⟨(evalMotion d f x).1,(evalMotion d f x).2⟩ : ℂ) = _
  conv_lhs => rw [form]
  exact eval

theorem interpretedReverse_inverse (d : ℕ) (u : FieldPoint) (f : Motion)
    (unit : ‖evalCoefficient d u‖=1) (form : f = affineReflect u (f.1.2.2,f.2.2.2)) :
    evalMotion d (transposeInverse d f) = (interpretedReverse d u f unit).symm := by
  have norm : value d u.1^2+value d u.2^2=1 := by
    have h := Complex.sq_norm (evalCoefficient d u)
    rw [unit,one_pow] at h
    simpa only [Complex.normSq_apply,evalCoefficient,pow_two] using h.symm
  funext x
  apply (interpretedReverse d u f unit).injective
  rw [(interpretedReverse d u f unit).apply_symm_apply,← interpretedReverse_agrees d u f unit form]
  apply transposeInverse_correct
  · conv_lhs => rw [form]
    exact norm
  · conv_lhs => rw [form]
    change value d u.2^2+value d (negate u.1)^2=1
    rw [value_negate,neg_sq,add_comm]
    exact norm
  · conv_lhs => rw [form]
    change value d u.1*value d u.2+value d u.2*value d (negate u.1)=0
    rw [value_negate]
    ring

theorem reverse_double_step (d : ℕ) (u : FieldPoint) (f : Motion) (unit : ‖evalCoefficient d u‖=1)
    (form : f = affineReflect u (f.1.2.2,f.2.2.2)) :
    let g := interpretedReverse d u f unit
    let squared := composeMotion d f f
    let t := fieldPoint d (squared.1.2.2,squared.2.2.2)
    ∀ x, g (g x) = x + t := by
  let b := evalCoefficient d (f.1.2.2,f.2.2.2)
  let z := evalCoefficient d u
  let g := interpretedReverse d u f unit
  let squared := composeMotion d f f
  let t := fieldPoint d (squared.1.2.2,squared.2.2.2)
  have norm : z * conj z = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,show ‖z‖=1 from unit,one_pow,Complex.ofReal_one]
  have double (x : Plane) : planeAsComplex (g (g x)) = planeAsComplex x + (z*conj b+b) := by
    rw [interpretedReverse_formula,interpretedReverse_formula]
    change z * conj (z * conj (planeAsComplex x) + b) + b = _
    rw [map_add,map_mul,Complex.conj_conj,mul_add,← mul_assoc,norm,one_mul]
    ring
  have eq : t = g (g 0) := by
    have agree : evalMotion d f = g := interpretedReverse_agrees d u f unit form
    rw [← agree,← composeMotion_correct]
    apply Prod.ext <;> simp [t,fieldPoint,evalMotion,evalForm,squared]
  change ∀ x : Plane, g (g x) = x + t
  intro x
  apply planeAsComplex.injective
  rw [double]
  have atZero := double 0
  rw [← eq] at atZero
  simp only [planeAsComplex_apply,Prod.fst_zero,Prod.snd_zero,show (⟨0,0⟩:ℂ) = 0 from rfl,zero_add] at atZero
  rw [← atZero]
  apply Complex.ext <;> simp [planeAsComplex_apply]

end Polygon.CodedMotion

namespace Polygon

open Set

theorem symmetric_halfspaces_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (g : E ≃ₜ E) (f : E →L[ℝ] ℝ) (c : ℝ)
    (surjective : Function.Surjective f) (convexP : Convex ℝ P) (closedP : IsClosed P)
    (full : (interior P).Nonempty) (preserve : g '' P = P)
    (flip : ∀ x, f (g x) = 2*c - f x) :
    ∃ A B : Set E,
      (IsConnected A ∧ (interior A).Nonempty ∧ closure (interior A) = A) ∧
      (IsConnected B ∧ (interior B).Nonempty ∧ closure (interior B) = B) ∧
      A ∪ B = P ∧ Disjoint (interior A) (interior B) ∧ g '' A = B := by
  let A := P ∩ f ⁻¹' Ici c
  let B := P ∩ f ⁻¹' Iic c
  have interiorA : interior A = interior P ∩ (f ⁻¹' Ioi c) := by
    rw [interior_inter,← (f.isOpenMap surjective).preimage_interior_eq_interior_preimage f.continuous,
      interior_Ici]
  have interiorB : interior B = interior P ∩ (f ⁻¹' Iio c) := by
    rw [interior_inter,← (f.isOpenMap surjective).preimage_interior_eq_interior_preimage f.continuous,
      interior_Iic]
  have mapsInterior : g '' interior P = interior P := by rw [g.image_interior,preserve]
  have containsPositive : (interior A).Nonempty := by
    obtain ⟨x,hx⟩ := full
    rw [interiorA]
    by_cases above : c < f x
    · exact ⟨x,hx,above⟩
    · by_cases below : f x < c
      · exact ⟨g x,mapsInterior ▸ mem_image_of_mem g hx,by
          change c < f (g x)
          rw [flip]
          linarith⟩
      · have eq : f x = c := le_antisymm (le_of_not_gt above) (le_of_not_gt below)
        have openImage := f.isOpenMap surjective (interior P) isOpen_interior
        have atC : c ∈ f '' interior P := ⟨x,hx,eq⟩
        obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp openImage c atC
        have point : c+δ/2 ∈ Metric.ball c δ := by
          rw [Metric.mem_ball,Real.dist_eq]
          rw [show c+δ/2-c = δ/2 by ring,abs_of_pos (by linarith)]
          linarith
        obtain ⟨y,hy,fy⟩ := ball point
        exact ⟨y,hy,by change c < f y; linarith⟩
  have containsNegative : (interior B).Nonempty := by
    obtain ⟨x,hx⟩ := containsPositive
    rw [interiorA] at hx
    rw [interiorB]
    refine ⟨g x,mapsInterior ▸ mem_image_of_mem g hx.1,?_⟩
    change f (g x) < c
    have hh : c < f x := hx.2
    rw [flip]
    linarith
  have mapsP (x : E) : g x ∈ P ↔ x ∈ P := by
    rw [← show (g x ∈ g '' P) = (g x ∈ P) by rw [preserve]]
    simp
  have convA : Convex ℝ A := convexP.inter ((convex_Ici c).linear_preimage f.toLinearMap)
  have convB : Convex ℝ B := convexP.inter ((convex_Iic c).linear_preimage f.toLinearMap)
  have clA : IsClosed A := closedP.inter (isClosed_Ici.preimage f.continuous)
  have clB : IsClosed B := closedP.inter (isClosed_Iic.preimage f.continuous)
  refine ⟨A,B,⟨convA.isConnected (containsPositive.mono interior_subset),containsPositive,?_⟩,
    ⟨convB.isConnected (containsNegative.mono interior_subset),containsNegative,?_⟩,?_,?_,?_⟩
  · rw [convA.closure_interior_eq_closure_of_nonempty_interior containsPositive,clA.closure_eq]
  · rw [convB.closure_interior_eq_closure_of_nonempty_interior containsNegative,clB.closure_eq]
  · ext x
    change (x ∈ P ∧ c ≤ f x) ∨ (x ∈ P ∧ f x ≤ c) ↔ x ∈ P
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total c (f x)).elim (fun lo => Or.inl ⟨h,lo⟩) (fun hi => Or.inr ⟨h,hi⟩)⟩
  · rw [interiorA,interiorB,Set.disjoint_left]
    rintro x ⟨_,h1⟩ ⟨_,h2⟩
    change c < f x at h1
    change f x < c at h2
    exact not_lt_of_ge (le_of_lt h2) h1
  · ext x
    obtain ⟨y,rfl⟩ := g.surjective x
    simp only [Set.mem_image, g.injective.eq_iff, exists_eq_right]
    change (y ∈ P ∧ c ≤ f y) ↔ g y ∈ P ∧ f (g y) ≤ c
    rw [mapsP,flip]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

end Polygon

namespace Polygon

open Set Complex
open scoped ComplexConjugate

theorem involution_preserves_cover {X : Type*} (g : X → X) (two : Function.Involutive g)
    {A B P : Set X} (cover : A ∪ B = P) (move : g '' A = B) : g '' P = P := by
  have other : g '' B = A := by
    rw [← move,image_image]
    have eq : (g ∘ g) = id := funext two
    change (g ∘ g) '' A = A
    rw [eq,image_id]
  rw [← cover,image_union,move,other,union_comm]

theorem reversing_symmetry_splits {P : Set ℂ} (g : ℂ ≃ₜ ℂ) (u b : ℂ) (unit : ‖u‖=1)
    (formula : ∀ z, g z = u * conj z+b) (convex : Convex ℝ P) (closed : IsClosed P)
    (full : (interior P).Nonempty) (preserve : g '' P = P) : RegularSplit g P := by
  have normUnit : u*conj u = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,unit,one_pow,Complex.ofReal_one]
  obtain ⟨n,normalNZ,flipped⟩ : ∃ n : ℂ, n ≠ 0 ∧ u*conj n = -n := by
    by_cases same : u = 1
    · exact ⟨I,I_ne_zero,by simp [same]⟩
    · refine ⟨1-u,sub_ne_zero.mpr (Ne.symm same),?_⟩
      rw [map_sub,map_one,mul_sub,mul_one,normUnit]
      ring
  let f : ℂ →L[ℝ] ℝ := n.re • Complex.reCLM + n.im • Complex.imCLM
  have f_apply (z : ℂ) : f z = (conj n*z).re := by
    simp [f,Complex.mul_re]
  have surjective : Function.Surjective f := by
    have nonzero : f n ≠ 0 := by
      rw [f_apply,mul_comm,Complex.mul_conj,Complex.ofReal_re]
      exact mt Complex.normSq_eq_zero.mp normalNZ
    intro t
    exact ⟨(t/f n) • n,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero]⟩
  have flip (z : ℂ) : f (g z) = 2*(f b/2)-f z := by
    rw [formula,map_add,f_apply (u*conj z),← mul_assoc,mul_comm (conj n),flipped,neg_mul,neg_re,f_apply z]
    have conjEq : (n*conj z).re = (conj n*z).re := by
      rw [show n*conj z = conj (conj n*z) by simp]
      exact Complex.conj_re _
    rw [conjEq]
    ring
  obtain ⟨A,B,⟨ca,pa,ra⟩,⟨cb,pb,rb⟩,cover,disjoint,move⟩ :=
    symmetric_halfspaces_split g f (f b/2) surjective convex closed full preserve flip
  exact ⟨A,B,ca,cb,pa,pb,ra,rb,cover,disjoint,move⟩

end Polygon

namespace Polygon

open Set PolygonBase

theorem doubled_drift_two_sided_gaps {X : Type*} (g : Equiv.Perm X) {P : Set X} (f : X → ℝ)
    (a B : ℝ) (step : ∀ x, f (g (g x)) = f x+a)
    (bounded : ∀ x ∈ P, |f x| ≤ B)
    (x : X) (inside : x ∈ P) (n : ℕ) (large : 2*B < (n:ℝ)*|a|) :
    false ∈ readPast (orbitOccupancy g P x) 0 (2*n) ∧
      false ∈ readFuture (orbitOccupancy g P x) 0 (2*n) := by
  have escape (h : Equiv.Perm X) (s : ℝ) (oneStep : ∀ z, f (h (h z)) = f z+s)
      (stepSize : |s| = |a|) : (h^(2*n)) x ∉ P := by
    let T := fun z => h (h z)
    have iterate (k : ℕ) : f (T^[k] x) = f x + (k:ℝ)*s := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', show f (T (T^[k] x)) = f (T^[k] x) + s from oneStep _,
          ih, Nat.cast_succ]
        ring
    have sq : T = (h^2 : Equiv.Perm X) := by ext z; rw [pow_two]; rfl
    have power : f ((h^(2*n)) x) = f x + (n:ℝ)*s := by
      rw [pow_mul,Equiv.Perm.coe_pow,← sq]
      exact iterate n
    intro endpoint
    have short := (abs_sub _ _).trans (add_le_add (bounded _ endpoint) (bounded _ inside))
    rw [power,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),stepSize] at short
    linarith only [short,large]
  have future := escape g a step rfl
  have past := escape g.symm (-a) (fun z => by
    have h := step (g.symm (g.symm z))
    simp only [g.apply_symm_apply] at h
    linarith) (abs_neg a)
  have positive : 0 < n := by
    by_contra! h
    have eq := Nat.eq_zero_of_le_zero h
    exact future (by simpa [eq] using inside)
  let j := 2*n-1
  have index : j ∈ List.range (2*n) := List.mem_range.mpr (by dsimp [j]; omega)
  have eq : ((j:ℕ):ℤ)+1 = ((2*n:ℕ):ℤ) := by dsimp [j]; omega
  constructor <;> refine List.mem_map.mpr ⟨j,index,?_⟩ <;> rw [eq] <;>
    apply Bool.eq_false_iff.mpr <;> change ¬ orbitOccupancy g P x _ = true <;>
    rw [occupancy_true] <;> unfold orbitPoint
  · rw [zero_sub,zpow_neg,zpow_natCast,← inv_pow]
    exact past
  · simpa only [zero_add,zpow_natCast] using future

end Polygon

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode
open scoped ComplexConjugate

theorem fixed_reversing_test_correct (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (d : ℕ) (u : FieldPoint) (f : Motion) (v : List RatPointCode) (full : fullHull v = true)
    (unit : ‖evalCoefficient d u‖=1) (form : f = affineReflect u (f.1.2.2,f.2.2.2)) :
    fixedReversingTest H vertexDiameterBound (supportRows v,v,d,f) = true ↔
      RegularSplit (interpretedReverse d u f unit) (closedCodePolygon d (supportRows v)) := by
  let rows := supportRows v
  let g := interpretedReverse d u f unit
  let P := closedCodePolygon d rows
  let Q := convexHull ℝ (complexPoint '' {x | x ∈ v})
  let b := evalCoefficient d (f.1.2.2,f.2.2.2)
  let w := evalCoefficient d u
  let W : Circle := ⟨w,by change dist w 0 = 1; rwa [dist_zero_right]⟩
  let G := reversingMotion W b
  have image : planeAsComplex '' P = Q := supported_hull_identity v d full
  have agree : evalMotion d f = g := interpretedReverse_agrees d u f unit form
  have inverse : evalMotion d (transposeInverse d f) = g.symm := interpretedReverse_inverse d u f unit form
  have horiz (x : Plane) : planeAsComplex (g x) = G (planeAsComplex x) := by
    rw [interpretedReverse_formula,reversingMotion_apply]
  have pulls (S : Set Plane) : planeAsComplex '' (g '' S) = G '' (planeAsComplex '' S) := by
    rw [image_image,image_image]
    congr 1
  have recover : planeAsComplex.symm '' Q = P := by
    rw [← image,image_image]
    have eq : (fun x : Plane => planeAsComplex.symm (planeAsComplex x)) = id :=
      funext planeAsComplex.symm_apply_apply
    rw [eq,image_id]
  have realPoint (x : RatPointCode) :
      planeAsComplex (fieldPoint d (pointToField x)) = complexPoint x := by
    have zero : RationalCode.value zeroRat = 0 := by simp [zeroRat,RationalCode.value]
    apply Complex.ext <;>
      simp [fieldPoint,pointToField,planeAsComplex_apply,complexPoint,complexRat,
        Complex.mul_re,Complex.mul_im,decodeRatPoint,value,Quadratic.value,ratPair,zero]
  have regular : closure (interior P) = P := full_support_hull_regular d v full
  unfold fixedReversingTest
  dsimp only
  by_cases period : testsPeriod (d,f) 2 = true
  · rw [period,Bool.cond_true]
    have twice : g.toEquiv^2 = 1 := (testsPeriod_correct d f g.toEquiv agree 2).mp period
    have involutive : Function.Involutive g := by
      intro x
      have atPoint := congrArg (fun h : Equiv.Perm Plane => h x) twice
      simp only [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at atPoint
      exact atPoint
    have first : sendsVerticesInside (rows,v,d,f) = true ↔ ∀ p ∈ v, G (complexPoint p) ∈ Q := by
      simp only [sendsVerticesInside,List.all_eq_true,pointWeak_correct,applyMotionCode_correct,agree]
      have formula (p : RatPointCode) : planeAsComplex (g (fieldPoint d (pointToField p))) = G (complexPoint p) := by
        rw [horiz,realPoint]
      simp only [← formula,← image,planeAsComplex.injective.mem_set_image]
      rfl
    have maps (points : ∀ p ∈ v, G (complexPoint p) ∈ Q) : g '' P = P := by
      let affine := G.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
      have convexImage := affine.image_convexHull (complexPoint '' {x | x ∈ v})
      have affineFn : (affine : ℂ → ℂ) = G := by
        dsimp only [affine]
        rw [AffineEquiv.coe_toAffineMap,AffineIsometryEquiv.coe_toAffineEquiv,
          IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
      rw [affineFn] at convexImage
      have subsetQ : G '' Q ⊆ Q := by
        rw [convexImage]
        apply convexHull_min _ (convex_convexHull _ _)
        rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
        exact points p hp
      have inclusion : g '' P ⊆ P := by
        intro x hx
        have c := mem_image_of_mem planeAsComplex hx
        rw [pulls,image] at c
        have found := subsetQ c
        rwa [← image,planeAsComplex.injective.mem_set_image] at found
      exact inclusion.antisymm fun x hx => ⟨g x,inclusion (mem_image_of_mem g hx),involutive x⟩
    rw [first]
    constructor
    · intro yes
      have symmetric := maps yes
      have stable : G '' Q = Q := by rw [← image,← pulls,symmetric]
      have finite : (complexPoint '' {x | x ∈ v}).Finite := Set.Finite.image _ (List.finite_toSet v)
      have compact : IsCompact Q := Set.Finite.isCompact_convexHull (𝕜 := ℝ) finite
      have split := reversing_symmetry_splits G.toHomeomorph w b unit (reversingMotion_apply W b)
        (convex_convexHull _ _) compact.isClosed ((fullHull_correct v).mp full) stable
      have back := regularSplit_transport planeAsComplex.symm G.toHomeomorph Q split
      have eq : (planeAsComplex.symm.symm.trans G.toHomeomorph).trans planeAsComplex.symm = g := rfl
      rwa [eq,recover] at back
    · rintro ⟨A,B,_,_,_,_,_,_,cover,_,move⟩ p hp
      have stable := involution_preserves_cover g involutive cover move
      have symmetry : G '' Q = Q := by rw [← image,← pulls,stable]
      rw [← symmetry]
      exact mem_image_of_mem G (subset_convexHull _ _ ⟨p,hp,rfl⟩)
  · rw [Bool.eq_false_iff.mpr period,Bool.cond_false]
    let s := composeMotion d f f
    let a := motionDrift (d,f)
    let n := H (d,a,vertexDiameterBound v)
    let t := fieldPoint d (s.1.2.2,s.2.2.2)
    have double (x : Plane) : g (g x) = x+t := reverse_double_step d u f unit form x
    have nonzero : t ≠ 0 := by
      intro zero
      apply period
      apply (testsPeriod_correct d f g.toEquiv agree 2).mpr
      apply Equiv.ext
      intro x
      change g (g x) = x
      rw [double,zero,add_zero]
    have find : ∃ (F : Plane → ℝ), (∀ x, F (g (g x)) = F x+F t) ∧
        (∀ x ∈ P, |F x| ≤ (vertexBudget v:ℝ)) ∧ 0 < |F t| ∧ value d a = |F t| := by
      have both (x : Plane) (hx : x ∈ P) := by
        have inside := image ▸ mem_image_of_mem planeAsComplex hx
        exact hull_in_vertex_box v (planeAsComplex x) inside
      by_cases isZero : t.1 = 0
      · have second : t.2 ≠ 0 := fun ht => nonzero (Prod.ext isZero ht)
        refine ⟨Prod.snd,fun x => by rw [double]; rfl,fun x hx => (both x hx).2,
          abs_pos.mpr second,?_⟩
        have code : coefficientEq d s.1.2.2 zeroCoeff = true := (coefficientEq_correct _ _ _).mpr
          (isZero.trans (model d).zero_correct.symm)
        change value d (bif coefficientEq d s.1.2.2 zeroCoeff then absCoefficient d s.2.2.2
          else absCoefficient d s.1.2.2) = _
        rw [code,Bool.cond_true,absCoefficient_correct]
        rfl
      · refine ⟨Prod.fst,fun x => by rw [double]; rfl,fun x hx => (both x hx).1,
          abs_pos.mpr isZero,?_⟩
        have code : coefficientEq d s.1.2.2 zeroCoeff = false := Bool.eq_false_iff.mpr
          (fun yes => isZero (((coefficientEq_correct _ _ _).mp yes).trans (model d).zero_correct))
        change value d (bif coefficientEq d s.1.2.2 zeroCoeff then absCoefficient d s.2.2.2
          else absCoefficient d s.1.2.2) = _
        rw [code,Bool.cond_false,absCoefficient_correct]
        rfl
    obtain ⟨coord,step,box,pos,valueA⟩ := find
    have enough := effective (d,a,vertexDiameterBound v) (by rw [valueA]; exact pos)
    change value d (vertexDiameterBound v) < (n:ℝ)*value d a at enough
    rw [valueA,vertexDiameterBound_value] at enough
    have gaps (x : Plane) (hx : x ∈ P ∩ windowGeneric (d,f,2*n,rows)) :=
      doubled_drift_two_sided_gaps g.toEquiv coord (coord t) (vertexBudget v:ℝ) step box x hx.1 n enough
    have nz := nonzero_windowRows d f (2*n) rows (agree.symm ▸ g.surjective)
      (inverse.symm ▸ g.symm.surjective) (supported_rows_nonzero d v)
    refine ⟨fun yes => ?_,?_⟩
    · exact windowDecision_gives_partition d f (2*n) rows g agree inverse nz regular gaps yes
    · rintro ⟨A,B,connectA,connectB,_,_,regA,regB,cover,disjoint,move⟩
      exact partition_gives_windowDecision d f (2*n) rows g agree inverse nz gaps
        connectA connectB regA regB cover disjoint move

end Polygon.CodedMotion

namespace Polygon

open Set

abbrev SliceRow := ℝ × PlaneCoord

noncomputable def leftRows (rows : Finset SliceRow) := rows.filter fun row => row.1 < 0
noncomputable def rightRows (rows : Finset SliceRow) := rows.filter fun row => 0 < row.1

noncomputable def lineAt (row : SliceRow) (height : ℝ) : ℝ :=
  (-row.2.1 / row.1)*height + row.2.2 / row.1

noncomputable def leftSlice (rows : Finset SliceRow) (hasLeft : (leftRows rows).Nonempty)
    (height : ℝ) : ℝ := (leftRows rows).sup' hasLeft (lineAt · height)

noncomputable def rightSlice (rows : Finset SliceRow) (hasRight : (rightRows rows).Nonempty)
    (height : ℝ) : ℝ := (rightRows rows).inf' hasRight (lineAt · height)

def rowSlice (rows : Finset SliceRow) (height : ℝ) : Set ℝ :=
  {x | ∀ row ∈ rows, row.1*x + row.2.1*height ≤ row.2.2}

private theorem lineAt_div (r : SliceRow) (a0 : r.1 ≠ 0) (y : ℝ) :
    lineAt r y = (r.2.2-r.2.1*y)/r.1 := by
  unfold lineAt
  field_simp
  ring

theorem rowSlice_eq_interval (rows : Finset SliceRow)
    (hasLeft : (leftRows rows).Nonempty) (hasRight : (rightRows rows).Nonempty)
    (height : ℝ) (hasSlice : (rowSlice rows height).Nonempty) :
    rowSlice rows height = Icc (leftSlice rows hasLeft height) (rightSlice rows hasRight height) := by
  ext x
  change (∀ row ∈ rows, row.1*x + row.2.1*height ≤ row.2.2) ↔
    leftSlice rows hasLeft height ≤ x ∧ x ≤ rightSlice rows hasRight height
  simp only [leftSlice, rightSlice, Finset.sup'_le_iff, Finset.le_inf'_iff, leftRows, rightRows,
    Finset.mem_filter]
  constructor
  · intro inside
    constructor
    · rintro r ⟨hr, sign⟩
      rw [lineAt_div r sign.ne, div_le_iff_of_neg sign]
      linarith [inside r hr]
    · rintro r ⟨hr, sign⟩
      rw [lineAt_div r sign.ne', le_div_iff₀ sign]
      linarith [inside r hr]
  · rintro ⟨left,right⟩ r hr
    rcases lt_trichotomy r.1 0 with neg | zero | pos
    · have h := left r ⟨hr,neg⟩
      rw [lineAt_div r neg.ne, div_le_iff_of_neg neg] at h
      linarith
    · obtain ⟨z,hz⟩ := hasSlice
      have h := hz r hr
      simpa [zero] using h
    · have h := right r ⟨hr,pos⟩
      rw [lineAt_div r pos.ne', le_div_iff₀ pos] at h
      linarith

theorem leftSlice_continuous (rows : Finset SliceRow) (hasLeft : (leftRows rows).Nonempty) :
    Continuous (leftSlice rows hasLeft) :=
  Continuous.finset_sup'_apply hasLeft (fun r _ => by unfold lineAt; fun_prop)

theorem rightSlice_continuous (rows : Finset SliceRow) (hasRight : (rightRows rows).Nonempty) :
    Continuous (rightSlice rows hasRight) :=
  Continuous.finset_inf'_apply hasRight (fun r _ => by unfold lineAt; fun_prop)

theorem convex_projection_interval_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (convexP : Convex ℝ P) (full : (interior P).Nonempty)
    (f : E →L[ℝ] ℝ) (surjective : Function.Surjective f)
    {p q : E} (hp : p ∈ P) (hq : q ∈ P) (bounds : ∀ x ∈ P, f p ≤ f x ∧ f x ≤ f q) :
    f '' P = Icc (f p) (f q) ∧ f '' interior P = Ioo (f p) (f q) := by
  have imageP : f '' P = Icc (f p) (f q) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact bounds x hx
    · have cin := convexP.linear_image f.toLinearMap
      exact cin.ordConnected.out (mem_image_of_mem f hp) (mem_image_of_mem f hq)
  have strict : f '' interior P ⊆ Ioo (f p) (f q) := by
    have left := (f.isOpenMap surjective).image_interior_subset P
    rwa [imageP,interior_Icc] at left
  refine ⟨imageP,strict.antisymm ?_⟩
  obtain ⟨x,hx⟩ := full
  intro y hy
  have across (a : E) (ha : a ∈ P) (hy : y ∈ openSegment ℝ (f x) (f a)) :
      y ∈ f '' interior P := by
    have imageSegment := image_openSegment ℝ f.toLinearMap.toAffineMap x a
    change f '' openSegment ℝ x a = openSegment ℝ (f x) (f a) at imageSegment
    rw [← imageSegment] at hy
    obtain ⟨z,hz,map⟩ := hy
    exact ⟨z,convexP.openSegment_interior_self_subset_interior hx ha hz,map⟩
  rcases lt_trichotomy y (f x) with below | same | above
  · apply across p hp
    rw [openSegment_symm,openSegment_eq_Ioo (hy.1.trans below)]
    exact ⟨hy.1,below⟩
  · exact ⟨x,hx,same.symm⟩
  · apply across q hq
    rw [openSegment_eq_Ioo (above.trans hy.2)]
    exact ⟨above,hy.2⟩

theorem compact_polygon_projection_endpoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (finite : s.Finite) (nonempty : s.Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ p ∈ s, ∃ q ∈ s, ∀ x ∈ convexHull ℝ s, f p ≤ f x ∧ f x ≤ f q := by
  obtain ⟨p,hp,minimum⟩ := finite.isCompact.exists_isMinOn nonempty f.continuous.continuousOn
  obtain ⟨q,hq,maximum⟩ := finite.isCompact.exists_isMaxOn nonempty f.continuous.continuousOn
  refine ⟨p,hp,q,hq,?_⟩
  apply convexHull_min
  · intro x hx
    exact ⟨minimum hx,maximum hx⟩
  · exact (convex_Icc (f p) (f q)).linear_preimage f.toLinearMap

theorem interior_slice_strict_width {P : Set (PlaneCoord)} {y l r : ℝ}
    (point : y ∈ Prod.snd '' interior P) (slice : ∀ t : ℝ, (t,y) ∈ P ↔ t ∈ Icc l r) :
    l < r := by
  obtain ⟨⟨x,y⟩,inside,rfl⟩ := point
  obtain ⟨ε,positive,ball⟩ := Metric.isOpen_iff.mp isOpen_interior (x,y) inside
  have near : (x+ε/2,y) ∈ Metric.ball (x,y) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq]
    rw [show x+ε/2-x = ε/2 by ring,abs_of_pos (by positivity)]
    exact max_lt (by linarith) positive
  have first := (slice x).mp (interior_subset inside)
  have second := (slice (x+ε/2)).mp (interior_subset (ball near))
  linarith [first.1,second.2]

end Polygon

section
noncomputable section

namespace Polygon

open Set

private def flipHeight (reversing : Bool) (y : ℝ) : ℝ :=
  if reversing then -y else y

def motionView (reversing : Bool) (a : ℝ) (j : ℤ) : (PlaneCoord) ≃ₜ (PlaneCoord) where
  toFun p := (p.1 + (j : ℝ)*a, if j%2=0 then p.2 else flipHeight reversing p.2)
  invFun p := (p.1 - (j : ℝ)*a, if j%2=0 then p.2 else flipHeight reversing p.2)
  left_inv p := by cases reversing <;> by_cases h : j%2=0 <;> simp [h,flipHeight]
  right_inv p := by cases reversing <;> by_cases h : j%2=0 <;> simp [h,flipHeight]
  continuous_toFun := by cases reversing <;> by_cases h : j%2=0 <;>
    simp only [h,flipHeight,Bool.false_eq_true,if_true,if_false] <;> fun_prop
  continuous_invFun := by cases reversing <;> by_cases h : j%2=0 <;>
    simp only [h,flipHeight,Bool.false_eq_true,if_true,if_false] <;> fun_prop

theorem motionView_step (reversing : Bool) {a : ℝ} (g : (PlaneCoord) ≃ₜ (PlaneCoord))
    (formula : ∀ p, g p = (p.1+a,flipHeight reversing p.2)) (j : ℤ) (p : PlaneCoord) :
    motionView reversing a (j+1) p = g (motionView reversing a j p) := by
  rw [formula]
  apply Prod.ext
  · change p.1 + ((j+1 : ℤ) : ℝ)*a = p.1+(j : ℝ)*a+a
    push_cast
    ring
  · change (if (j+1)%2=0 then p.2 else flipHeight reversing p.2) = flipHeight reversing (if j%2=0 then p.2 else flipHeight reversing p.2)
    cases reversing
    · simp [flipHeight]
    · by_cases hj : j%2=0
      · rw [if_neg (show (j+1)%2 ≠ 0 by omega), if_pos hj]
      · rw [if_pos (show (j+1)%2 = 0 by omega), if_neg hj]
        simp [flipHeight]

theorem motionView_even (reversing : Bool) (a : ℝ) (j : ℤ) (p : PlaneCoord) :
    motionView reversing a (2*j) p = (p.1+(j : ℝ)*(2*a),p.2) := by
  apply Prod.ext
  · change p.1 + ((2*j : ℤ) : ℝ)*a = p.1+(j : ℝ)*(2*a)
    push_cast
    ring
  · change (if (2*j)%2=0 then p.2 else flipHeight reversing p.2) = p.2
    simp [show (2*j)%2=0 by omega]

theorem motionView_odd (reversing : Bool) (a : ℝ) (j : ℤ) (p : PlaneCoord) :
    motionView reversing a (2*j+1) p = (p.1+(j : ℝ)*(2*a)+a,flipHeight reversing p.2) := by
  apply Prod.ext
  · change p.1 + ((2*j+1 : ℤ) : ℝ)*a = p.1+(j : ℝ)*(2*a)+a
    push_cast
    ring
  · change (if (2*j+1)%2=0 then p.2 else flipHeight reversing p.2) = flipHeight reversing p.2
    simp

theorem motion_uniform_pair_window (reversing : Bool) {P : Set (PlaneCoord)} {a center bound : ℝ} (positive : 0 < a)
    (bounded : ∀ p ∈ P, |p.1| ≤ bound) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∀ z : PlaneCoord, |z.1-center| < 1 → ∀ j : ℤ,
      motionView reversing a (2*j) z ∈ P ∨ motionView reversing a (2*j+1) z ∈ P → j ∈ s := by
  have p : 0 < 2*a := by linarith
  obtain ⟨N, hn⟩ := exists_nat_gt ((bound+|center|+1+a)/(2*a))
  have large : bound+|center|+1+a < (N : ℝ)*(2*a) := (div_lt_iff₀ p).mp hn
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨s, by simp [s], ?_⟩
  intro z near j memberP
  have range : -bound-a ≤ z.1+(j : ℝ)*(2*a) ∧ z.1+(j : ℝ)*(2*a) ≤ bound+a := by
    rcases memberP with even | odd
    · have b := bounded _ even
      rw [motionView_even] at b
      obtain ⟨lo,hi⟩ := abs_le.mp b
      constructor <;> linarith
    · have b := bounded _ odd
      rw [motionView_odd] at b
      obtain ⟨lo,hi⟩ := abs_le.mp b
      constructor <;> linarith
  obtain ⟨loX,hiX⟩ := abs_lt.mp near
  have lo : -(N : ℤ) ≤ j := by
    by_contra! h
    have cast : -(N : ℝ) > (j : ℝ) := by exact_mod_cast h
    have b := mul_lt_mul_of_pos_right cast p
    linarith [range.1, le_abs_self center]
  have hi : j ≤ (N : ℤ) := by
    by_contra! h
    have cast : (N : ℝ) < (j : ℝ) := by exact_mod_cast h
    have b := mul_lt_mul_of_pos_right cast p
    linarith [range.2, neg_abs_le center]
  exact Finset.mem_Icc.mpr ⟨lo,hi⟩

def rowPlane (rows : Finset SliceRow) : Set (PlaneCoord) :=
  {p | p.1 ∈ rowSlice rows p.2}

theorem between_row_slice_endpoints_interior (rows : Finset SliceRow)
    {x y l r : ℝ} (interval : rowSlice rows y = Icc l r) (left : l < x) (right : x < r)
    (above : ∃ v > y, (rowSlice rows v).Nonempty)
    (below : ∃ v < y, (rowSlice rows v).Nonempty) :
    (x,y) ∈ interior (rowPlane rows) := by
  let neighborhoods (s : rows) : Set (PlaneCoord) :=
    if s.val.1=0 ∧ s.val.2.1=0 then univ else
      {p | s.val.1*p.1+s.val.2.1*p.2 < s.val.2.2}
  let O := ⋂ s : rows, neighborhoods s
  have openO : IsOpen O := isOpen_iInter_of_finite fun s => by
    unfold neighborhoods
    split
    · exact isOpen_univ
    · apply isOpen_lt _ continuous_const
      fun_prop
  have leftM : l ∈ rowSlice rows y := by rw [interval]; exact ⟨le_rfl,by linarith⟩
  have rightM : r ∈ rowSlice rows y := by rw [interval]; exact ⟨by linarith,le_rfl⟩
  have inO : (x,y) ∈ O := mem_iInter.mpr fun s => by
    by_cases trivial : s.val.1=0 ∧ s.val.2.1=0
    · simp [neighborhoods, trivial]
    simp only [neighborhoods,trivial,if_false,mem_ofPred_eq]
    rcases lt_trichotomy s.val.1 0 with h | h | h
    · have cutoff := leftM s.val s.property
      have less := mul_lt_mul_of_neg_left left h
      linarith
    · rcases lt_or_gt_of_ne (show s.val.2.1≠0 from fun b => trivial ⟨h,b⟩) with hn | hp
      · obtain ⟨v,hv,z,hz⟩ := below
        have cutoff := hz s.val s.property
        have less := mul_lt_mul_of_neg_left hv hn
        rw [h,zero_mul,zero_add] at cutoff ⊢
        linarith
      · obtain ⟨v,hv,z,hz⟩ := above
        have cutoff := hz s.val s.property
        have less := mul_lt_mul_of_pos_left hv hp
        rw [h,zero_mul,zero_add] at cutoff ⊢
        linarith
    · have cutoff := rightM s.val s.property
      have less := mul_lt_mul_of_pos_left right h
      linarith
  apply interior_maximal _ openO inO
  intro p hp s hs
  have good := mem_iInter.mp hp (⟨s,hs⟩ : rows)
  by_cases trivial : s.1=0 ∧ s.2.1=0
  · have ordinary := leftM s hs
    simpa [trivial.1,trivial.2] using ordinary
  · exact (show s.1*p.1+s.2.1*p.2 < s.2.2 by simpa [neighborhoods,trivial] using good).le

theorem sample_stable_glide_views {X I : Type*} [TopologicalSpace X] [Fintype I]
    {A B P N : Set X} (cover : A ∪ B = P) (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B)) (views : I → X ≃ₜ X)
    {x : X} (openN : IsOpen N) (near : x ∈ N)
    (stable : ∀ i, views i x ∈ interior P ∨ views i x ∉ P) :
    ∃ z ∈ N, ∀ i, views i z ∉ A ∩ B ∧ (views i z ∈ P ↔ views i x ∈ P) := by
  classical
  let regions i := views i ⁻¹' (if views i x ∈ P then interior P else Pᶜ)
  let W := N ∩ ⋂ i, regions i
  have closedP := cover ▸ closedA.union closedB
  have openW : IsOpen W := openN.inter (isOpen_iInter_of_finite fun i => by
    change IsOpen (views i ⁻¹' (if views i x ∈ P then interior P else Pᶜ))
    apply IsOpen.preimage (views i).continuous
    split
    · exact isOpen_interior
    · exact closedP.isOpen_compl)
  have xW : x ∈ W := ⟨near, mem_iInter.mpr fun i => by
    change views i x ∈ (if views i x ∈ P then interior P else Pᶜ)
    rcases stable i with inside | outside
    · rw [if_pos (interior_subset inside)]
      exact inside
    · simp [outside]⟩
  let list : List (X ≃ₜ X) := Finset.univ.toList.map views
  have dense := PolygonBase.dense_unambiguous closedA closedB disjoint list
  obtain ⟨z, gen, hz⟩ := dense.exists_mem_open openW ⟨x,xW⟩
  refine ⟨z,hz.1,fun i => ⟨gen _ ?_,?_⟩⟩
  · exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · have hh := mem_iInter.mp hz.2 i
    change views i z ∈ (if views i x ∈ P then interior P else Pᶜ) at hh
    by_cases h : views i x ∈ P
    · simp only [h,if_true,iff_true] at hh ⊢
      exact interior_subset hh
    · simpa [h] using hh

end Polygon
end

namespace Polygon

open Set

theorem rowPlane_convex (rows : Finset SliceRow) : Convex ℝ (rowPlane rows) := by
  intro p hp q hq a b ha hb sum r hr
  have first := mul_le_mul_of_nonneg_left (hp r hr) ha
  have second := mul_le_mul_of_nonneg_left (hq r hr) hb
  change r.1*(a*p.1+b*q.1)+r.2.1*(a*p.2+b*q.2) ≤ r.2.2
  nlinarith only [first,second,congrArg (fun t : ℝ => r.2.2*t) sum]

theorem rowPlane_bounded_has_sides (rows : Finset SliceRow) (nonempty : (rowPlane rows).Nonempty)
    (B : ℝ) (bound : ∀ x ∈ rowPlane rows, |x.1| ≤ B) :
    (leftRows rows).Nonempty ∧ (rightRows rows).Nonempty := by
  obtain ⟨x,hx⟩ := nonempty
  have bx := abs_le.mp (bound x hx)
  constructor
  · by_contra! none
    have sign (r : SliceRow) (hr : r ∈ rows) : 0 ≤ r.1 := by
      by_contra! negative
      have present : r ∈ leftRows rows := Finset.mem_filter.mpr ⟨hr,negative⟩
      rw [none] at present
      simp at present
    let y := (-B-1,x.2)
    have inside : y ∈ rowPlane rows := by
      intro r hr
      have le := mul_le_mul_of_nonneg_left (show -B-1 ≤ x.1 by linarith [bx.1]) (sign r hr)
      change r.1*(-B-1) + r.2.1*x.2 ≤ r.2.2
      linarith only [le,hx r hr]
    have bad := (abs_le.mp (bound y inside)).1
    change -B ≤ -B-1 at bad
    linarith
  · by_contra! none
    have sign (r : SliceRow) (hr : r ∈ rows) : r.1 ≤ 0 := by
      by_contra! positive
      have present : r ∈ rightRows rows := Finset.mem_filter.mpr ⟨hr,positive⟩
      rw [none] at present
      simp at present
    let y := (B+1,x.2)
    have inside : y ∈ rowPlane rows := by
      intro r hr
      have le := mul_le_mul_of_nonpos_left (show x.1 ≤ B+1 by linarith [bx.2]) (sign r hr)
      change r.1*(B+1) + r.2.1*x.2 ≤ r.2.2
      linarith only [le,hx r hr]
    have bad := (abs_le.mp (bound y inside)).2
    change B+1 ≤ B at bad
    linarith

theorem compact_full_row_polygon_data (rows : Finset SliceRow)
    (compact : IsCompact (rowPlane rows)) (full : (interior (rowPlane rows)).Nonempty) :
    ∃ hasLeft : (leftRows rows).Nonempty, ∃ hasRight : (rightRows rows).Nonempty,
      ∃ lo hi B : ℝ, lo < hi ∧
        (∀ x ∈ rowPlane rows, |x.1| ≤ B) ∧
        (∀ y, (rowSlice rows y).Nonempty ↔ y ∈ Icc lo hi) ∧
        (∀ y ∈ Ioo lo hi, leftSlice rows hasLeft y < rightSlice rows hasRight y) := by
  have inhabited := full.mono interior_subset
  obtain ⟨w,_,largest⟩ := compact.exists_isMaxOn inhabited continuous_fst.abs.continuousOn
  obtain ⟨hasLeft,hasRight⟩ := rowPlane_bounded_has_sides rows inhabited |w.1| largest
  obtain ⟨p,hp,lowest⟩ := compact.exists_isMinOn inhabited continuous_snd.continuousOn
  obtain ⟨q,hq,highest⟩ := compact.exists_isMaxOn inhabited continuous_snd.continuousOn
  let f : (PlaneCoord) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have onto : Function.Surjective f := fun y => ⟨(0,y),rfl⟩
  obtain ⟨closedProjection,openProjection⟩ :=
    convex_projection_interval_interior (rowPlane_convex rows) full f onto hp hq
      (fun x hx => ⟨lowest hx,highest hx⟩)
  have fullProj : (Ioo p.2 q.2).Nonempty := openProjection ▸ full.image f
  have strict := nonempty_Ioo.mp fullProj
  have covers (y : ℝ) : (rowSlice rows y).Nonempty ↔ y ∈ Icc p.2 q.2 := by
    change _ ↔ y ∈ Icc (f p) (f q)
    rw [← closedProjection]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(x,y),hx,rfl⟩
    · rintro ⟨⟨x,v⟩,hv,rfl⟩
      exact ⟨x,hv⟩
  refine ⟨hasLeft,hasRight,p.2,q.2,|w.1|,strict,largest,covers,?_⟩
  intro y hy
  have atHeight : y ∈ Prod.snd '' interior (rowPlane rows) := by
    change y ∈ f '' interior (rowPlane rows)
    rwa [openProjection]
  have intervals := rowSlice_eq_interval rows hasLeft hasRight y ((covers y).mpr ⟨hy.1.le,hy.2.le⟩)
  exact interior_slice_strict_width atHeight (fun x => show x ∈ rowSlice rows y ↔ _ by rw [intervals])

end Polygon

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode
open scoped ComplexConjugate

noncomputable def codedNormal (d : ℕ) (r : SignRow) : ℂ :=
  ⟨value d r.1,value d r.2.1⟩

theorem rational_support_normal (vertices : List RatPointCode) (r : SignRow)
    (hr : r ∈ supportRows vertices) (d : ℕ) :
    codedNormal d r = complexPoint (supportNormal r) := by
  obtain ⟨p,_,q,_,_,rfl⟩ := (mem_supportRows vertices r).mp hr
  apply Complex.ext <;>
    simp [codedNormal,supportRow,supportNormal,complexPoint,_root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint,_root_.Polygon.CodedMotion.liftRatSupportRows]

theorem rational_support_gap (vertices : List RatPointCode) (r : SignRow)
    (hr : r ∈ supportRows vertices) (d e : ℕ) (z : (PlaneCoord)) :
    rowGap d r z = rowGap e r z := by
  obtain ⟨p,_,q,_,_,rfl⟩ := (mem_supportRows vertices r).mp hr
  simp [rowGap,supportRow,_root_.Polygon.CodedMotion.liftRatSupportRows]

noncomputable def alignedRow (d : ℕ) (v m : ℂ) (r : SignRow) : SliceRow :=
  let n := conj v * codedNormal d r
  (n.re,n.im,rowGap d r (m.re,m.im))

noncomputable def alignedRows (d : ℕ) (v m : ℂ) (rows : Rows) : Finset SliceRow :=
  (rows.map (alignedRow d v m)).toFinset

theorem alignedRows_member (d : ℕ) (v m : ℂ) (rows : Rows) (r : SliceRow) :
    r ∈ alignedRows d v m rows ↔ ∃ source ∈ rows, alignedRow d v m source = r :=
  List.mem_toFinset.trans List.mem_map

theorem aligned_row_gap (d : ℕ) (v m : ℂ) (r : SignRow) (x : (PlaneCoord)) :
    let c := alignedRow d v m r
    let w := m+v*planeAsComplex x
    rowGap d r (w.re,w.im) = c.2.2-(c.1*x.1+c.2.1*x.2) := by
  simp only [alignedRow,rowGap,codedNormal,planeAsComplex_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

noncomputable def worldToAligned (v : Circle) (m : ℂ) : ℂ ≃ₜ (PlaneCoord) :=
  ((IsometryEquiv.addRight (-m)).toHomeomorph.trans
    (rotation v⁻¹).toIsometryEquiv.toHomeomorph).trans planeAsComplex.symm

theorem worldToAligned_apply (v : Circle) (m z : ℂ) :
    planeAsComplex (worldToAligned v m z) = conj (v:ℂ)*(z-m) := by
  change planeAsComplex (planeAsComplex.symm
    ((rotation v⁻¹).toIsometryEquiv (z+(-m)))) = _
  rw [planeAsComplex.apply_symm_apply]
  change rotation v⁻¹ (z+(-m)) = _
  rw [rotation_apply,Circle.coe_inv_eq_conj,sub_eq_add_neg]

theorem alignedToWorld_apply (v : Circle) (m : ℂ) (z : (PlaneCoord)) :
    (worldToAligned v m).symm z = m+(v:ℂ)*planeAsComplex z := by
  have h : conj (v:ℂ)*(v:ℂ) = 1 := by
    rw [mul_comm,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  apply (worldToAligned v m).injective
  rw [(worldToAligned v m).apply_symm_apply]
  apply planeAsComplex.injective
  rw [worldToAligned_apply,add_sub_cancel_left,← mul_assoc,h,one_mul]

theorem world_rows_in_aligned_coordinates (d : ℕ) (v : Circle) (m : ℂ) (rows : Rows) :
    worldToAligned v m '' (planeAsComplex '' closedCodePolygon d rows) =
      rowPlane (alignedRows d v m rows) := by
  ext x
  have mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (S : Set X) (y : Y) :
      y ∈ h '' S ↔ h.symm y ∈ S := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [h.symm_apply_apply]
    · intro hx
      exact ⟨h.symm y,hx,h.apply_symm_apply y⟩
  have first := mem (worldToAligned v m) (planeAsComplex '' closedCodePolygon d rows) x
  have second := mem planeAsComplex (closedCodePolygon d rows) ((worldToAligned v m).symm x)
  let w := m+(v:ℂ)*planeAsComplex x
  have point (z : ℂ) : planeAsComplex.symm z = (z.re,z.im) := by
    apply planeAsComplex.injective
    simp only [planeAsComplex.apply_symm_apply,planeAsComplex_apply]
  have convert : planeAsComplex.symm ((worldToAligned v m).symm x) = (w.re,w.im) := by
    rw [alignedToWorld_apply]
    exact point w
  constructor
  · intro all r hr
    obtain ⟨source,hs,rfl⟩ := (alignedRows_member d v m rows r).mp hr
    have inP := second.mp (first.mp all)
    rw [convert] at inP
    have fact := inP source hs
    have eq := aligned_row_gap d (v:ℂ) m source x
    change 0 ≤ rowGap d source (w.re,w.im) at fact
    rw [eq,sub_nonneg] at fact
    exact fact
  · intro all
    apply first.mpr
    apply second.mpr
    rw [convert]
    intro r hr
    have fact := all (alignedRow d (v:ℂ) m r)
      ((alignedRows_member d v m rows _).mpr ⟨r,hr,rfl⟩)
    have eq := aligned_row_gap d (v:ℂ) m r x
    change 0 ≤ rowGap d r (w.re,w.im)
    rw [eq,sub_nonneg]
    exact fact

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode

private theorem reflection_coefficient_unit (p q : RatPointCode)
    (hp : 0 < lengthSquared (decodeRatPoint p)) (hq : 0 < lengthSquared (decodeRatPoint q)) :
    ‖evalCoefficient (reflectionCoefficient p q).1 (reflectionCoefficient p q).2‖=1 := by
  rw [reflectionCoefficient_correct p q hp hq,norm_mul,_root_.Polygon.norm_normalized _ hq,_root_.Polygon.norm_normalized _ hp,one_mul]

private theorem rational_support_normal_length (vertices : List RatPointCode) {r : SignRow}
    (hr : r ∈ supportRows vertices) : 0 < lengthSquared (decodeRatPoint (supportNormal r)) := by
  have nonzero : complexPoint (supportNormal r) ≠ 0 := by
    intro eq
    have coded := rational_support_normal vertices r hr 0
    rw [eq] at coded
    have re := congrArg Complex.re coded
    have im := congrArg Complex.im coded
    change value 0 r.1 = 0 at re
    change value 0 r.2.1 = 0 at im
    apply supported_rows_nonzero 0 vertices r hr
    apply ContinuousLinearMap.ext
    intro x
    change value 0 r.1*x.1+value 0 r.2.1*x.2 = 0
    simp [re,im]
  have pos : 0 < (lengthSquared (decodeRatPoint (supportNormal r)):ℝ) := by
    rw [rat_length]
    exact lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp nonzero))
  exact_mod_cast pos

theorem glide_placement_unit (vertices : List RatPointCode) (input : GlidePlacement)
    (inside : input ∈ glidePlacements vertices) : ‖evalCoefficient input.1.1 input.1.2.1‖=1 := by
  obtain ⟨⟨⟨l,r⟩,p,q⟩,pair,whereAt⟩ := List.mem_flatMap.mp inside
  obtain ⟨leftRight,_⟩ := _root_.Polygon.CodedMotion.mem_orderedPairs.mp pair
  obtain ⟨hl,hr⟩ := _root_.Polygon.CodedMotion.mem_orderedPairs.mp leftRight
  have unit := reflection_coefficient_unit (supportNormal l) (supportNormal r)
      (rational_support_normal_length vertices hl) (rational_support_normal_length vertices hr)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at whereAt
  rcases whereAt with rfl | rfl <;> exact unit

theorem gliding_placement_form (input : GlidePlacement) :
    let f := glideFromSupports input
    f = affineReflect input.1.2.1 (f.1.2.2,f.2.2.2) := by
  rcases input with ⟨⟨d,u,p,q⟩,l,r,column⟩
  rfl

set_option maxHeartbeats 850000 in
theorem reversing_search_sound (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (vertices : List RatPointCode) (full : fullHull vertices = true)
    (d : ℕ) (u : FieldPoint) (f : Motion)
    (unit : ‖evalCoefficient d u‖=1) (form : f = affineReflect u (f.1.2.2,f.2.2.2))
    (accept : fixedReversingTest H vertexDiameterBound (supportRows vertices,vertices,d,f) = true) :
    ∃ g : ℂ ≃ᵢ ℂ, RegularSplit g.toHomeomorph
      (convexHull ℝ (complexPoint '' {p | p ∈ vertices})) := by
  have split := (fixed_reversing_test_correct H effective d u f vertices full unit form).mp accept
  let U : Circle := ⟨evalCoefficient d u,by change dist (evalCoefficient d u) 0 = 1; rwa [dist_zero_right]⟩
  let g := reversingMotion U (evalCoefficient d (f.1.2.2,f.2.2.2))
  exact ⟨g,(codedSplit d full g.toHomeomorph).mp split⟩

theorem reversing_search_complete_for_motion (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (vertices : List RatPointCode) (full : fullHull vertices = true)
    (d : ℕ) (u : FieldPoint) (f : Motion)
    (norm : ‖evalCoefficient d u‖=1) (form : f = affineReflect u (f.1.2.2,f.2.2.2))
    (g : ℂ ≃ₜ ℂ) (matchMotion : ∀ x : Plane, planeAsComplex (evalMotion d f x) = g (planeAsComplex x))
    (split : RegularSplit g (convexHull ℝ (complexPoint '' {p | p ∈ vertices}))) :
    fixedReversingTest H vertexDiameterBound (supportRows vertices,vertices,d,f) = true := by
  have same : (planeAsComplex.trans g).trans planeAsComplex.symm = interpretedReverse d u f norm := by
    apply Homeomorph.ext
    intro x
    apply planeAsComplex.injective
    change planeAsComplex (planeAsComplex.symm (g (planeAsComplex x))) =
      planeAsComplex (interpretedReverse d u f norm x)
    rw [planeAsComplex.apply_symm_apply,← matchMotion,interpretedReverse_agrees d u f norm form]
  have carried := (codedSplit d full g).mpr split
  rw [same] at carried
  exact (fixed_reversing_test_correct H effective d u f vertices full norm form).mpr carried

end Polygon.CodedMotion

namespace Polygon

open Complex
open scoped ComplexConjugate

private theorem unit_mul_conj (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,← Complex.sq_norm,h,one_pow,Complex.ofReal_one]

theorem translation_horizontal_normal_form (b : ℂ) (nonzero : b ≠ 0) :
    ∃ (v : ℂ) (a : ℝ), ‖v‖ = 1 ∧ 0 < a ∧
      ∀ z : ℂ, conj v * (z+b) = conj v * z + (a:ℂ) := by
  let a := ‖b‖
  have positive : 0 < a := norm_pos_iff.mpr nonzero
  let v := b / (a:ℂ)
  have magnitude : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos positive]
    exact div_self positive.ne'
  have bEq : b = v * (a:ℂ) := by
    dsimp only [v]
    rw [div_mul_cancel₀ _ (by exact_mod_cast positive.ne')]
  refine ⟨v,a,magnitude,positive,fun z => ?_⟩
  rw [mul_add]
  congr 1
  rw [bEq,← mul_assoc,mul_comm (conj v) v,unit_mul_conj _ magnitude,one_mul]

end Polygon

namespace Polygon

open Complex PolygonBase
open scoped ComplexConjugate

theorem mirror_extrema_sum {P : Set ℂ} (f : ℂ → ℝ) (c : ℝ) {p q : ℂ}
    (hp : p ∈ P) (hq : q ∈ P)
    (bounds : ∀ z ∈ P, f p ≤ f z ∧ f z ≤ f q)
    (mirror : ∀ z ∈ P, ∃ w ∈ P, f w = c - f z) :
    f p + f q = c := by
  obtain ⟨r,hr,er⟩ := mirror p hp
  obtain ⟨s,hs,es⟩ := mirror q hq
  linarith only [er,es,(bounds r hr).2,(bounds s hs).1]

private theorem frame_unit (v : ℂ) (hv : ‖v‖ = 1) : v * conj v = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, hv, one_pow, Complex.ofReal_one]

theorem normalized_product_frame (p q : ℚ × ℚ) (v : ℂ) (hv : ‖v‖ = 1)
    (k : ℝ) (hk : 0 < k)
    (aligned : (conj v * complexRat q) * (conj v * complexRat p) = (k : ℂ)) :
    PolygonBase.normalize q * PolygonBase.normalize p = v ^ 2 := by
  have prod : complexRat q * complexRat p = v ^ 2 * (k : ℂ) := by
    rw [← aligned]
    calc
      _ = (v * conj v) ^ 2 * (complexRat q * complexRat p) := by
        rw [frame_unit _ hv,one_pow,one_mul]
      _ = _ := by ring
  have length : ‖complexRat q‖ * ‖complexRat p‖ = k := by
    rw [← norm_mul,prod,norm_mul,norm_pow,hv,one_pow,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hk]
  unfold PolygonBase.normalize
  rw [div_mul_div_comm,prod,rat_length,rat_length,← Complex.norm_def,← Complex.norm_def,
    ← Complex.ofReal_mul,length,mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]

theorem left_pair_positive (l r : ℂ) (hl : l.re < 0) (hr : r.re < 0)
    (slope : r.im / r.re = -l.im / l.re) :
    ∃ k : ℝ, 0 < k ∧ r * l = (k : ℂ) := by
  have cross := (div_eq_div_iff hr.ne hl.ne).mp slope
  have ratio : 0 < r.re / l.re := div_pos_of_neg_of_neg hr hl
  have eq : r.im = -(r.re / l.re) * l.im := by
    have nz := hl.ne
    field_simp
    linarith only [cross]
  refine ⟨r.re * l.re + (r.re / l.re) * l.im ^ 2,
    add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hr hl) (mul_nonneg ratio.le (sq_nonneg _)),?_⟩
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,eq]
    ring
  · rw [Complex.mul_im,Complex.ofReal_im]
    linarith only [cross]

theorem glide_parameter_delta {L R C D a s : ℝ} (hs : s ≠ 0)
    (step : D / R - C / L = a) :
    (D / (s * R) - C / (s * L)) * s = a := by
  have fact (x y : ℝ) : x / (s * y) = (x / y) / s := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [fact D R,fact C L,← sub_div,div_mul_cancel₀ _ hs,step]

end Polygon

namespace Polygon

open Set Complex
open scoped ComplexConjugate

theorem mirror_chart_from_midpoint {S A B : Set ℂ} (finite : S.Finite) (inhabited : S.Nonempty)
    (g : ℂ ≃ₜ ℂ) (u b : ℂ) (unit : ‖u‖=1) (formula : ∀ z, g z = u*conj z+b)
    (cover : A ∪ B = convexHull ℝ S) (move : g '' A = B) :
    ∃ (v : Circle) (p q : ℂ) (a : ℝ), p ∈ S ∧ q ∈ S ∧ 0 ≤ a ∧ u = (v:ℂ)^2 ∧
      (∀ z, let m := (p+q)/(↑(2:ℝ):ℂ)
        conj (v:ℂ)*(g z-m) = conj (conj (v:ℂ)*(z-m)) + (a:ℂ)) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by decide)
  have normW : ‖w‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hw
    rw [norm_pow,unit] at h
    nlinarith [norm_nonneg w]
  obtain ⟨v,coeff,hv,a0⟩ : ∃ v : ℂ, u = v^2 ∧ ‖v‖=1 ∧ 0 ≤ (conj v*b).re := by
    by_cases sign : 0 ≤ (conj w*b).re
    · exact ⟨w,hw.symm,normW,sign⟩
    · refine ⟨-w,by rw [neg_sq]; exact hw.symm,by simpa only [norm_neg] using normW,?_⟩
      simp only [map_neg,neg_mul,neg_re]
      linarith
  let V : Circle := ⟨v,by change dist v 0 = 1; rwa [dist_zero_right]⟩
  have vNorm : v*conj v=1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hv,one_pow,Complex.ofReal_one]
  let a := (conj v*b).re
  have raw (z : ℂ) : conj v*g z = conj (conj v*z)+conj v*b := by
    rw [formula,coeff,pow_two,mul_add,← mul_assoc,← mul_assoc,mul_comm (conj v) v,
      vNorm,one_mul,map_mul,Complex.conj_conj]
  let f : ℂ →L[ℝ] ℝ := -v.im • Complex.reCLM + v.re • Complex.imCLM
  have project (z : ℂ) : f z = (conj v*z).im := by simp [f,Complex.mul_im,add_comm]
  have paired (z : ℂ) : f (g z) = f b - f z := by
    rw [project (g z),raw,Complex.add_im,Complex.conj_im,project z,project b]
    ring
  let P := convexHull ℝ S
  have coverP : A ∪ B = P := cover
  have mirror (z : ℂ) (hz : z ∈ P) : ∃ w ∈ P, f w = f b - f z := by
    have inside := coverP.symm ▸ hz
    rcases inside with hA | hB
    · exact ⟨g z,coverP ▸ Or.inr (move ▸ mem_image_of_mem g hA),paired z⟩
    · obtain ⟨x,hx,rfl⟩ := (move.symm ▸ hB : z ∈ g '' A)
      exact ⟨x,coverP ▸ Or.inl hx,by rw [paired]; ring⟩
  obtain ⟨p,hp,q,hq,extremes⟩ := compact_polygon_projection_endpoints finite inhabited f
  have extSum := mirror_extrema_sum f (f b) (subset_convexHull _ _ hp) (subset_convexHull _ _ hq)
      extremes mirror
  let m := (p+q)/(↑(2:ℝ):ℂ)
  have axis : (conj v*b).im = 2*(conj v*m).im := by
    rw [project p,project q,project b] at extSum
    change _ = 2*(conj v*((p+q)/(↑(2:ℝ):ℂ))).im
    rw [← mul_div_assoc,mul_add,Complex.div_ofReal_im,Complex.add_im]
    linarith
  have offset : conj v*b = conj v*m-conj (conj v*m)+(a:ℂ) := by
    apply Complex.ext
    · simp [a]
    · simp only [Complex.add_im,Complex.sub_im,Complex.conj_im,Complex.ofReal_im]
      linarith only [axis]
  refine ⟨V,p,q,a,hp,hq,a0,coeff,?_⟩
  intro z
  change conj v*(g z-m) = conj (conj v*(z-m))+(a:ℂ)
  rw [mul_sub,raw,offset,mul_sub,map_sub]
  ring

end Polygon

namespace Polygon.CodedMotion

open Complex PolygonBase QuadraticCode
open scoped ComplexConjugate

theorem midpoint_field_exact (d : ℕ) (p q : RatPointCode) :
    planeAsComplex (fieldPoint d (rationalMidpoint p q)) =
      (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ) := by
  unfold complexPoint
  rw [← _root_.Polygon.CodedMotion.midpointRat_complex p q]
  apply Complex.ext <;> simp [planeAsComplex_apply,fieldPoint,rationalMidpoint,
    _root_.Polygon.CodedMotion.complexRat_coordinates,decodeRatPoint,_root_.Polygon.CodedMotion.liftRat_correct]

theorem axis_column_scalar (d : ℕ) (u : FieldPoint) (v : ℂ) (unit : ‖v‖ = 1)
    (matchU : evalCoefficient d u = v^2) (column : Bool) :
    evalCoefficient d (axisColumn u column) = (↑(if column then 2*v.im else 2*v.re):ℂ)*v := by
  have normOne : v.re*v.re+v.im*v.im=1 := by
    have ns := Complex.sq_norm v
    simpa [unit,Complex.normSq_apply] using ns.symm
  have real := congrArg Complex.re matchU
  have imag := congrArg Complex.im matchU
  simp only [evalCoefficient,pow_two,Complex.mul_re,Complex.mul_im] at real imag
  cases column <;> apply Complex.ext <;>
    simp only [axisColumn,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,if_false,if_true,
      evalCoefficient,_root_.Polygon.CodedMotion.fieldSub_correct,value_add,_root_.Polygon.CodedMotion.one_coeff,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,real,imag] <;> nlinarith [normOne]

theorem glide_recovered_from_two_rows (vertices : List RatPointCode) (p q : RatPointCode)
    (hp : p ∈ vertices) (hq : q ∈ vertices) (v : ℂ) (unit : ‖v‖ = 1)
    (a : ℝ) (l r : SignRow) (hl : l ∈ supportRows vertices) (hr : r ∈ supportRows vertices)
    (positiveLeft : (conj v * complexPoint (supportNormal l)).re < 0)
    (positiveRight : (conj v * complexPoint (supportNormal r)).re < 0)
    (slopes : (conj v * complexPoint (supportNormal r)).im/(conj v * complexPoint (supportNormal r)).re =
      -(conj v * complexPoint (supportNormal l)).im/(conj v * complexPoint (supportNormal l)).re)
    (drift : let m := (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ)
      (rowGap 0 r (m.re,m.im))/(conj v*complexPoint (supportNormal r)).re -
      (rowGap 0 l (m.re,m.im))/(conj v*complexPoint (supportNormal l)).re = a)
    (constantR : ∀ d z, rowGap d r z = rowGap 0 r z)
    (constantL : ∀ d z, rowGap d l z = rowGap 0 l z) :
    ∃ input ∈ glidePlacements vertices, ∀ x : (PlaneCoord),
      let m := (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ)
      planeAsComplex (evalMotion input.1.1 (glideFromSupports input) x) =
        v^2*conj (planeAsComplex x-m)+m+(a:ℂ)*v := by
  let m := (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ)
  let nL := complexPoint (supportNormal l)
  let nR := complexPoint (supportNormal r)
  let wL := conj v*nL
  let wR := conj v*nR
  let uCode := reflectionCoefficient (supportNormal l) (supportNormal r)
  let d := uCode.1
  let u := uCode.2
  have normalLength (p : RatPointCode) (negative : (conj v*complexPoint p).re < 0) :
      0 < lengthSquared (decodeRatPoint p) := by
    have n : complexPoint p ≠ 0 := by intro h; simp [h] at negative
    have positive : 0 < (lengthSquared (decodeRatPoint p):ℝ) := by
      rw [rat_length]
      exact lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt normSq_eq_zero.mp n))
    exact_mod_cast positive
  obtain ⟨k,kpos,multiply⟩ := left_pair_positive wL wR positiveLeft positiveRight slopes
  have coeff : evalCoefficient d u = v^2 :=
    (reflectionCoefficient_correct _ _ (normalLength _ positiveLeft) (normalLength _ positiveRight)).trans
      (normalized_product_frame _ _ v unit k kpos multiply)
  obtain ⟨column,h⟩ : ∃ column : Bool, (if column then 2*v.im else 2*v.re) ≠ 0 := by
    by_cases real : v.re = 0
    · refine ⟨true,?_⟩
      intro imaginary
      have vZero : v = 0 := Complex.ext real (by simpa using imaginary)
      simp [vZero] at unit
    · exact ⟨false,by simpa using real⟩
  let s : ℝ := if column then 2*v.im else 2*v.re
  let dir := axisColumn u column
  have columnEq : evalCoefficient d dir = (s:ℂ)*v := axis_column_scalar d u v unit coeff column
  have midpoint : fieldPoint d (rationalMidpoint p q) = (m.re,m.im) := by
    apply planeAsComplex.injective
    rw [midpoint_field_exact,planeAsComplex_apply]
  have project (b : SignRow) (hb : b ∈ supportRows vertices) :
      value d (dot d (b.1,b.2.1) dir) = s*(conj v*complexPoint (supportNormal b)).re := by
    have projection : value d (dot d (b.1,b.2.1) dir) = (conj (evalCoefficient d dir)*codedNormal d b).re := by
      rw [_root_.Polygon.CodedMotion.dot_code_correct]
      simp [evalCoefficient,codedNormal,Complex.mul_re]
      ring
    rw [projection,columnEq,map_mul,Complex.conj_ofReal,mul_assoc,rational_support_normal vertices b hb]
    simp
  refine ⟨((d,u,p,q),l,r,column),gliding_supports_mem vertices hl hr hp hq column,?_⟩
  intro x
  have dL := project l hl
  have dR := project r hr
  have ln := dL ▸ mul_ne_zero h positiveLeft.ne
  have rn := dR ▸ mul_ne_zero h positiveRight.ne
  have evaluate := glideFromSupports_correct d u p q l r column x ln rn
  dsimp only at evaluate
  rw [coeff,midpoint,columnEq,dR,dL,constantR,constantL] at evaluate
  have scalar := glide_parameter_delta h drift
  have shift : (↑(rowGap 0 r (m.re,m.im)/(s*wR.re)-rowGap 0 l (m.re,m.im)/(s*wL.re)):ℂ)*(↑s*v) =
      (a:ℂ)*v := by
    rw [← mul_assoc,← Complex.ofReal_mul,scalar]
  rw [shift] at evaluate
  exact evaluate

end Polygon.CodedMotion

section
noncomputable section

namespace Polygon

private def sliceHits (s : Finset ℤ) (T l r x : ℝ) : Finset ℤ := by
  classical
  exact s.filter fun k => l ≤ x + (k : ℝ) * T ∧ x + (k : ℝ) * T ≤ r

def sliceCount (s : Finset ℤ) (T l r x : ℝ) : ℕ := (sliceHits s T l r x).card

def sliceGeneric (s : Finset ℤ) (T x : ℝ) (ends : Finset ℝ) : Prop :=
  ∀ k ∈ s, ∀ a ∈ ends, x + (k : ℝ) * T ≠ a

private theorem exists_pos_below_gaps (gaps : Finset ℝ) :
    ∃ e > 0, ∀ d ∈ gaps, d ≠ 0 → e < |d| := by
  classical
  induction gaps using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert d gaps hd ih =>
    obtain ⟨e, he, he_gaps⟩ := ih
    by_cases hz : d = 0
    · refine ⟨e, he, ?_⟩
      intro x hx hx0
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hx0 hz).elim
      · exact he_gaps x hx hx0
    · refine ⟨min e (|d| / 2), lt_min he (half_pos (abs_pos.mpr hz)), ?_⟩
      intro x hx hx0
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr hx0))
      · exact (min_le_left _ _).trans_lt (he_gaps x hx hx0)

private theorem window_small_shift (s : Finset ℤ) (T x : ℝ) (ends : Finset ℝ)
    {radius : ℝ} (hRadius : 0 < radius) :
    ∃ e, 0 < e ∧ e < radius ∧ ∀ k ∈ s, ∀ a ∈ ends, x + (k : ℝ) * T ≠ a →
      e < |x + (k : ℝ) * T - a| := by
  classical
  let gap : ℤ × ℝ → ℝ := fun p => x + (p.1 : ℝ) * T - p.2
  obtain ⟨e, he, he_gaps⟩ := exists_pos_below_gaps ((s ×ˢ ends).image gap)
  refine ⟨min e (radius / 2), lt_min he (half_pos hRadius),
    (min_le_right _ _).trans_lt (half_lt_self hRadius), ?_⟩
  intro k hk a ha hka
  exact (min_le_left _ _).trans_lt <|
    he_gaps _ (Finset.mem_image.mpr ⟨(k, a), Finset.mem_product.mpr ⟨hk, ha⟩, rfl⟩)
      (sub_ne_zero.mpr hka)

private theorem near_shift {x e radius : ℝ} (he : 0 < e) (hr : e < radius) :
    |x - e - x| < radius ∧ |x + e - x| < radius := by
  rw [show x - e - x = -e by ring, show x + e - x = e by ring, abs_neg, abs_of_pos he]
  exact ⟨hr, hr⟩

private theorem shift_separated {y a e : ℝ} (hgap : e < |y - a|) :
    y + e < a ∨ a < y - e := by
  by_cases hy : a ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hgap
    exact Or.inr (by linarith)
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hy))] at hgap
    exact Or.inl (by linarith)

private theorem generic_shift {s : Finset ℤ} {T x e : ℝ} {ends : Finset ℝ} (he : 0 < e)
    (gaps : ∀ k ∈ s, ∀ a ∈ ends, x + (k : ℝ) * T ≠ a →
      e < |x + (k : ℝ) * T - a|) :
    sliceGeneric s T (x - e) ends ∧ sliceGeneric s T (x + e) ends := by
  constructor <;> intro k hk a ha bad
  all_goals
    by_cases hx : x + (k : ℝ) * T = a
    · linarith
    · rcases shift_separated (gaps k hk a ha hx) with h | h <;> linarith

private theorem one_count_jump {s : Finset ℤ} {T l r e : ℝ} {ends : Finset ℝ}
    (hT : 0 < T) (h0 : 0 ∈ s) (hlr : l < r) (hl : l ∈ ends) (hr : r ∈ ends)
    (hR : ∀ k ∈ s, l + (k : ℝ) * T ≠ r) (he : 0 < e)
    (gaps : ∀ k ∈ s, ∀ a ∈ ends, l + (k : ℝ) * T ≠ a →
      e < |l + (k : ℝ) * T - a|) :
    sliceCount s T l r (l + e) = sliceCount s T l r (l - e) + 1 := by
  classical
  have her : e < r - l := by
    have h := gaps 0 h0 r hr (hR 0 h0)
    simpa [abs_of_neg (sub_neg.mpr hlr)] using h
  have filter_jump : sliceHits s T l r (l + e) = insert 0 (sliceHits s T l r (l - e)) := by
    ext k
    simp only [sliceHits, Finset.mem_filter, Finset.mem_insert]
    by_cases hkz : k = 0
    · subst k
      simp [h0, he.le, (show l + e ≤ r by linarith)]
    · by_cases hk : k ∈ s
      · simp only [hk, hkz, true_and, false_or]
        have hkL : l + (k : ℝ) * T ≠ l := by
          intro hk_eq
          apply hkz
          exact_mod_cast (mul_eq_zero.mp (show (k : ℝ) * T = 0 by linarith)).resolve_right hT.ne'
        rcases shift_separated (gaps k hk l hl hkL) with hleft | hleft <;>
          rcases shift_separated (gaps k hk r hr (hR k hk)) with hright | hright <;>
          constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      · simp [hk, hkz]
  have absent : (0 : ℤ) ∉ sliceHits s T l r (l - e) := by
    simp [sliceHits, not_le_of_gt (show l - e < l by linarith)]
  unfold sliceCount
  rw [filter_jump, Finset.card_insert_of_notMem absent]

private theorem no_left_no_increase {s : Finset ℤ} {T x l r e : ℝ} {ends : Finset ℝ}
    (hl : l ∈ ends) (he : 0 < e) (hL : ∀ k ∈ s, x + (k : ℝ) * T ≠ l)
    (gaps : ∀ k ∈ s, ∀ a ∈ ends, x + (k : ℝ) * T ≠ a →
      e < |x + (k : ℝ) * T - a|) :
    sliceCount s T l r (x + e) ≤ sliceCount s T l r (x - e) := by
  classical
  apply Finset.card_le_card
  intro k hk
  simp only [sliceHits, Finset.mem_filter] at hk ⊢
  rcases shift_separated (gaps k hk.1 l hl (hL k hk.1)) with h | h
  · exfalso
    linarith [hk.2.1]
  · exact ⟨hk.1, by linarith, by linarith [hk.2.2]⟩

theorem balanced_slice_endpoint_on_grid (s : Finset ℤ) (T l r l' r' : ℝ)
    (hT : 0 < T) (h0 : 0 ∈ s) (hlr : l < r) {radius : ℝ} (hRadius : 0 < radius)
    (balances : ∀ x, |x - l| < radius → sliceGeneric s T x {l, r, l', r'} →
      sliceCount s T l r x = sliceCount s T l' r' x) :
    (∃ k ∈ s, l + (k : ℝ) * T = r) ∨ (∃ k ∈ s, l + (k : ℝ) * T = l') := by
  classical
  by_cases hR : ∃ k ∈ s, l + (k : ℝ) * T = r
  · exact Or.inl hR
  apply Or.inr
  by_contra hL
  obtain ⟨e, he, hr, gaps⟩ := window_small_shift s T l {l, r, l', r'} hRadius
  obtain ⟨gminus, gplus⟩ := generic_shift he gaps
  obtain ⟨nminus, nplus⟩ := near_shift (x := l) he hr
  have jump := one_count_jump hT h0 hlr (by simp) (by simp)
    (fun k hk hk_eq => hR ⟨k, hk, hk_eq⟩) he gaps
  have no_increase := no_left_no_increase (l := l') (r := r') (by simp) he
    (fun k hk hk_eq => hL ⟨k, hk, hk_eq⟩) gaps
  have minus := balances (l - e) nminus gminus
  have plus := balances (l + e) nplus gplus
  omega

end Polygon
end

namespace Polygon

open Set

set_option maxHeartbeats 60000 in
theorem glide_lattice_to_exact_drift {a delta : ℝ} (ha : 0 < a)
    (bound : |delta| ≤ a) (lattice : ∃ k : ℤ, delta-a = (k:ℝ)*(2*a)) :
    delta = a ∨ delta = -a := by
  obtain ⟨k,hk⟩ := lattice
  have h := abs_le.mp bound
  have lower : (-1 : ℝ) ≤ k := by
    by_contra! hbad
    have trial := mul_lt_mul_of_pos_right hbad (show 0 < 2*a by positivity)
    linarith
  have upper : (k:ℝ) ≤ 0 := by
    by_contra! hbad
    have trial := mul_pos hbad (show 0 < 2*a by positivity)
    linarith
  have kl : (-1:ℤ) ≤ k := by exact_mod_cast lower
  have ku : k ≤ 0 := by exact_mod_cast upper
  have choice : k = 0 ∨ k = -1 := by omega
  rcases choice with rfl | rfl
  · left
    norm_num at hk
    linarith
  · right
    norm_num at hk
    linarith

theorem exact_drift_at_slice (s : Finset ℤ) {a l r lOpp rOpp radius : ℝ}
    (positive : 0 < a) (zero : 0 ∈ s) (width : l < r) (positiveRadius : 0 < radius)
    (closeLeft : |lOpp-l| ≤ a)
    (balances : ∀ x, |x-l| < radius → sliceGeneric s (2*a) x {l,r,lOpp-a,rOpp-a} →
      sliceCount s (2*a) l r x = sliceCount s (2*a) (lOpp-a) (rOpp-a) x)
    (offGrid : ∀ k : ℤ, r-l ≠ (k:ℝ)*(2*a)) : lOpp-l = a ∨ lOpp-l = -a := by
  rcases balanced_slice_endpoint_on_grid s (2*a) l r (lOpp-a) (rOpp-a)
      (by positivity) zero width positiveRadius balances with
    ⟨k,_,right⟩ | ⟨k,_,left⟩
  · exact False.elim ((offGrid k) (by linarith))
  · exact glide_lattice_to_exact_drift positive closeLeft ⟨k,by linarith⟩

private theorem interval_values_eq {S : Set ℝ} (connected : OrdConnected S)
    (count : S.Countable) {p q : ℝ} (hp : p ∈ S) (hq : q ∈ S) : p = q := by
  have impossible (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) : False := by
    obtain ⟨r,hr,out⟩ := (count.dense_compl ℝ).inter_open_nonempty (Ioo x y) isOpen_Ioo
      (nonempty_Ioo.mpr lt)
    exact out (connected.out hx hy ⟨hr.1.le,hr.2.le⟩)
  exact le_antisymm (le_of_not_gt (impossible q p hq hp)) (le_of_not_gt (impossible p q hp hq))

theorem glide_candidate_from_slices {U : Set ℝ}
    (connectedU : IsPreconnected U) (rows : Finset SliceRow)
    (hasLeft : (leftRows rows).Nonempty) (hasRight : (rightRows rows).Nonempty) {a : ℝ}
    (nonconstant : ((fun y => rightSlice rows hasRight y-leftSlice rows hasLeft y) '' U).Nontrivial)
    (drift : ∀ y ∈ U, (∀ k : ℤ, rightSlice rows hasRight y-leftSlice rows hasLeft y ≠ (k:ℝ)*(2*a)) →
      leftSlice rows hasLeft (-y)-leftSlice rows hasLeft y = a ∨
      leftSlice rows hasLeft (-y)-leftSlice rows hasLeft y = -a) :
    ∃ l ∈ leftRows rows, ∃ mirror ∈ leftRows rows,
      mirror.2.1/mirror.1 = -l.2.1/l.1 ∧
      (mirror.2.2/mirror.1-l.2.2/l.1 = a ∨ mirror.2.2/mirror.1-l.2.2/l.1 = -a) := by
  classical
  by_contra no
  let I := (leftRows rows) × (leftRows rows)
  let rate (i : I) := i.2.val.2.1/i.2.val.1 - (-i.1.val.2.1/i.1.val.1)
  let off (i : I) := i.2.val.2.2/i.2.val.1-i.1.val.2.2/i.1.val.1
  let exceptional (i : I) : Set ℝ := {y | rate i*y+off i = a ∨ rate i*y+off i = -a}
  have small (i : I) : (exceptional i).Countable := by
    by_cases zero : rate i = 0
    · apply countable_empty.mono
      intro y hy
      exact no ⟨i.1.val,i.1.property,i.2.val,i.2.property,sub_eq_zero.mp zero,
        by simpa [exceptional,zero] using hy⟩
    · have inj : Function.Injective (fun y : ℝ => rate i*y+off i) := by
        intro y z eq
        have product : rate i*(y-z)=0 := by linarith only [eq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left zero)
      have fin : ({a,-a} : Set ℝ).Countable := (finite_singleton _ |>.insert _).countable
      exact (fin.preimage inj).mono fun _ hy => by simpa [exceptional] using hy
  let F y := rightSlice rows hasRight y-leftSlice rows hasLeft y
  let grid : Set ℝ := range fun k : ℤ => (k:ℝ)*(2*a)
  have contain : F '' U ⊆ grid ∪ F '' (⋃ i, exceptional i) := by
    rintro z ⟨y,hy,rfl⟩
    by_cases onGrid : F y ∈ grid
    · exact Or.inl onGrid
    right
    refine ⟨y,?_ ,rfl⟩
    obtain ⟨l,hl,hL⟩ := Finset.exists_mem_eq_sup' hasLeft (lineAt · y)
    obtain ⟨m,hm,hM⟩ := Finset.exists_mem_eq_sup' hasLeft (lineAt · (-y))
    let i : I := (⟨l,hl⟩,⟨m,hm⟩)
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change leftSlice rows hasLeft y = lineAt l y at hL
    change leftSlice rows hasLeft (-y) = lineAt m (-y) at hM
    have offGrid (k : ℤ) : rightSlice rows hasRight y-leftSlice rows hasLeft y ≠ (k:ℝ)*(2*a) :=
      fun eq => onGrid ⟨k,eq.symm⟩
    have d := drift y hy offGrid
    rw [hM,hL] at d
    have formula : rate i*y+off i = lineAt m (-y)-lineAt l y := by
      dsimp [rate,off,i,lineAt]
      ring
    simpa only [exceptional,mem_ofPred_eq,formula] using d
  have count := ((countable_range _).union ((countable_iUnion small).image F)).mono contain
  have con := (connectedU.image F
    ((rightSlice_continuous rows hasRight).sub (leftSlice_continuous rows hasLeft)).continuousOn).ordConnected
  obtain ⟨x,hx,y,hy,ne⟩ := nonconstant
  exact ne (interval_values_eq con count hx hy)

theorem integer_orbit_pairing {X : Type*} (g : Equiv.Perm X) {A B : Set X}
    (transport : g '' A = B) (profile : ℤ → X) (step : ∀ i, profile (i+1) = g (profile i))
    (clear : ∀ i, profile i ∉ A∩B) (even odd : Finset ℤ)
    (inEven : ∀ k, k ∈ even ↔ profile (2*k) ∈ A∪B)
    (inOdd : ∀ k, k ∈ odd ↔ profile (2*k+1) ∈ A∪B) : even.card = odd.card := by
  classical
  have next (i : ℤ) : profile (i+1) ∈ B ↔ profile i ∈ A := by
    rw [step,← transport]
    exact g.injective.mem_set_image
  have oddPre (k : ℤ) : profile (2*(k-1)+1) ∈ A ↔ profile (2*k) ∈ B := by
    rw [← next (2*(k-1)+1),show 2*(k-1)+1+1=2*k by ring]
  have evenFromOdd (k : ℤ) : profile (2*(k+1)) ∈ B ↔ profile (2*k+1) ∈ A := by
    rw [show 2*(k+1)=2*k+1+1 by ring,next]
  let toOdd (k : ℤ) := if profile (2*k) ∈ A then k else k-1
  let toEven (k : ℤ) := if profile (2*k+1) ∈ A then k+1 else k
  have mapsE (k : ℤ) (hk : k ∈ even) : toOdd k ∈ odd := by
    unfold toOdd
    split
    next h => exact (inOdd _).mpr (Or.inr ((next _).mpr h))
    next h => exact (inOdd _).mpr (Or.inl ((oddPre k).mpr (((inEven _).mp hk).resolve_left h)))
  have mapsO (k : ℤ) (hk : k ∈ odd) : toEven k ∈ even := by
    unfold toEven
    split
    next h => exact (inEven _).mpr (Or.inr ((evenFromOdd k).mpr h))
    next h => exact (inEven _).mpr (Or.inl ((next _).mp (((inOdd _).mp hk).resolve_left h)))
  have leftInverse (k : ℤ) (hk : k ∈ even) : toEven (toOdd k) = k := by
    unfold toOdd
    split
    next h =>
      have nb : profile (2*k+1) ∉ A := fun a => clear _ ⟨a,(next _).mpr h⟩
      simp [toEven,nb]
    next h =>
      have a := (oddPre k).mpr (((inEven _).mp hk).resolve_left h)
      simp [toEven,a]
  have rightInverse (k : ℤ) (hk : k ∈ odd) : toOdd (toEven k) = k := by
    unfold toEven
    split
    next h =>
      have na : profile (2*(k+1)) ∉ A := fun a => clear _ ⟨a,(evenFromOdd k).mpr h⟩
      simp [toOdd,na]
    next h =>
      have a := (next _).mp (((inOdd _).mp hk).resolve_left h)
      simp [toOdd,a]
  let e : even ≃ odd :=
    ⟨fun k => ⟨toOdd k,mapsE _ k.2⟩,fun k => ⟨toEven k,mapsO _ k.2⟩,
      fun k => Subtype.ext (leftInverse _ k.2),fun k => Subtype.ext (rightInverse _ k.2)⟩
  simpa using Fintype.card_congr e

end Polygon

section
noncomputable section

namespace Polygon

open Set

theorem actual_motion_local_balance (reversing : Bool)
    {A B P : Set PlaneCoord} (cover : A ∪ B = P)
    (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B))
    (g : PlaneCoord ≃ₜ PlaneCoord) (transport : g '' A = B)
    {a y l r lOpp rOpp bound : ℝ} (positive : 0 < a)
    (formula : ∀ z, g z = (z.1+a,flipHeight reversing z.2))
    (bounded : ∀ z ∈ P, |z.1| ≤ bound)
    (slice : ∀ t : ℝ, (t,y) ∈ P ↔ t ∈ Icc l r)
    (opposite : ∀ t : ℝ, (t,flipHeight reversing y) ∈ P ↔ t ∈ Icc lOpp rOpp)
    (inside : ∀ t ∈ Ioo l r, (t,y) ∈ interior P)
    (insideOpp : ∀ t ∈ Ioo lOpp rOpp, (t,flipHeight reversing y) ∈ interior P) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∃ radius > (0 : ℝ),
      ∀ x, |x-l| < radius → sliceGeneric s (2*a) x {l,r,lOpp-a,rOpp-a} →
        sliceCount s (2*a) l r x = sliceCount s (2*a) (lOpp-a) (rOpp-a) x := by
  classical
  obtain ⟨s,h0,uniform⟩ := motion_uniform_pair_window reversing (center := l) positive bounded
  refine ⟨s,h0,1,zero_lt_one,fun x near generic => ?_⟩
  let p : PlaneCoord := (x,y)
  let N : Set PlaneCoord := {z | |z.1-l| < 1}
  let v (k : ℤ) (b : Bool) := motionView reversing a (2*k+if b then 1 else 0)
  let L (b : Bool) := if b then lOpp-a else l
  let R (b : Bool) := if b then rOpp-a else r
  let coord (k : ℤ) := x+(k:ℝ)*(2*a)
  have phase (k : ℤ) (b : Bool) :
      (v k b p ∈ P ↔ coord k ∈ Icc (L b) (R b)) ∧
      (coord k ∈ Ioo (L b) (R b) → v k b p ∈ interior P) := by
    cases b
    · simpa only [v,L,R,Bool.false_eq_true,if_false,add_zero,motionView_even] using
        And.intro (slice (coord k)) (inside (coord k))
    · simp only [v,L,R,if_true,motionView_odd]
      refine ⟨?_,?_⟩
      · change (coord k+a,flipHeight reversing y) ∈ P ↔ _
        rw [opposite]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      · intro h
        exact insideOpp (coord k+a) ⟨by linarith [h.1],by linarith [h.2]⟩
  let views : s × Bool → PlaneCoord ≃ₜ PlaneCoord := fun i => v i.1.val i.2
  have stable (i : s × Bool) : views i p ∈ interior P ∨ views i p ∉ P := by
    obtain ⟨⟨k,hk⟩,b⟩ := i
    by_cases hit : v k b p ∈ P
    · have h := (phase k b).1.mp hit
      have hL := generic k hk (L b) (by cases b <;> simp [L])
      have hR := generic k hk (R b) (by cases b <;> simp [R])
      exact Or.inl ((phase k b).2 ⟨lt_of_le_of_ne h.1 hL.symm,lt_of_le_of_ne h.2 hR⟩)
    · exact Or.inr hit
  obtain ⟨z,hz,keep⟩ := sample_stable_glide_views cover closedA closedB disjoint views (N := N)
    (isOpen_lt (by fun_prop) continuous_const) near stable
  have inWindow (k : ℤ) (b : Bool) (h : v k b z ∈ P) : k ∈ s := by
    apply uniform z hz k
    cases b
    · exact Or.inl (by simpa [v] using h)
    · exact Or.inr h
  have clean (k : ℤ) (b : Bool) : v k b z ∉ A∩B := by
    intro h
    exact (keep (⟨k,inWindow k b (cover ▸ Or.inl h.1)⟩,b)).1 h
  have clear (j : ℤ) : motionView reversing a j z ∉ A∩B := by
    by_cases e : j%2=0
    · simpa [v,show 2*(j/2)=j by omega] using clean (j/2) false
    · simpa [v,show 2*(j/2)+1=j by omega] using clean (j/2) true
  let selected (b : Bool) := s.filter fun k => L b ≤ coord k ∧ coord k ≤ R b
  have hits (b : Bool) (k : ℤ) : k ∈ selected b ↔ v k b z ∈ A∪B := by
    rw [cover,Finset.mem_filter]
    constructor
    · rintro ⟨hk,here⟩
      exact (keep (⟨k,hk⟩,b)).2.mpr ((phase k b).1.mpr here)
    · intro h
      have hk := inWindow k b h
      exact ⟨hk,(phase k b).1.mp ((keep (⟨k,hk⟩,b)).2.mp h)⟩
  exact integer_orbit_pairing g.toEquiv transport (fun j => motionView reversing a j z)
    (fun j => motionView_step reversing g formula j z) clear (selected false) (selected true)
    (by simpa [v] using hits false) (hits true)

theorem row_polygon_glide_local_balance
    (rows : Finset SliceRow) {A B : Set (PlaneCoord)} (cover : A ∪ B = rowPlane rows)
    (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B))
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (transport : g '' A = B)
    {a y l r lOpp rOpp lo hi bound : ℝ} (positive : 0 < a)
    (formula : ∀ z, g z = (z.1+a,-z.2))
    (bounded : ∀ z ∈ rowPlane rows, |z.1| ≤ bound)
    (projection : ∀ t, (rowSlice rows t).Nonempty ↔ t ∈ Icc lo hi)
    (yIn : y ∈ Ioo lo hi) (oppositeIn : -y ∈ Ioo lo hi)
    (slice : rowSlice rows y = Icc l r)
    (opposite : rowSlice rows (-y) = Icc lOpp rOpp) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∃ radius > (0 : ℝ),
      ∀ x, |x-l| < radius → sliceGeneric s (2*a) x {l,r,lOpp-a,rOpp-a} →
        sliceCount s (2*a) l r x = sliceCount s (2*a) (lOpp-a) (rOpp-a) x := by
  apply actual_motion_local_balance true cover closedA closedB disjoint g transport positive formula bounded
    (fun t => by change t ∈ rowSlice rows y ↔ _; rw [slice])
    (fun t => by change t ∈ rowSlice rows (-y) ↔ _; rw [opposite])
  · intro t ht
    exact between_row_slice_endpoints_interior rows slice ht.1 ht.2
      ⟨hi,yIn.2,(projection _).mpr ⟨yIn.1.le.trans yIn.2.le,le_rfl⟩⟩
      ⟨lo,yIn.1,(projection _).mpr ⟨le_rfl,yIn.1.le.trans yIn.2.le⟩⟩
  · intro t ht
    exact between_row_slice_endpoints_interior rows opposite ht.1 ht.2
      ⟨hi,oppositeIn.2,(projection _).mpr ⟨oppositeIn.1.le.trans oppositeIn.2.le,le_rfl⟩⟩
      ⟨lo,oppositeIn.1,(projection _).mpr ⟨le_rfl,oppositeIn.1.le.trans oppositeIn.2.le⟩⟩

private theorem occupied_glide_neighbor
    {A B P : Set (PlaneCoord)} (cover : A ∪ B = P) (g : (PlaneCoord) ≃ₜ (PlaneCoord))
    (transport : g '' A = B) {a t h : ℝ}
    (formula : ∀ z, g z = (z.1+a,-z.2)) (inside : (t,h) ∈ P) :
    (t+a,-h) ∈ P ∨ (t-a,-h) ∈ P := by
  have inverse (z : PlaneCoord) : g.symm z = (z.1-a,-z.2) := by
    apply g.injective
    rw [g.apply_symm_apply,formula]
    simp
  rcases PolygonBase.occupied_successor_or_predecessor g.toEquiv transport
      (cover.symm ▸ inside) with after | before
  · exact Or.inl (by simpa only [formula] using (cover ▸ after : g (t,h) ∈ P))
  · exact Or.inr (by simpa only [inverse] using (cover ▸ before : g.symm (t,h) ∈ P))

theorem actual_glide_close_left
    {A B P : Set (PlaneCoord)} (cover : A ∪ B = P) (g : (PlaneCoord) ≃ₜ (PlaneCoord))
    (transport : g '' A = B) {a y l r lOpp rOpp : ℝ} (nonnegative : 0 ≤ a)
    (formula : ∀ z, g z = (z.1+a,-z.2))
    (slice : ∀ t : ℝ, (t,y) ∈ P ↔ t ∈ Icc l r)
    (opposite : ∀ t : ℝ, (t,-y) ∈ P ↔ t ∈ Icc lOpp rOpp)
    (nonempty : l ≤ r) (nonemptyOpp : lOpp ≤ rOpp) :
    |lOpp-l| ≤ a := by
  have moves {t h : ℝ} (inside : (t,h) ∈ P) : (t+a,-h) ∈ P ∨ (t-a,-h) ∈ P :=
    occupied_glide_neighbor cover g transport formula inside
  have lower : lOpp ≤ l+a := by
    rcases moves ((slice l).mpr ⟨le_rfl,nonempty⟩) with after | before
    · exact ((opposite _).mp after).1
    · have h := ((opposite _).mp before).1
      linarith
  have upper : l ≤ lOpp+a := by
    rcases moves ((opposite lOpp).mpr ⟨le_rfl,nonemptyOpp⟩) with after | before
    · exact ((slice _).mp (by simpa only [neg_neg] using after)).1
    · have h := ((slice _).mp (by simpa only [neg_neg] using before)).1
      linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem row_polygon_glide_candidate
    (rows : Finset SliceRow) (hasLeft : (leftRows rows).Nonempty)
    (hasRight : (rightRows rows).Nonempty)
    {A B : Set (PlaneCoord)} (cover : A ∪ B = rowPlane rows)
    (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B))
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (transport : g '' A = B)
    {a lo hi bound : ℝ} (nonnegative : 0 ≤ a) (loHi : lo < hi)
    (formula : ∀ z, g z = (z.1+a,-z.2))
    (bounded : ∀ z ∈ rowPlane rows, |z.1| ≤ bound)
    (projection : ∀ t, (rowSlice rows t).Nonempty ↔ t ∈ Icc lo hi)
    (width : ∀ y ∈ Ioo lo hi, leftSlice rows hasLeft y < rightSlice rows hasRight y)
    (nonconstant : ((fun y => rightSlice rows hasRight y-leftSlice rows hasLeft y) '' Ioo lo hi).Nontrivial) :
    ∃ l ∈ leftRows rows, ∃ mirror ∈ leftRows rows,
      mirror.2.1/mirror.1 = -l.2.1/l.1 ∧
      (mirror.2.2/mirror.1-l.2.2/l.1 = a ∨ mirror.2.2/mirror.1-l.2.2/l.1 = -a) := by
  have mirrorHeights (t : ℝ) (ht : t ∈ Icc lo hi) : -t ∈ Icc lo hi := by
    obtain ⟨p,hp⟩ := (projection t).mpr ht
    rcases occupied_glide_neighbor cover g transport formula (show (p,t) ∈ rowPlane rows from hp)
      with after | before
    · exact (projection _).mp ⟨p+a,after⟩
    · exact (projection _).mp ⟨p-a,before⟩
  have symmetric : lo = -hi := by
    have e := mirrorHeights lo ⟨le_rfl,loHi.le⟩
    have f := mirrorHeights hi ⟨loHi.le,le_rfl⟩
    linarith [e.2,f.1]
  have mirrorInside (y : ℝ) (hy : y ∈ Ioo lo hi) : -y ∈ Ioo lo hi := by
    exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have intervalAt (y : ℝ) (hy : y ∈ Ioo lo hi) :
      rowSlice rows y = Icc (leftSlice rows hasLeft y) (rightSlice rows hasRight y) :=
    rowSlice_eq_interval rows hasLeft hasRight y ((projection y).mpr ⟨hy.1.le,hy.2.le⟩)
  apply glide_candidate_from_slices ordConnected_Ioo.isPreconnected rows hasLeft hasRight nonconstant
  intro y hy offGrid
  have opp := mirrorInside y hy
  have close := actual_glide_close_left cover g transport nonnegative formula
    (fun t => by change t ∈ rowSlice rows y ↔ _; rw [intervalAt y hy])
    (fun t => by change t ∈ rowSlice rows (-y) ↔ _; rw [intervalAt (-y) opp])
    (width y hy).le (width (-y) opp).le
  by_cases positive : 0 < a
  · obtain ⟨s,zero,radius,pos,bal⟩ := row_polygon_glide_local_balance rows cover closedA closedB disjoint g transport
      positive formula bounded projection hy opp (intervalAt y hy) (intervalAt (-y) opp)
    exact exact_drift_at_slice s positive zero (width y hy) pos close bal offGrid
  · have zero := le_antisymm (le_of_not_gt positive) nonnegative
    exact Or.inl (le_antisymm ((abs_le.mp close).2) (by linarith [(abs_le.mp close).1]))

end Polygon
end

section
noncomputable section

namespace Polygon

open Set

theorem constant_on_grid {U : Set ℝ} (connected : IsPreconnected U) (f : ℝ → ℝ)
    (cont : ContinuousOn f U) {a : ℝ} (_ha : 0 < a)
    (grid : ∀ y ∈ U, ∃ k : ℤ, f y = (k : ℝ) * a) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have small : (f '' U).Countable := (countable_range fun k : ℤ => (k:ℝ)*a).mono (by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨k,hk⟩ := grid y hy
    exact ⟨k,hk.symm⟩)
  intro x hx y hy
  exact interval_values_eq (connected.image f cont).ordConnected small
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)

private theorem slice_width_closed {L R : ℝ → ℝ} (contL : Continuous L) (contR : Continuous R)
    {lo hi w : ℝ} (projection : lo < hi) (width : ∀ y ∈ Ioo lo hi, R y - L y = w) :
    ∀ y ∈ Icc lo hi, R y - L y = w := by
  have closedWidth : IsClosed {y | R y - L y = w} := isClosed_eq (contR.sub contL) continuous_const
  have holds : closure (Ioo lo hi) ⊆ {y | R y - L y = w} := closure_minimal width closedWidth
  rw [closure_Ioo projection.ne] at holds
  exact holds

theorem constant_width_central_symmetry (rows : Finset SliceRow)
    (hasLeft : (leftRows rows).Nonempty) (hasRight : (rightRows rows).Nonempty)
    {lo hi w : ℝ} (projection : lo < hi)
    (slices : ∀ y, (rowSlice rows y).Nonempty ↔ y ∈ Icc lo hi)
    (width : ∀ y ∈ Ioo lo hi, rightSlice rows hasRight y - leftSlice rows hasLeft y = w) :
    ∃ c : ℝ, ∀ x y, x ∈ rowSlice rows y ↔ c-x ∈ rowSlice rows (lo+hi-y) := by
  let L := leftSlice rows hasLeft
  let R := rightSlice rows hasRight
  let mid := (lo + hi) / 2
  have midInside : mid ∈ Icc lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have widthClosed := slice_width_closed (leftSlice_continuous rows hasLeft)
    (rightSlice_continuous rows hasRight) projection width
  have interval {y : ℝ} (hy : y ∈ Icc lo hi) : rowSlice rows y = Icc (L y) (R y) :=
    rowSlice_eq_interval rows hasLeft hasRight y ((slices y).mpr hy)
  have endpoints {y : ℝ} (hy : y ∈ Icc lo hi) : L y ∈ rowSlice rows y ∧ R y ∈ rowSlice rows y := by
    have nonempty := (slices y).mpr hy
    rw [interval hy] at nonempty ⊢
    exact ⟨⟨le_rfl,nonempty_Icc.mp nonempty⟩,⟨nonempty_Icc.mp nonempty,le_rfl⟩⟩
  let c := 2 * L mid + w
  refine ⟨c, fun x y => ?_⟩
  by_cases hy : y ∈ Icc lo hi
  · have hm : lo + hi - y ∈ Icc lo hi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have average {p q : ℝ} (hp : p ∈ rowSlice rows y)
        (hq : q ∈ rowSlice rows (lo + hi - y)) : (p+q)/2 ∈ rowSlice rows mid := by
      intro row hrow
      dsimp only [mid]
      linarith only [hp row hrow, hq row hrow]
    have lower := average (endpoints hy).1 (endpoints hm).1
    have upper := average (endpoints hy).2 (endpoints hm).2
    rw [interval midInside] at lower upper
    have w_y : R y-L y = w := widthClosed y hy
    have w_m : R (lo+hi-y)-L (lo+hi-y) = w := widthClosed _ hm
    have w_mid : R mid-L mid = w := widthClosed mid midInside
    have sum_L : L y + L (lo+hi-y) = 2 * L mid := by
      linarith only [lower.1, upper.2, w_y, w_m, w_mid]
    rw [rowSlice_eq_interval rows hasLeft hasRight y ((slices y).mpr hy),
      rowSlice_eq_interval rows hasLeft hasRight (lo+hi-y) ((slices _).mpr hm)]
    change (L y ≤ x ∧ x ≤ R y) ↔ (L (lo+hi-y) ≤ c-x ∧ c-x ≤ R (lo+hi-y))
    dsimp [c]
    constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith
  · have hm : lo+hi-y ∉ Icc lo hi := by
      intro h
      exact hy ⟨by linarith [h.2], by linarith [h.1]⟩
    constructor
    · intro hx
      exact False.elim (hy ((slices y).mp ⟨x,hx⟩))
    · intro hx
      exact False.elim (hm ((slices _).mp ⟨c-x,hx⟩))

end Polygon
end

namespace Polygon.CodedMotion

open Set Complex PolygonBase
open scoped ComplexConjugate

private theorem world_formula_from_glide_chart (v : Circle) (g : ℂ → ℂ) (m : ℂ) (a : ℝ)
    (aligned : ∀ z, conj (v:ℂ)*(g z-m) = conj (conj (v:ℂ)*(z-m)) + (a:ℂ))
    (z : ℂ) : g z = (v:ℂ)^2*conj (z-m)+m+(a:ℂ)*(v:ℂ) := by
  have unit : (v:ℂ)*conj (v:ℂ)=1 := by
    rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  have expand := congrArg (fun w : ℂ => (v:ℂ)*w) (aligned z)
  simp only [← mul_assoc,unit,one_mul,mul_add,map_mul,Complex.conj_conj] at expand
  linear_combination expand

theorem glide_candidate_or_center_symmetry (vertices : List RatPointCode) (full : fullHull vertices = true)
    (g : ℂ ≃ₜ ℂ) (v : Circle) {p q : RatPointCode} (hp : p ∈ vertices) (hq : q ∈ vertices)
    (a : ℝ) (nonnegative : 0 ≤ a)
    (aligned : ∀ z, let m := (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ)
      conj (v:ℂ)*(g z-m) = conj (conj (v:ℂ)*(z-m))+(a:ℂ))
    (split : RegularSplit g (convexHull ℝ (complexPoint '' {z | z ∈ vertices}))) :
    (∃ c : ℂ, ∀ z, z ∈ convexHull ℝ (complexPoint '' {x | x ∈ vertices}) ↔
      c-z ∈ convexHull ℝ (complexPoint '' {x | x ∈ vertices})) ∨
    (∃ input ∈ glidePlacements vertices, ∀ x : (PlaneCoord),
      planeAsComplex (evalMotion input.1.1 (glideFromSupports input) x) = g (planeAsComplex x)) := by
  classical
  let P := convexHull ℝ (complexPoint '' {z | z ∈ vertices})
  let m := (complexPoint p+complexPoint q)/(↑(2:ℝ):ℂ)
  let h := worldToAligned v m
  let G := (h.symm.trans g).trans h
  let rows := supportRows vertices
  let S := alignedRows 0 (v:ℂ) m rows
  let Q := rowPlane S
  have imageP : h '' P = Q := by
    change h '' convexHull ℝ (complexPoint '' {z | z ∈ vertices}) = Q
    rw [← supported_hull_identity vertices 0 full]
    exact world_rows_in_aligned_coordinates 0 v m rows
  have compactP : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ)
    (Set.Finite.image _ (List.finite_toSet vertices))
  have compactQ : IsCompact Q := by
    rw [← imageP]
    exact compactP.image h.continuous
  have fullQ : (interior Q).Nonempty := by
    rw [← imageP,← h.image_interior]
    exact ((fullHull_correct vertices).mp full).image h
  have motion (x : (PlaneCoord)) : G x = (x.1+a,-x.2) := by
    apply planeAsComplex.injective
    change planeAsComplex (h (g (h.symm x))) = _
    rw [worldToAligned_apply,aligned]
    have eq : conj (v:ℂ)*(h.symm x-m) = planeAsComplex x := by
      rw [← worldToAligned_apply,h.apply_symm_apply]
    rw [eq]
    apply Complex.ext <;> simp [planeAsComplex_apply]
  obtain ⟨A,B,_,_,_,_,regA,regB,cover,disjoint,move⟩ := regularSplit_transport h g P split
  have coverQ := cover.trans imageP
  obtain ⟨hasLeft,hasRight,lo,hi,bound,nondeg,box,projection,width⟩ := compact_full_row_polygon_data S compactQ fullQ
  let widthValue (y : ℝ) := rightSlice S hasRight y - leftSlice S hasLeft y
  by_cases varies : (widthValue '' Ioo lo hi).Nontrivial
  · apply Or.inr
    obtain ⟨left,hL,right,hR,slope,shift⟩ :=
      row_polygon_glide_candidate S hasLeft hasRight coverQ (regA ▸ isClosed_closure) (regB ▸ isClosed_closure)
        disjoint G move nonnegative nondeg motion box projection width varies
    obtain ⟨l,hl,lEq⟩ := (alignedRows_member 0 (v:ℂ) m rows left).mp (Finset.mem_filter.mp hL).1
    obtain ⟨r,hr,rEq⟩ := (alignedRows_member 0 (v:ℂ) m rows right).mp (Finset.mem_filter.mp hR).1
    have leftSign := (Finset.mem_filter.mp hL).2
    have rightSign := (Finset.mem_filter.mp hR).2
    rw [← lEq,← rEq] at slope shift
    rw [← lEq] at leftSign
    rw [← rEq] at rightSign
    simp only [alignedRow,rational_support_normal vertices l hl 0,rational_support_normal vertices r hr 0]
      at slope shift leftSign rightSign
    have use (L R : SignRow) (hL : L ∈ rows) (hR : R ∈ rows)
        (left : (conj (v:ℂ)*complexPoint (supportNormal L)).re < 0)
        (right : (conj (v:ℂ)*complexPoint (supportNormal R)).re < 0)
        (slope : (conj (v:ℂ)*complexPoint (supportNormal R)).im/(conj (v:ℂ)*complexPoint (supportNormal R)).re =
          -(conj (v:ℂ)*complexPoint (supportNormal L)).im/(conj (v:ℂ)*complexPoint (supportNormal L)).re)
        (step : (rowGap 0 R (m.re,m.im))/(conj (v:ℂ)*complexPoint (supportNormal R)).re -
          (rowGap 0 L (m.re,m.im))/(conj (v:ℂ)*complexPoint (supportNormal L)).re = a) :
        ∃ input ∈ glidePlacements vertices, ∀ x : (PlaneCoord),
          planeAsComplex (evalMotion input.1.1 (glideFromSupports input) x) = g (planeAsComplex x) := by
      obtain ⟨input,member,eq⟩ := glide_recovered_from_two_rows vertices p q hp hq v v.norm_coe a L R hL hR
        left right slope step (fun d z => rational_support_gap vertices R hR d 0 z)
        (fun d z => rational_support_gap vertices L hL d 0 z)
      exact ⟨input,member,fun x => (eq x).trans (world_formula_from_glide_chart v g m a aligned _).symm⟩
    rcases shift with pos | neg
    · exact use l r hl hr leftSign rightSign slope pos
    · apply use r l hr hl rightSign leftSign
      · rw [neg_div] at slope ⊢
        linarith only [slope]
      · linarith only [neg]
  · apply Or.inl
    let y := (lo+hi)/2
    have hy : y ∈ Ioo lo hi := ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
    have constant (x : ℝ) (hx : x ∈ Ioo lo hi) : widthValue x = widthValue y := by
      by_contra ne
      exact varies ⟨_,mem_image_of_mem widthValue hx,_,mem_image_of_mem widthValue hy,ne⟩
    obtain ⟨c,centerSym⟩ := constant_width_central_symmetry S hasLeft hasRight nondeg projection constant
    let t : ℂ := (⟨c,lo+hi⟩ : ℂ)
    refine ⟨m+m+(v:ℂ)*t,fun z => ?_⟩
    have alignedSym : h (m+m+(v:ℂ)*t-z) = (c-(h z).1,lo+hi-(h z).2) := by
      apply planeAsComplex.injective
      have hv : conj (v:ℂ)*(v:ℂ)=1 := by
        rw [mul_comm,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
      have eq : planeAsComplex (h (m+m+(v:ℂ)*t-z)) = t-planeAsComplex (h z) := by
        rw [worldToAligned_apply,worldToAligned_apply]
        calc
          _ = conj (v:ℂ)*(v:ℂ)*t-conj (v:ℂ)*(z-m) := by ring
          _ = _ := by rw [hv,one_mul]
      rw [eq]
      apply Complex.ext <;> simp [t,planeAsComplex_apply]
    have mem (x : ℂ) : x ∈ P ↔ h x ∈ Q := by
      rw [← imageP,h.injective.mem_set_image]
    rw [mem z,mem (m+m+(v:ℂ)*t-z),alignedSym]
    exact centerSym (h z).1 (h z).2

end Polygon.CodedMotion

namespace Polygon

open Set Complex

theorem central_symmetry_provides_half_turn {P : Set ℂ} (c : ℂ) (convex : Convex ℝ P)
    (closed : IsClosed P) (full : (interior P).Nonempty)
    (symmetry : ∀ x, x ∈ P ↔ c-x ∈ P) :
    ∃ g : ℂ ≃ᵢ ℂ, (∀ z, g z = c-z) ∧ RegularSplit g.toHomeomorph P := by
  let g := directMotion (-1:Circle) c
  have mirror (z : ℂ) : g z = c-z := by
    rw [directMotion_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul]
    rw [sub_eq_add_neg,add_comm]
  have image : g.toHomeomorph '' P = P := by
    apply Set.Subset.antisymm
    · rintro x ⟨y,hy,rfl⟩
      change g y ∈ P
      rw [mirror]
      exact (symmetry y).mp hy
    · intro z hz
      exact ⟨c-z,(symmetry z).mp hz,by change g (c-z) = z; rw [mirror]; ring⟩
  have flip (z : ℂ) : Complex.reCLM (g z) = 2*(c.re/2)-Complex.reCLM z := by
    rw [mirror]
    change c.re-z.re = _
    change c.re-z.re = 2*(c.re/2)-z.re
    ring
  have onto : Function.Surjective Complex.reCLM := fun x => ⟨(x:ℂ),rfl⟩
  obtain ⟨A,B,⟨ca,pa,ra⟩,⟨cb,pb,rb⟩,cover,disjoint,move⟩ :=
    symmetric_halfspaces_split g.toHomeomorph Complex.reCLM (c.re/2) onto convex closed full image flip
  exact ⟨g,mirror,A,B,ca,cb,pa,pb,ra,rb,cover,disjoint,move⟩

end Polygon

section
noncomputable section

namespace Polygon

open Set

theorem actual_translation_even_width
    {A B P : Set (PlaneCoord)} (cover : A ∪ B = P)
    (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B))
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (transport : g '' A = B)
    {a y l r bound : ℝ} (positive : 0 < a) (width : l < r)
    (formula : ∀ z, g z = (z.1+a,z.2))
    (bounded : ∀ z ∈ P, |z.1| ≤ bound)
    (slice : ∀ t : ℝ, (t,y) ∈ P ↔ t ∈ Icc l r)
    (inside : ∀ t ∈ Ioo l r, (t,y) ∈ interior P) :
    ∃ k : ℤ, r-l = (k : ℝ)*(2*a) := by
  obtain ⟨s,h0,radius,hr,count⟩ := actual_motion_local_balance false cover closedA closedB disjoint g transport
    positive formula bounded slice slice inside inside
  by_contra! offGrid
  have drift := exact_drift_at_slice s positive h0 width hr
    (show |l-l| ≤ a by simpa using positive.le) count offGrid
  rcases drift with h | h <;> linarith

theorem row_polygon_translation_halfturn
    (rows : Finset SliceRow) (hasLeft : (leftRows rows).Nonempty)
    (hasRight : (rightRows rows).Nonempty)
    {A B : Set (PlaneCoord)} (cover : A ∪ B = rowPlane rows)
    (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint (interior A) (interior B))
    (g : (PlaneCoord) ≃ₜ (PlaneCoord)) (transport : g '' A = B)
    {a lo hi bound : ℝ} (positive : 0 < a) (loHi : lo < hi)
    (formula : ∀ z, g z = (z.1+a,z.2))
    (bounded : ∀ z ∈ rowPlane rows, |z.1| ≤ bound)
    (projection : ∀ t, (rowSlice rows t).Nonempty ↔ t ∈ Icc lo hi)
    (width : ∀ y ∈ Ioo lo hi, leftSlice rows hasLeft y < rightSlice rows hasRight y) :
    ∃ c : ℝ, ∀ x y, x ∈ rowSlice rows y ↔ c-x ∈ rowSlice rows (lo+hi-y) := by
  let f y := rightSlice rows hasRight y-leftSlice rows hasLeft y
  have cont : Continuous f :=
    (rightSlice_continuous rows hasRight).sub (leftSlice_continuous rows hasLeft)
  have grid (y : ℝ) (hy : y ∈ Ioo lo hi) : ∃ k : ℤ, f y = (k : ℝ)*(2*a) := by
    have interval := rowSlice_eq_interval rows hasLeft hasRight y
      ((projection y).mpr ⟨hy.1.le,hy.2.le⟩)
    apply actual_translation_even_width cover closedA closedB disjoint g transport
      positive (width y hy) formula bounded
      (fun t => by change t ∈ rowSlice rows y ↔ _; rw [interval])
    intro t ht
    exact between_row_slice_endpoints_interior rows interval ht.1 ht.2
      ⟨hi,hy.2,(projection _).mpr ⟨loHi.le,le_rfl⟩⟩
      ⟨lo,hy.1,(projection _).mpr ⟨le_rfl,loHi.le⟩⟩
  let midpoint := (lo+hi)/2
  have midIn : midpoint ∈ Ioo lo hi := ⟨by dsimp [midpoint]; linarith,
    by dsimp [midpoint]; linarith⟩
  exact constant_width_central_symmetry rows hasLeft hasRight loHi projection
    (fun y hy => constant_on_grid ordConnected_Ioo.isPreconnected f cont.continuousOn
      (show 0 < 2*a by linarith) grid y hy midpoint midIn)

end Polygon
end

namespace Polygon.CodedMotion

open Set Complex PolygonBase
open scoped ComplexConjugate

theorem identity_cannot_split {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    (identity : ∀ x : X, g x = x) (P : Set X) : ¬ RegularSplit g P := by
  rintro ⟨A,B,_,_,nonempty,_,_,_,_,disjoint,move⟩
  have asMap : (g : X → X) = id := funext identity
  rw [asMap,image_id] at move
  obtain ⟨x,hx⟩ := nonempty
  exact Set.disjoint_left.mp disjoint hx (move ▸ hx)

theorem translation_partition_forces_central_symmetry (vertices : List RatPointCode)
    (full : fullHull vertices = true) (g : ℂ ≃ₜ ℂ) (b : ℂ) (formula : ∀ x, g x = x+b)
    (split : RegularSplit g (convexHull ℝ (complexPoint '' {x | x ∈ vertices}))) :
    ∃ c : ℂ, ∀ z, z ∈ convexHull ℝ (complexPoint '' {x | x ∈ vertices}) ↔
      c-z ∈ convexHull ℝ (complexPoint '' {x | x ∈ vertices}) := by
  classical
  let P := convexHull ℝ (complexPoint '' {x | x ∈ vertices})
  by_cases z : b = 0
  · exact (identity_cannot_split g (fun x => by rw [formula,z,add_zero]) P split).elim
  · obtain ⟨v,a,hv,pos,align⟩ := translation_horizontal_normal_form b z
    let V : Circle := ⟨v,by change dist v 0 = 1; rwa [dist_zero_right]⟩
    let h := worldToAligned V 0
    let G := (h.symm.trans g).trans h
    let S := alignedRows 0 v 0 (supportRows vertices)
    let Q := rowPlane S
    have image : h '' P = Q := by
      change h '' convexHull ℝ (complexPoint '' {x | x ∈ vertices}) = Q
      rw [← supported_hull_identity vertices 0 full]
      exact world_rows_in_aligned_coordinates 0 V 0 (supportRows vertices)
    have compact : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      (Set.Finite.image _ (List.finite_toSet vertices))
    have fullQ : (interior Q).Nonempty := by
      rw [← image,← h.image_interior]
      exact ((fullHull_correct vertices).mp full).image h
    have gForm (x : (PlaneCoord)) : G x = (x.1+a,x.2) := by
      apply planeAsComplex.injective
      change planeAsComplex (h (g (h.symm x))) = _
      rw [worldToAligned_apply,formula,sub_zero,align]
      have aligned : conj v*h.symm x = planeAsComplex x := by
        have exactEq := worldToAligned_apply V 0 (h.symm x)
        change planeAsComplex (h (h.symm x)) = conj v*(h.symm x-0) at exactEq
        rw [h.apply_symm_apply,sub_zero] at exactEq
        exact exactEq.symm
      rw [aligned]
      apply Complex.ext <;> simp [planeAsComplex_apply]
    obtain ⟨A,B,_,_,_,_,regA,regB,covered,disjoint,move⟩ := regularSplit_transport h g P split
    have compactQ : IsCompact Q := by
      rw [← image]
      exact compact.image h.continuous
    obtain ⟨l,r,lo,hi,Bnd,nondeg,bound,slices,width⟩ :=
      compact_full_row_polygon_data S compactQ fullQ
    obtain ⟨c,cent⟩ := row_polygon_translation_halfturn S l r (covered.trans image)
      (regA ▸ isClosed_closure) (regB ▸ isClosed_closure) disjoint G move pos nondeg gForm bound slices width
    let t : ℂ := ⟨c,lo+hi⟩
    refine ⟨v*t,fun w => ?_⟩
    have chartSym : h (v*t-w) = (c-(h w).1,lo+hi-(h w).2) := by
      have hv' : conj v*v=1 := by
        rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hv,one_pow,Complex.ofReal_one]
      apply planeAsComplex.injective
      have eq : planeAsComplex (h (v*t-w)) = t-planeAsComplex (h w) := by
        rw [worldToAligned_apply,worldToAligned_apply]
        change conj v*(v*t-w-0) = t-conj v*(w-0)
        rw [sub_zero,sub_zero,mul_sub,← mul_assoc,hv',one_mul]
      rw [eq]
      apply Complex.ext <;> simp [t,planeAsComplex_apply]
    have mem (x : ℂ) : x ∈ P ↔ h x ∈ Q := by rw [← image,h.injective.mem_set_image]
    rw [mem w,mem (v*t-w),chartSym]
    exact cent (h w).1 (h w).2

end Polygon.CodedMotion

namespace Polygon.CodedMotion

open Set Complex PolygonBase QuadraticCode
open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
theorem polygon_search_geometrically_correct (H : BoundCode → ℕ)
    (effective : ∀ input : BoundCode, 0 < value input.1 input.2.1 →
      value input.1 input.2.2 < (H input:ℝ)*value input.1 input.2.1)
    (vertices : List RatPointCode) :
    let P := convexHull ℝ (complexPoint '' {x | x ∈ vertices})
    polygonSearchOutcome H vertices ↔ (interior P).Nonempty ∧
      ∃ g : ℂ ≃ᵢ ℂ, RegularSplit g.toHomeomorph P := by
  classical
  let S := complexPoint '' {x | x ∈ vertices}
  let P := convexHull ℝ S
  constructor
  · rintro ⟨full, candidates⟩
    refine ⟨(fullHull_correct vertices).mp full,?_⟩
    rcases candidates with ⟨c,hc,pass⟩ | ⟨c,hc,pass⟩
    · exact rotation_search_sound H effective vertices full c hc pass
    · exact reversing_search_sound H effective vertices full c.1.1 c.1.2.1 (glideFromSupports c)
        (glide_placement_unit vertices c hc) (gliding_placement_form c) pass
  · rintro ⟨full,⟨g,split⟩⟩
    have passes := (fullHull_correct vertices).mpr full
    refine ⟨passes,?_⟩
    have convex : Convex ℝ P := convex_convexHull _ _
    have verticesFinite : S.Finite := Set.Finite.image _ (List.finite_toSet vertices)
    have closed : IsClosed P := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) verticesFinite).isClosed
    have symmetricToSearch (symmetry : ∃ c : ℂ, ∀ z, z ∈ P ↔ c-z ∈ P) :
        ∃ code ∈ rotations vertices, fixedRotationTest H (supportRows vertices,code) = true := by
      obtain ⟨c,centered⟩ := symmetry
      obtain ⟨half,equal,tiles⟩ := central_symmetry_provides_half_turn c convex closed full centered
      have turn (x : ℂ) : half x = c/2+(-1:ℂ)*(x-c/2) := by rw [equal]; ring
      exact rotation_search_complete H effective vertices passes half.toHomeomorph (-1) (c/2)
        (by norm_num) (by norm_num) turn tiles
    obtain ⟨u,b,unit,direct | reverse⟩ := complex_isometry_form g
    · apply Or.inl
      by_cases trivial : u=1
      · exact symmetricToSearch (translation_partition_forces_central_symmetry vertices passes g.toHomeomorph b
          (fun z => by
            change g z = z+b
            simpa only [trivial,one_mul] using direct z) split)
      · let c := b/(1-u)
        have law (z : ℂ) : g z = c+u*(z-c) := by
          have offset : (1-u)*c=b := by
            dsimp [c]
            rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm trivial))]
          rw [direct,← offset]
          ring
        exact rotation_search_complete H effective vertices passes g.toHomeomorph u c unit trivial law split
    · have inhabited : S.Nonempty := by
        by_contra empty
        have setEmpty := Set.not_nonempty_iff_eq_empty.mp empty
        have hullEmpty : P = ∅ := by
          change convexHull ℝ S = ∅
          rw [setEmpty,convexHull_empty]
        have nonempty : (interior P).Nonempty := full
        exact nonempty.ne_empty (by rw [hullEmpty,interior_empty])
      have original := split
      obtain ⟨A,B,_,_,_,_,_,_,cover,_,move⟩ := original
      obtain ⟨v,p,q,a,hp,hq,nonnegative,_,align⟩ :=
        mirror_chart_from_midpoint verticesFinite inhabited g.toHomeomorph u b unit reverse cover move
      obtain ⟨p0,hp0,rfl⟩ := hp
      obtain ⟨q0,hq0,rfl⟩ := hq
      rcases glide_candidate_or_center_symmetry vertices passes g.toHomeomorph v hp0 hq0 a
          nonnegative align split with symmetry | ⟨code,member,pointwise⟩
      · exact Or.inl (symmetricToSearch symmetry)
      · exact Or.inr ⟨code,member,reversing_search_complete_for_motion H effective vertices passes
          code.1.1 code.1.2.1 (glideFromSupports code) (glide_placement_unit vertices code member)
          (gliding_placement_form code) g.toHomeomorph pointwise split⟩

set_option maxHeartbeats 850000 in
theorem exact_registered_polygon_computable :
    ComputablePred (fun vertices : List RegistryCode.RegistryVertex =>
      let P := convexHull ℝ (RegistryCode.registeredVertex '' {v | v ∈ vertices})
      (interior P).Nonempty ∧
        ∃ g : RegistryPlane ≃ᵢ RegistryPlane, RegularSplit g.toHomeomorph P) := by
  obtain ⟨H,comp,good⟩ := find_numeric_horizon
  exact registered_computability_from_search H comp (polygon_search_geometrically_correct H good)

end Polygon.CodedMotion

section
open OMA.S_mo_515286 in
theorem OMA.solution : type_of% @OMA.S_mo_515286.main := by
  apply Polygon.CodedMotion.exact_registered_polygon_computable.of_eq
  intro vertices
  let P := convexHull ℝ (vertex '' {c | c ∈ vertices})
  change (interior P).Nonempty ∧ (∃ e : Plane ≃ᵢ Plane, Polygon.RegularSplit e.toHomeomorph P) ↔ _
  constructor
  · rintro ⟨full,e,A,B,conA,conB,nonA,nonB,regA,regB,cover,apart,move⟩
    exact ⟨full,A,B,e,⟨conA,nonA,regA⟩,⟨conB,nonB,regB⟩,cover,apart,move⟩
  · rintro ⟨full,A,B,e,⟨conA,nonA,regA⟩,⟨conB,nonB,regB⟩,cover,apart,move⟩
    exact ⟨full,e,A,B,conA,conB,nonA,nonB,regA,regB,cover,apart,move⟩

end

/-!
R. Nandakumar posed MO 515286. @deepqntm is credited for the Lean statement.
We use Rote's orbit and axis methods and credit the earlier algorithms of
Eriksson (1996) and El-Khechen, Fevens, Iacono and Rote (2008), including
work allowing nonsimple outputs. The reflected-slice bounds use Lemma 3 of
the zigzag-cuts preprint: https://projectdiderot.com/papers/7de5e309-9d23-416b-a880-1d192672a405
The 2007 Kyoto conference abstract cited by El-Khechen was unavailable to
us; its scope is uncertain. The checked statement uses regular-closed pieces.
-/
