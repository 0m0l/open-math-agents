import OMAStatements.S_mo_447275
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: Quantum groups as bialgebra cohomology classes
-- Credit: @AgenticEdge-CA

open OMA.S_mo_447275
namespace Quantum
variable {K : Type} [Field K] {V W Z X : LinSpace K}

local instance vecGroup (V : LinSpace K) : AddCommGroup V.carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero x := (V.add_comm x _).trans (V.zero_add x)
  neg_add_cancel := V.add_left_neg
  nsmul := fun n x => @nsmulRec _ ⟨V.zero⟩ ⟨V.add⟩ n x
  zsmul := fun n x => @zsmulRec _ ⟨V.zero⟩ ⟨V.add⟩ ⟨V.neg⟩ (@nsmulRec _ ⟨V.zero⟩ ⟨V.add⟩) n x

lemma va (x y : V.carrier) : V.add x y = x + y := rfl
lemma vn (x : V.carrier) : V.neg x = -x := rfl
lemma vz (V : LinSpace K) : V.zero = 0 := rfl

lemma az {a : V.carrier} (h : V.add a a = a) : a = V.zero := by
  have t := congrArg (V.add (V.neg a)) h
  rwa [← V.add_assoc, V.add_left_neg, V.zero_add] at t

lemma an {a b : V.carrier} (h : V.add a b = V.zero) : a = V.neg b := by
  have t := congrArg (fun z => V.add z (V.neg b)) h
  rw [V.add_assoc, V.add_comm b, V.add_left_neg, V.add_comm a, V.zero_add, V.zero_add] at t
  exact t

@[local simp] lemma lz (f : LinMap V W) : f.toFun V.zero = W.zero :=
  az ((f.map_add _ _).symm.trans (congrArg f.toFun (V.zero_add _)))

@[local simp] lemma ln (f : LinMap V W) (x : V.carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply an
  rw [← f.map_add, V.add_left_neg, lz]

@[local simp] lemma bl (m : BilinMap V W Z) (x : V.carrier) (y : W.carrier) :
    m.toFun (V.neg x) y = Z.neg (m.toFun x y) :=
  ln (V := V) (W := Z) ⟨fun a => m.toFun a y, fun a b => m.map_add_left a b y,
    fun c a => m.map_smul_left c a y⟩ x

@[local simp] lemma br (m : BilinMap V W Z) (x : V.carrier) (y : W.carrier) :
    m.toFun x (W.neg y) = Z.neg (m.toFun x y) :=
  ln (V := W) (W := Z) ⟨m.toFun x, m.map_add_right x, fun c => m.map_smul_right c x⟩ y

@[local simp] lemma bzl (m : BilinMap V W Z) (y : W.carrier) :
    m.toFun V.zero y = Z.zero := by
  apply az
  rw [← m.map_add_left, V.zero_add]

@[local simp] lemma bzr (m : BilinMap V W Z) (x : V.carrier) :
    m.toFun x W.zero = Z.zero := by
  apply az
  rw [← m.map_add_right, W.zero_add]

@[local simp] lemma pa (x y : V.carrier) (z : W.carrier) :
    tPure (V.add x y) z = (tensorSpace V W).add (tPure x z) (tPure y z) :=
  Quot.sound (TensorRel.pure_add_left x y z)
@[local simp] lemma ap (x : V.carrier) (y z : W.carrier) :
    tPure x (W.add y z) = (tensorSpace V W).add (tPure x y) (tPure x z) :=
  Quot.sound (TensorRel.pure_add_right x y z)
@[local simp] lemma ps (c : K) (x : V.carrier) (y : W.carrier) :
    tPure (V.smul c x) y = (tensorSpace V W).smul c (tPure x y) :=
  Quot.sound (TensorRel.pure_smul_left c x y)
@[local simp] lemma sp (c : K) (x : V.carrier) (y : W.carrier) :
    tPure x (W.smul c y) = (tensorSpace V W).smul c (tPure x y) :=
  Quot.sound (TensorRel.pure_smul_right c x y)
@[local simp] lemma pz (V : LinSpace K) (y : W.carrier) :
    tPure V.zero y = (tensorSpace V W).zero := by
  apply az
  rw [← pa, V.zero_add]
@[local simp] lemma zp (x : V.carrier) (W : LinSpace K) :
    tPure x W.zero = (tensorSpace V W).zero := by
  apply az
  rw [← ap, W.zero_add]
@[local simp] lemma pn (x : V.carrier) (y : W.carrier) :
    tPure (V.neg x) y = (tensorSpace V W).neg (tPure x y) := by
  apply an
  rw [← pa, V.add_left_neg, pz]
@[local simp] lemma np (x : V.carrier) (y : W.carrier) :
    tPure x (W.neg y) = (tensorSpace V W).neg (tPure x y) := by
  apply an
  rw [← ap, W.add_left_neg, zp]

@[local simp] lemma tp (f : LinMap V W) (g : LinMap Z X) (x : V.carrier) (y : Z.carrier) :
    (tensorMap f g).toFun (tPure x y) = tPure (f.toFun x) (g.toFun y) := rfl
@[local simp] lemma sw (x : V.carrier) (y : W.carrier) :
    (tensorSwap V W).toFun (tPure x y) = tPure y x := rfl
@[local simp] lemma ta (x : V.carrier) (y : W.carrier) (z : Z.carrier) :
    (tensorAssoc V W Z).toFun (tPure (tPure x y) z) = tPure x (tPure y z) := rfl
@[local simp] lemma tm (m : BilinMap V V V) (a b c d : V.carrier) :
    (tensorMul m).toFun (tPure a b) (tPure c d) = tPure (m.toFun a c) (m.toFun b d) := rfl
@[local simp] lemma ms (a b c d : V.carrier) :
    (tensorMiddleSwap V).toFun (tPure (tPure a b) (tPure c d)) =
    tPure (tPure a c) (tPure b d) := rfl
@[local simp] lemma tl (m : BilinMap V W Z) (x : V.carrier) (y : W.carrier) :
    (tensorLift m).toFun (tPure x y) = m.toFun x y := rfl

lemma tind {P : (tensorSpace V W).carrier → Prop} (t : (tensorSpace V W).carrier)
    (pure : ∀ x y, P (tPure x y))
    (add : ∀ a b, P a → P b → P ((tensorSpace V W).add a b)) : P t := by
  let S := tensorSpace V W
  let q : TensorExpr K V W → S.carrier := Quot.mk _
  have zs (c : K) : S.smul c S.zero = S.zero :=
    ((LinMap.zeroMap S S).map_smul c S.zero).symm
  have ns (x : S.carrier) : S.neg x = S.smul (-1) x := by
    symm
    apply an
    have z : S.smul 0 x = S.zero := az (by rw [← S.add_smul, zero_add])
    calc
      _ = S.add (S.smul (-1) x) (S.smul 1 x) := by rw [S.one_smul]
      _ = _ := by rw [← S.add_smul, neg_add_cancel, z]
  suffices ∀ c, P (S.smul c t) by simpa only [S.one_smul] using this 1
  refine Quot.inductionOn t fun e => ?_
  induction e with
  | zero =>
    intro c
    change P (S.smul c S.zero)
    rw [zs]
    exact (pz V W.zero) ▸ pure V.zero W.zero
  | pure a b =>
    intro c
    change P ((tensorSpace V W).smul c (tPure a b))
    rw [← ps]
    apply pure
  | add a b ha hb =>
    intro c
    change P (S.smul c (S.add (q a) (q b)))
    rw [S.smul_add]
    exact add _ _ (ha c) (hb c)
  | neg a ha =>
    intro c
    change P (S.smul c (S.neg (q a)))
    rw [ns, ← S.mul_smul]
    apply ha
  | smul d a ha =>
    intro c
    change P (S.smul c (S.smul d (q a)))
    rw [← S.mul_smul]
    apply ha

@[local simp] lemma la (f : LinMap V W) (x y : V.carrier) :
    f.toFun (V.add x y) = W.add (f.toFun x) (f.toFun y) := f.map_add x y
@[local simp] lemma ls (f : LinMap V W) (c : K) (x : V.carrier) :
    f.toFun (V.smul c x) = W.smul c (f.toFun x) := f.map_smul c x
@[local simp] lemma ba (f : BilinMap V W Z) (x y : V.carrier) (z : W.carrier) :
    f.toFun (V.add x y) z = Z.add (f.toFun x z) (f.toFun y z) := f.map_add_left x y z
@[local simp] lemma ab (f : BilinMap V W Z) (x : V.carrier) (y z : W.carrier) :
    f.toFun x (W.add y z) = Z.add (f.toFun x y) (f.toFun x z) := f.map_add_right x y z
@[local simp] lemma bs (f : BilinMap V W Z) (c : K) (x : V.carrier) (y : W.carrier) :
    f.toFun (V.smul c x) y = Z.smul c (f.toFun x y) := f.map_smul_left c x y
@[local simp] lemma sb (f : BilinMap V W Z) (c : K) (x : V.carrier) (y : W.carrier) :
    f.toFun x (W.smul c y) = Z.smul c (f.toFun x y) := f.map_smul_right c x y
@[local simp] lemma ident (x : V.carrier) : (LinMap.id V).toFun x = x := rfl
@[local simp] lemma comp (f : LinMap V W) (g : LinMap W Z) (x : V.carrier) :
    (LinMap.comp g f).toFun x = g.toFun (f.toFun x) := rfl
@[local simp] lemma zn (V : LinSpace K) : V.neg V.zero = V.zero := by
  simp only [vn, vz, neg_zero]

lemma massoc (A : AssocAlg K) (x y z : (tensorSpace A.V A.V).carrier) :
    (tensorMul A.mul).toFun ((tensorMul A.mul).toFun x y) z =
    (tensorMul A.mul).toFun x ((tensorMul A.mul).toFun y z) := by
  induction x using tind with
  | add a b ha hb => simp [ha, hb]
  | pure a b =>
    induction y using tind with
    | add c d hc hd => simp [hc, hd]
    | pure c d =>
      induction z using tind with
      | add u v hu hv => simp only [ab, hu, hv]
      | pure u v => simp [A.mul_assoc]

def square (A : AssocAlg K) : AssocAlg K where
  V := tensorSpace A.V A.V
  one := tPure A.one A.one
  mul := tensorMul A.mul
  mul_assoc := massoc A
  one_mul x := by
    induction x using tind with
    | add a b ha hb => simp [ha, hb]
    | pure a b => simp [A.one_mul]
  mul_one x := by
    induction x using tind with
    | add a b ha hb => simp [ha, hb]
    | pure a b => simp [A.mul_one]

variable (A : Bialgebra K)
lemma dh (f : LinMap A.V A.V) (a b : A.V.carrier) :
    (gsDh11 A f).toFun (tPure a b) =
    A.V.add (A.V.sub (A.mul.toFun a (f.toFun b)) (f.toFun (A.mul.toFun a b)))
      (A.mul.toFun (f.toFun a) b) := rfl

lemma horizontal (f : LinMap A.V A.V) (a b c : A.V.carrier) :
    gsDh21 A (gsDh11 A f) a b c = A.V.zero := by
  simp [gsDh21, dh, LinSpace.sub, A.mul_assoc]
  simp only [va, vn, vz]
  abel

lemma four (a b c d : V.carrier) :
    V.sub (V.add (V.sub a b) c) d = V.zero ↔ V.add b d = V.add c a := by
  simp only [LinSpace.sub, va, vn, vz]
  rw [← sub_eq_zero (a := b + d) (b := c + a)]
  constructor <;> intro h
  · calc
      _ = -(a + -b + c + -d) := by abel
      _ = _ := by rw [h, neg_zero]
  · calc
      _ = -(b + d - (c + a)) := by abel
      _ = _ := by rw [h, neg_zero]

lemma six (a b c d e f : V.carrier) :
    V.add (V.add (V.sub a b) c) (V.add (V.sub d e) f) = V.zero ↔
    V.add b e = V.add (V.add a c) (V.add d f) := by
  simp only [LinSpace.sub, va, vn, vz]
  rw [← sub_eq_zero (a := b + e) (b := a + c + (d + f))]
  constructor <;> intro h
  · calc
      _ = -(a + -b + c + (d + -e + f)) := by abel
      _ = _ := by rw [h, neg_zero]
  · calc
      _ = -(b + e - (a + c + (d + f))) := by abel
      _ = _ := by rw [h, neg_zero]

lemma deform (m : LinMap (tensorSpace A.V A.V) A.V) (D : LinMap A.V (tensorSpace A.V A.V)) :
    IsGS2Cocycle A m D ↔ IsFirstOrderDeform A m D := by
  simp only [IsGS2Cocycle, IsFirstOrderDeform, gsDh21, gsDv12, gsDv21, gsDh12, four, six]
  simp only [LinSpace.add_comm]

abbrev left3 (D : LinMap A.V (tensorSpace A.V A.V)) :=
  LinMap.comp (tensorAssoc A.V A.V A.V) (tensorMap D (LinMap.id A.V))
abbrev right3 (D : LinMap A.V (tensorSpace A.V A.V)) :=
  tensorMap (LinMap.id A.V) D

lemma co (a : A.V.carrier) :
    (left3 A A.comul).toFun (A.comul.toFun a) =
    (right3 A A.comul).toFun (A.comul.toFun a) := A.coassoc a

lemma dv (f : LinMap A.V A.V) (x : A.V.carrier) :
    (gsDv11 A f).toFun x =
    (tensorSpace A.V A.V).add ((tensorSpace A.V A.V).add
      ((tensorMap (LinMap.id A.V) f).toFun (A.comul.toFun x))
      ((tensorSpace A.V A.V).neg (A.comul.toFun (f.toFun x))))
      ((tensorMap f (LinMap.id A.V)).toFun (A.comul.toFun x)) := rfl

lemma natAssoc (f g : LinMap V V) (t : (tensorSpace V V).carrier) (y : V.carrier) :
    (tensorAssoc V V V).toFun (tPure ((tensorMap f g).toFun t) y) =
    (tensorMap f (tensorMap g (LinMap.id V))).toFun ((tensorAssoc V V V).toFun (tPure t y)) := by
  induction t using tind with
  | pure a b => simp
  | add a b ha hb => simp only [la, pa, ha, hb]

lemma vertical (f : LinMap A.V A.V) (a : A.V.carrier) :
    gsDv12 A (gsDv11 A f) a = (tensorSpace A.V (tensorSpace A.V A.V)).zero := by
  let T := tensorSpace A.V (tensorSpace A.V A.V)
  let i := LinMap.id A.V
  let L := left3 A A.comul
  let R := right3 A A.comul
  let p := tensorMap f i
  let q := tensorMap i f
  let u := tensorMap f (tensorMap i i)
  let v := tensorMap i p
  let w := tensorMap i q
  have h₁ (t : (tensorSpace A.V A.V).carrier) :
      (right3 A (gsDv11 A f)).toFun t =
      T.add (T.add (w.toFun (R.toFun t)) (T.neg (R.toFun (q.toFun t))))
        (v.toFun (R.toFun t)) := by
    induction t using tind with
    | pure x y => simp [T, w, v, R, i, p, q, right3, dv]
    | add x y hx hy =>
      simp only [la, hx, hy]
      simp only [va, vn]
      abel
  have h₂ (t : (tensorSpace A.V A.V).carrier) :
      (left3 A (gsDv11 A f)).toFun t =
      T.add (T.add (v.toFun (L.toFun t)) (T.neg (L.toFun (p.toFun t))))
        (u.toFun (L.toFun t)) := by
    induction t using tind with
    | pure x y => simp [T, u, v, L, i, p, left3, dv, natAssoc]
    | add x y hx hy =>
      simp only [la, hx, hy]
      simp only [va, vn]
      abel
  have h₃ (t : (tensorSpace A.V A.V).carrier) :
      L.toFun (q.toFun t) = w.toFun (L.toFun t) := by
    induction t using tind with
    | add x y hx hy => simp only [la, hx, hy]
    | pure x y =>
      simp [L, q, w, i, left3]
      generalize A.comul.toFun x = b
      induction b using tind with
      | pure a c => simp
      | add a c ha hc => simp only [pa, la, ha, hc]
  have h₄ (t : (tensorSpace A.V A.V).carrier) :
      R.toFun (p.toFun t) = u.toFun (R.toFun t) := by
    induction t using tind with
    | pure x y =>
      simp [R, p, u, i, right3]
      generalize A.comul.toFun y = b
      induction b using tind with
      | pure a c => simp
      | add a c ha hc => simp only [la, ap, ha, hc]
    | add x y hx hy => simp only [la, hx, hy]
  let D := gsDv11 A f
  change T.sub (T.add (T.sub ((right3 A D).toFun (A.comul.toFun a))
    (L.toFun (D.toFun a))) (R.toFun (D.toFun a))) ((left3 A D).toFun (A.comul.toFun a)) = T.zero
  have ca (x) : L.toFun (A.comul.toFun x) = R.toFun (A.comul.toFun x) := co A x
  dsimp only [D]
  have hd : (gsDv11 A f).toFun a = (tensorSpace A.V A.V).add
      ((tensorSpace A.V A.V).add (q.toFun (A.comul.toFun a))
        ((tensorSpace A.V A.V).neg (A.comul.toFun (f.toFun a))))
      (p.toFun (A.comul.toFun a)) := dv A f a
  rw [h₁, h₂, hd]
  simp only [LinSpace.sub, la, ln, h₃, h₄, ca]
  simp only [va, vn, vz]
  abel

lemma mix_right (f : LinMap A.V A.V) (x y : (tensorSpace A.V A.V).carrier) :
    (tensorMap (tensorLift A.mul) (gsDh11 A f)).toFun
      ((tensorMiddleSwap A.V).toFun (tPure x y)) =
    (tensorSpace A.V A.V).add
      ((tensorSpace A.V A.V).sub
        ((tensorMul A.mul).toFun x ((tensorMap (LinMap.id A.V) f).toFun y))
        ((tensorMap (LinMap.id A.V) f).toFun ((tensorMul A.mul).toFun x y)))
      ((tensorMul A.mul).toFun ((tensorMap (LinMap.id A.V) f).toFun x) y) := by
  induction x using tind with
  | add a b ha hb =>
    simp only [pa, la, ba, ha, hb, LinSpace.sub]
    simp only [va, vn]
    abel
  | pure a b =>
    induction y using tind with
    | add c d hc hd =>
      simp only [ap, la, ab, hc, hd, LinSpace.sub]
      simp only [va, vn]
      abel
    | pure c d => simp [dh, LinSpace.sub]

lemma mix_left (f : LinMap A.V A.V) (x y : (tensorSpace A.V A.V).carrier) :
    (tensorMap (gsDh11 A f) (tensorLift A.mul)).toFun
      ((tensorMiddleSwap A.V).toFun (tPure x y)) =
    (tensorSpace A.V A.V).add
      ((tensorSpace A.V A.V).sub
        ((tensorMul A.mul).toFun x ((tensorMap f (LinMap.id A.V)).toFun y))
        ((tensorMap f (LinMap.id A.V)).toFun ((tensorMul A.mul).toFun x y)))
      ((tensorMul A.mul).toFun ((tensorMap f (LinMap.id A.V)).toFun x) y) := by
  induction x using tind with
  | add a b ha hb =>
    simp only [pa, la, ba, ha, hb, LinSpace.sub]
    simp only [va, vn]
    abel
  | pure a b =>
    induction y using tind with
    | add c d hc hd =>
      simp only [ap, la, ab, hc, hd, LinSpace.sub]
      simp only [va, vn]
      abel
    | pure c d => simp [dh, LinSpace.sub]

lemma mixed (f : LinMap A.V A.V) (a b : A.V.carrier) :
    gsDv21 A (gsDh11 A f) a b = gsDh12 A (gsDv11 A f) a b := by
  simp only [gsDv21, comul2, comp, tp, mix_right, mix_left, gsDh12, dh, dv,
    LinSpace.sub, la, ln, A.comul_mul, ba, ab, bl, br]
  simp only [va, vn]
  abel

lemma negL (g : LinMap V W) (f : LinMap Z X) (t : (tensorSpace V Z).carrier) :
    (tensorMap (LinMap.negMap g) f).toFun t =
    (tensorSpace W X).neg ((tensorMap g f).toFun t) := by
  induction t using tind with
  | pure a b => simp [LinMap.negMap]
  | add a b ha hb =>
    simp only [la, ha, hb]
    simp only [va, vn, neg_add]

lemma negR (g : LinMap V W) (f : LinMap Z X) (t : (tensorSpace V Z).carrier) :
    (tensorMap g (LinMap.negMap f)).toFun t =
    (tensorSpace W X).neg ((tensorMap g f).toFun t) := by
  induction t using tind with
  | pure a b => simp [LinMap.negMap]
  | add a b ha hb =>
    simp only [la, ha, hb]
    simp only [va, vn, neg_add]

lemma negate (g : LinMap A.V (tensorSpace A.V A.V)) (a : A.V.carrier) :
    gsDv12 A (LinMap.negMap g) a =
    (tensorSpace A.V (tensorSpace A.V A.V)).neg (gsDv12 A g a) := by
  simp only [gsDv12, negL, negR, LinSpace.sub]
  simp only [LinMap.negMap, ln]
  simp only [va, vn]
  abel

lemma negateH (g : LinMap A.V (tensorSpace A.V A.V)) (a y : A.V.carrier) :
    gsDh12 A (LinMap.negMap g) a y =
      (tensorSpace A.V A.V).neg (gsDh12 A g a y) := by
  simp only [gsDh12, LinMap.negMap, LinSpace.sub, bl, br]
  simp only [va, vn]
  abel

lemma gauge (hc : IsCocommutative A) (f : LinMap A.V A.V) (x : A.V.carrier)
    (hx : IsPrimitive A x) :
    skewSymm A.V ((LinMap.negMap (gsDv11 A f)).toFun x) = (tensorSpace A.V A.V).zero := by
  unfold IsPrimitive at hx
  unfold IsCocommutative at hc
  simp [skewSymm, LinSpace.sub, LinMap.negMap, dv, hx, hc]
  simp only [va, vn, vz]
  abel

def mulL (x : A.V.carrier) : LinMap A.V A.V :=
  ⟨A.mul.toFun x, A.mul.map_add_right x, fun c => A.mul.map_smul_right c x⟩

def mulR (x : A.V.carrier) : LinMap A.V A.V :=
  ⟨fun y => A.mul.toFun y x, fun a b => A.mul.map_add_left a b x,
    fun c a => A.mul.map_smul_left c a x⟩

def tripleOp (f g : LinMap A.V A.V) :
    LinMap (tensorSpace A.V (tensorSpace A.V A.V)) (tensorSpace A.V (tensorSpace A.V A.V)) :=
  let i := LinMap.id A.V
  LinMap.addMap (LinMap.addMap (tensorMap f (tensorMap g i)) (tensorMap f (tensorMap i g)))
    (tensorMap i (tensorMap f g))

def act (x y : A.V.carrier) :=
  LinMap.addMap (tripleOp A (mulR A x) (mulR A y))
    (LinMap.negMap (tripleOp A (mulL A x) (mulL A y)))

abbrev comm (r t : (tensorSpace A.V A.V).carrier) :=
  (tensorSpace A.V A.V).sub ((tensorMul A.mul).toFun t r) ((tensorMul A.mul).toFun r t)

lemma rd (r : (tensorSpace A.V A.V).carrier) (a : A.V.carrier) :
    (rMatrixDelta A r).toFun a = comm A r (A.comul.toFun a) := rfl

lemma left3Act (x y : A.V.carrier) (hx : IsPrimitive A x)
    (t : (tensorSpace A.V A.V).carrier) :
    (tensorSpace A.V (tensorSpace A.V A.V)).add
      ((left3 A (rMatrixDelta A (tPure x y))).toFun t)
      ((left3 A A.comul).toFun (comm A (tPure x y) t)) =
    (act A x y).toFun ((left3 A A.comul).toFun t) := by
  induction t using tind with
  | add a b ha hb =>
    simp only [la]
    rw [← ha, ← hb]
    simp only [comm, LinSpace.sub, ba, ab, la, ln]
    simp only [va, vn]
    abel
  | pure a b =>
    unfold IsPrimitive at hx
    simp only [left3, comp, tp, ident, rd, comm, LinSpace.sub, tm, pa, pn,
      la, ln, A.comul_mul, hx, ba, ab]
    generalize A.comul.toFun a = s
    induction s using tind with
    | pure c d =>
      simp [act, tripleOp, LinMap.addMap, LinMap.negMap, mulL, mulR, A.one_mul, A.mul_one]
      simp only [va, vn]
      abel
    | add c d hc hd =>
      simp only [la, pa, ba, ab]
      rw [← hc, ← hd]
      simp only [va, vn]
      abel

lemma right3Act (x y : A.V.carrier) (hy : IsPrimitive A y)
    (t : (tensorSpace A.V A.V).carrier) :
    (tensorSpace A.V (tensorSpace A.V A.V)).add
      ((right3 A (rMatrixDelta A (tPure x y))).toFun t)
      ((right3 A A.comul).toFun (comm A (tPure x y) t)) =
    (act A x y).toFun ((right3 A A.comul).toFun t) := by
  induction t using tind with
  | add a b ha hb =>
    simp only [la]
    rw [← ha, ← hb]
    simp only [comm, LinSpace.sub, ba, ab, la, ln]
    simp only [va, vn]
    abel
  | pure a b =>
    unfold IsPrimitive at hy
    simp only [right3, tp, ident, rd, comm, LinSpace.sub, tm, ap, np,
      la, ln, A.comul_mul, hy, ba, ab]
    generalize A.comul.toFun b = s
    induction s using tind with
    | pure c d =>
      simp [act, tripleOp, LinMap.addMap, LinMap.negMap, mulL, mulR, A.one_mul, A.mul_one]
      simp only [va, vn]
      abel
    | add c d hc hd =>
      simp only [la, ap, ba, ab]
      rw [← hc, ← hd]
      simp only [va, vn]
      abel

lemma sn (c : K) (x : V.carrier) : V.smul c (V.neg x) = V.neg (V.smul c x) :=
  ((LinMap.negMap (LinMap.id V)).map_smul c x).symm

lemma subD (x y : A.V.carrier) (c : K)
    (D : LinMap A.V (tensorSpace A.V A.V))
    (hd : ∀ a, D.toFun a = (tensorSpace A.V A.V).smul c
      ((tensorSpace A.V A.V).sub ((rMatrixDelta A (tPure x y)).toFun a)
        ((rMatrixDelta A (tPure y x)).toFun a)))
    (hx : IsPrimitive A x) (hy : IsPrimitive A y) (a : A.V.carrier) :
    let T := tensorSpace A.V (tensorSpace A.V A.V)
    T.add ((left3 A D).toFun (A.comul.toFun a)) ((left3 A A.comul).toFun (D.toFun a)) =
    T.add ((right3 A D).toFun (A.comul.toFun a)) ((right3 A A.comul).toFun (D.toFun a)) := by
  let T := tensorSpace A.V (tensorSpace A.V A.V)
  let p := rMatrixDelta A (tPure x y)
  let q := rMatrixDelta A (tPure y x)
  have hL (t : (tensorSpace A.V A.V).carrier) :
      (left3 A D).toFun t = T.smul c
        (T.sub ((left3 A p).toFun t) ((left3 A q).toFun t)) := by
    induction t using tind with
    | pure u v => simp [T, left3, p, q, hd, LinSpace.sub]
    | add u v hu hv =>
      simp only [la, hu, hv]
      simp only [T, LinSpace.sub, LinSpace.smul_add, sn]
      simp only [va, vn]
      abel
  have hR (t : (tensorSpace A.V A.V).carrier) :
      (right3 A D).toFun t = T.smul c
        (T.sub ((right3 A p).toFun t) ((right3 A q).toFun t)) := by
    induction t using tind with
    | pure u v => simp [T, right3, p, q, hd, LinSpace.sub]
    | add u v hu hv =>
      simp only [la, hu, hv]
      simp only [T, LinSpace.sub, LinSpace.smul_add, sn]
      simp only [va, vn]
      abel
  have shuffle (b d e f : T.carrier) :
      T.add (T.smul c (T.sub b d)) (T.smul c (T.sub e f)) =
      T.smul c (T.sub (T.add b e) (T.add d f)) := by
    rw [← T.smul_add]
    congr 1
    simp only [LinSpace.sub, va, vn]
    abel
  dsimp only
  rw [hL, hR, hd]
  have submap (l : LinMap (tensorSpace A.V A.V) T) (s t) :
      l.toFun ((tensorSpace A.V A.V).sub s t) = T.sub (l.toFun s) (l.toFun t) := by
    rw [LinSpace.sub, la, ln, LinSpace.sub]
  rw [ls, ls (right3 A A.comul), submap, submap, shuffle, shuffle]
  dsimp only [p, q]
  rw [rd, rd, left3Act A x y hx, left3Act A y x hy, right3Act A x y hy,
    right3Act A y x hx, co]

lemma tzL (V W : LinSpace K) (g : LinMap Z X) (t : (tensorSpace V Z).carrier) :
    (tensorMap (LinMap.zeroMap V W) g).toFun t = (tensorSpace W X).zero := by
  induction t using tind with
  | pure a b => simp [LinMap.zeroMap]
  | add a b ha hb => rw [la, ha, hb, LinSpace.zero_add]

lemma tzR (V W : LinSpace K) (g : LinMap Z X) (t : (tensorSpace Z V).carrier) :
    (tensorMap g (LinMap.zeroMap V W)).toFun t = (tensorSpace X W).zero := by
  induction t using tind with
  | pure a b => simp [LinMap.zeroMap]
  | add a b ha hb => rw [la, ha, hb, LinSpace.zero_add]

lemma rCocycle (x y : A.V.carrier) (hx : IsPrimitive A x) (hy : IsPrimitive A y)
    (c : K) (D : LinMap A.V (tensorSpace A.V A.V))
    (hd : ∀ a, D.toFun a = (tensorSpace A.V A.V).smul c
      ((rMatrixDelta A ((tensorSpace A.V A.V).sub (tPure x y) (tPure y x))).toFun a)) :
    IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) D := by
  apply (deform A _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a b d
    simp [LinMap.zeroMap]
  · apply subD A x y c D _ hx hy
    intro a
    rw [hd]
    congr 1
    simp only [rd, comm, LinSpace.sub, ba, ab, bl, br]
    simp only [va, vn]
    abel
  · intro a b
    simp only [tzL, tzR]
    simp only [LinMap.zeroMap, lz, LinSpace.zero_add, hd, rd, comm, LinSpace.sub,
      A.comul_mul, bs, sb, ← LinSpace.smul_add]
    congr 1
    simp only [ba, ab, bl, br, massoc A.toAssocAlg]
    simp only [va, vn]
    abel

section Coordinates
variable [CharZero K]

lemma tri (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

omit [CharZero K] in
lemma expand (g : (Fin 3 → K) → (Fin 3 → K))
    (ha : ∀ x y, g (fun i => x i + y i) = fun i => g x i + g y i)
    (hs : ∀ c x, g (fun i => c * x i) = fun i => c * g x i)
    (x : Fin 3 → K) (j : Fin 3) :
    g x j = x 0 * g (sl2E K) j + x 1 * g (sl2H K) j + x 2 * g (sl2F K) j := by
  have he : x = fun i => x 0 * sl2E K i + x 1 * sl2H K i + x 2 * sl2F K i := by
    funext i
    rcases tri i with rfl | rfl | rfl <;> norm_num [sl2E, sl2H, sl2F]
  exact (congrArg (fun z => g z j) he).trans (by rw [ha, ha, hs, hs, hs])

def vec (a b c : K) (i : Fin 3) : K :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

omit [Field K] [CharZero K] in
@[local simp] lemma v0 (a b c : K) : vec a b c 0 = a := rfl
omit [Field K] [CharZero K] in
@[local simp] lemma v1 (a b c : K) : vec a b c 1 = b := rfl
omit [Field K] [CharZero K] in
@[local simp] lemma v2 (a b c : K) : vec a b c 2 = c := rfl

lemma firstWhitehead (δ : (Fin 3 → K) → (Fin 3 → K)) (h : IsSl2BialgCocycle δ) :
    ∃ r : Fin 3 → K, (∀ x, δ x = adLambda2 x r) ∧
      (∀ r', (∀ x, δ x = adLambda2 x r') → r' = r) := by
  let a := δ (sl2E K)
  let b := δ (sl2H K)
  let c := δ (sl2F K)
  have eq (x y : Fin 3 → K) (i : Fin 3) :
      sl2Bracket x y 0 * a i + sl2Bracket x y 1 * b i + sl2Bracket x y 2 * c i =
      adLambda2 x (δ y) i - adLambda2 y (δ x) i :=
    (expand δ h.1 h.2.1 _ i).symm.trans (congrFun (h.2.2 x y) i)
  have u := eq (sl2E K) (sl2F K)
  have v := eq (sl2H K) (sl2E K)
  have w := eq (sl2H K) (sl2F K)
  have u0 := u 0
  have u1 := u 1
  have u2 := u 2
  have v0 := v 0
  have v2 := v 2
  have w0 := w 0
  norm_num [a, b, c, sl2E, sl2F, sl2H, sl2Bracket, adLambda2] at u0 u1 u2 v0 v2 w0
  have ha : a 2 = 0 := by unfold a; linear_combination v2 / 4
  have hb : b 1 = 0 := by unfold b; linear_combination v0
  have hc : c 0 = 0 := by unfold c; linear_combination -w0 / 4
  have hd : c 2 = -a 0 := by
    unfold a c
    unfold b at hb
    linear_combination (u1 - hb) / 2
  have he : b 0 = c 1 := u0
  have hf : b 2 = a 1 := u2
  let r : Fin 3 → K := vec (c 1 / 2) (a 0) (-a 1 / 2)
  refine ⟨r, ?_, ?_⟩
  · intro x
    funext i
    rw [expand δ h.1 h.2.1]
    change x 0 * a i + x 1 * b i + x 2 * c i = _
    rcases tri i with rfl | rfl | rfl <;>
      norm_num [r, adLambda2, ha, hb, hc, hd, he, hf] <;> ring
  · intro t ht
    have h0 : c 1 = adLambda2 (sl2F K) t 1 := congrFun (ht _) _
    have h1 : a 0 = adLambda2 (sl2E K) t 0 := congrFun (ht _) _
    have h2 : a 1 = adLambda2 (sl2E K) t 1 := congrFun (ht _) _
    norm_num [sl2E, sl2F, adLambda2] at h0 h1 h2
    funext i
    rcases tri i with rfl | rfl | rfl <;> norm_num [r, h0, h1, h2]

lemma secondWhitehead (μ : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K))
    (h : IsSl2CE2Cocycle μ) :
    ∃ f : (Fin 3 → K) → (Fin 3 → K),
      (∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i) ∧
      (∀ c x, f (fun i => c * x i) = fun i => c * f x i) ∧
      (∀ x y i, μ x y i = sl2Bracket x (f y) i - sl2Bracket y (f x) i -
        f (sl2Bracket x y) i) := by
  let E := sl2E K
  let H := sl2H K
  let F := sl2F K
  let a := μ E H
  let b := μ E F
  let c := μ H F
  have sk (x y i) : μ x y i = -μ y x i := congrFun (h.1 x y) i
  have diag (x i) : μ x x i = 0 := by linear_combination sk x x i / 2
  have ex (x y i) : μ x y i = x 0 * μ E y i + x 1 * μ H y i + x 2 * μ F y i :=
    expand (fun z => μ z y) (fun u v => h.2.1 u v y) (fun t u => h.2.2.1 t u y) x i
  have dec (x y i) : μ x y i =
      (x 0 * y 1 - x 1 * y 0) * a i + (x 0 * y 2 - x 2 * y 0) * b i +
      (x 1 * y 2 - x 2 * y 1) * c i := by
    rw [ex, sk E y, sk H y, sk F y, ex y E, ex y H, ex y F, diag, diag, diag,
      sk H E, sk F E, sk F H]
    unfold a b c
    ring
  have ce (i : Fin 3) :
      sl2Bracket E c i - sl2Bracket H b i + sl2Bracket F a i = 0 := by
    have z := h.2.2.2 E H F i
    rw [ex (sl2Bracket E H), ex (sl2Bracket E F), ex (sl2Bracket H F),
      diag E, diag H, diag F, sk F E] at z
    unfold a b c E H F
    unfold E H F at z
    norm_num [sl2Bracket, sl2E, sl2H, sl2F] at z ⊢
    linear_combination z
  have z0 := ce 0
  have z1 := ce 1
  have z2 := ce 2
  norm_num [E, H, F, sl2Bracket, sl2E, sl2H, sl2F] at z0 z1 z2
  have b0 : b 0 = -c 1 := by linear_combination -z0 / 2
  have c2 : c 2 = a 0 := by linear_combination z1
  have b2 : b 2 = -a 1 := by linear_combination z2 / 2
  let f := fun x : Fin 3 → K =>
    vec (x 0 * (b 1 - a 0 / 2) + x 1 * c 1 + x 2 * (c 0 / 4))
      (x 1 * (-a 0 / 2)) (x 0 * (a 2 / 4) + x 1 * a 1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    funext i
    rcases tri i with rfl | rfl | rfl <;> simp [f] <;> ring
  · intro d x
    funext i
    rcases tri i with rfl | rfl | rfl <;> simp [f] <;> ring
  · intro x y i
    rw [dec]
    rcases tri i with rfl | rfl | rfl <;>
      norm_num [f, sl2Bracket, b0, c2, b2] <;> ring

lemma altSpan (T : Fin 3 → Fin 3 → Fin 3 → K) (h : IsAlternating3 T) :
    ∃ c : K, ∀ i j k, T i j k = c * cartan3Tensor K i j k := by
  have d₁ (i j) : T i i j = 0 := by linear_combination h.1 i i j / 2
  have d₂ (i j) : T i j j = 0 := by linear_combination h.2 i j j / 2
  have d₃ (i j) : T i j i = 0 := by rw [h.2 i i j, d₁, neg_zero]
  refine ⟨T 0 1 2, ?_⟩
  intro i j k
  rcases tri i with rfl | rfl | rfl <;> rcases tri j with rfl | rfl | rfl <;>
    rcases tri k with rfl | rfl | rfl <;>
    norm_num [cartan3Tensor, d₁, d₂, d₃, h.2 0 1 2, h.1 0 1 2, h.1 0 2 1,
      h.2 1 0 2, h.1 1 2 0]

end Coordinates

lemma cartAlt : IsAlternating3 (cartan3Tensor K) := by
  constructor <;> intro i j k <;>
    rcases tri i with rfl | rfl | rfl <;> rcases tri j with rfl | rfl | rfl <;>
    rcases tri k with rfl | rfl | rfl <;> norm_num [cartan3Tensor]

set_option maxHeartbeats 2000000 in
lemma invariant (x : Fin 3 → K) (i j k : Fin 3) :
    adTensor3 x (cartan3Tensor K) i j k = 0 := by
  rcases tri i with rfl | rfl | rfl <;> rcases tri j with rfl | rfl | rfl <;>
    rcases tri k with rfl | rfl | rfl <;>
    norm_num [adTensor3, sl2Bracket, cartan3Tensor, Fin.ext_iff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma yang (i j k : Fin 3) :
    cybTensor (rStdTensor K) i j k = -cartan3Tensor K i j k := by
  have hr (i : Fin 3) : rStdTensor K 1 i = 0 := by
    rcases tri i with rfl | rfl | rfl <;> rfl
  have hs (i : Fin 3) : rStdTensor K i 1 = 0 := by
    rcases tri i with rfl | rfl | rfl <;> rfl
  simp only [cybTensor, hr, hs, zero_mul, mul_zero, add_zero]
  rcases tri i with rfl | rfl | rfl <;> rcases tri j with rfl | rfl | rfl <;>
    rcases tri k with rfl | rfl | rfl <;>
    norm_num [rStdTensor, sl2Bracket, cartan3Tensor, Fin.ext_iff]


/- Construct the enveloping algebra by identifying expressions with equal
evaluations in every associative algebra with a Lie map from sl₂. -/
namespace Universal

structure Rep (K : Type) [Field K] where
  B : AssocAlg K
  gen : LinMap (sl2Space K) B.V
  lie : ∀ x y, B.V.sub (B.mul.toFun (gen.toFun x) (gen.toFun y))
    (B.mul.toFun (gen.toFun y) (gen.toFun x)) = gen.toFun (sl2Bracket x y)

inductive Expr (K : Type) where
  | zero
  | one
  | gen (x : Fin 3 → K)
  | add (a b : Expr K)
  | neg (a : Expr K)
  | smul (c : K) (a : Expr K)
  | mul (a b : Expr K)

def ev (P : Rep K) : Expr K → P.B.V.carrier
  | .zero => P.B.V.zero
  | .one => P.B.one
  | .gen x => P.gen.toFun x
  | .add a b => P.B.V.add (ev P a) (ev P b)
  | .neg a => P.B.V.neg (ev P a)
  | .smul c a => P.B.V.smul c (ev P a)
  | .mul a b => P.B.mul.toFun (ev P a) (ev P b)

def rel (x y : Expr K) := ∀ P : Rep K, ev P x = ev P y

def bin (f : Expr K → Expr K → Expr K)
    (l : ∀ x y z, rel x y → rel (f x z) (f y z))
    (r : ∀ x y z, rel y z → rel (f x y) (f x z)) (a b : Quot (@rel K _)) :
    Quot (@rel K _) :=
  Quot.lift (fun x => Quot.lift (fun y => Quot.mk rel (f x y))
    (fun y z h => Quot.sound (r x y z h)) b)
    (fun x y h => Quot.inductionOn b fun z => Quot.sound (l x y z h)) a

def space (K : Type) [Field K] : LinSpace K where
  carrier := Quot (@rel K _)
  zero := Quot.mk rel .zero
  add := bin .add
    (fun _ _ z h P => congrArg (fun w => P.B.V.add w (ev P z)) (h P))
    (fun x _ _ h P => congrArg (P.B.V.add (ev P x)) (h P))
  neg := Quot.lift (fun x => Quot.mk rel (.neg x))
    (fun _ _ h => Quot.sound (fun P => congrArg P.B.V.neg (h P)))
  smul c := Quot.lift (fun x => Quot.mk rel (.smul c x))
    (fun _ _ h => Quot.sound (fun P => congrArg (P.B.V.smul c) (h P)))
  add_assoc x y z := Quot.inductionOn x fun x => Quot.inductionOn y fun y => Quot.inductionOn z fun z => 
    Quot.sound (fun P => P.B.V.add_assoc (ev P x) (ev P y) (ev P z))
  add_comm x y := Quot.inductionOn x fun x => Quot.inductionOn y fun y => 
    Quot.sound (fun P => P.B.V.add_comm (ev P x) (ev P y))
  zero_add x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.V.zero_add (ev P x))
  add_left_neg x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.V.add_left_neg (ev P x))
  smul_add c x y := Quot.inductionOn x fun x => Quot.inductionOn y fun y => 
    Quot.sound (fun P => P.B.V.smul_add c (ev P x) (ev P y))
  add_smul c d x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.V.add_smul c d (ev P x))
  mul_smul c d x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.V.mul_smul c d (ev P x))
  one_smul x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.V.one_smul (ev P x))

def prod (K : Type) [Field K] : BilinMap (space K) (space K) (space K) where
  toFun := bin .mul
    (fun _ _ z h P => congrArg (fun w => P.B.mul.toFun w (ev P z)) (h P))
    (fun x _ _ h P => congrArg (P.B.mul.toFun (ev P x)) (h P))
  map_add_left x y z := Quot.inductionOn x fun x => Quot.inductionOn y fun y => Quot.inductionOn z fun z => 
    Quot.sound (fun P => P.B.mul.map_add_left (ev P x) (ev P y) (ev P z))
  map_smul_left c x y := Quot.inductionOn x fun x => Quot.inductionOn y fun y => 
    Quot.sound (fun P => P.B.mul.map_smul_left c (ev P x) (ev P y))
  map_add_right x y z := Quot.inductionOn x fun x => Quot.inductionOn y fun y => Quot.inductionOn z fun z => 
    Quot.sound (fun P => P.B.mul.map_add_right (ev P x) (ev P y) (ev P z))
  map_smul_right c x y := Quot.inductionOn x fun x => Quot.inductionOn y fun y => 
    Quot.sound (fun P => P.B.mul.map_smul_right c (ev P x) (ev P y))

def alg (K : Type) [Field K] : AssocAlg K where
  V := space K
  one := Quot.mk rel .one
  mul := prod K
  mul_assoc x y z := Quot.inductionOn x fun x => Quot.inductionOn y fun y => Quot.inductionOn z fun z => 
    Quot.sound (fun P => P.B.mul_assoc (ev P x) (ev P y) (ev P z))
  one_mul x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.one_mul (ev P x))
  mul_one x := Quot.inductionOn x fun x => 
    Quot.sound (fun P => P.B.mul_one (ev P x))

def inc (K : Type) [Field K] : LinMap (sl2Space K) (alg K).V where
  toFun x := Quot.mk rel (.gen x)
  map_add x y := Quot.sound (fun P => P.gen.map_add x y)
  map_smul c x := Quot.sound (fun P => P.gen.map_smul c x)

lemma bracket (x y : Fin 3 → K) :
    (alg K).V.sub ((alg K).mul.toFun ((inc K).toFun x) ((inc K).toFun y))
      ((alg K).mul.toFun ((inc K).toFun y) ((inc K).toFun x)) =
    (inc K).toFun (sl2Bracket x y) := Quot.sound (fun P => P.lie x y)

def lift (P : Rep K) : LinMap (alg K).V P.B.V where
  toFun := Quot.lift (ev P) (fun _ _ h => h P)
  map_add x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul _ x := Quot.inductionOn x fun _ => rfl

lemma liftMul (P : Rep K) (x y : (alg K).V.carrier) :
    (lift P).toFun ((alg K).mul.toFun x y) = P.B.mul.toFun ((lift P).toFun x) ((lift P).toFun y) :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

lemma generated {P : (alg K).V.carrier → Prop}
    (one : P (alg K).one) (zero : P (alg K).V.zero)
    (plus : ∀ a b, P a → P b → P ((alg K).V.add a b))
    (neg : ∀ a, P a → P ((alg K).V.neg a))
    (scale : ∀ c a, P a → P ((alg K).V.smul c a))
    (step : ∀ x a, P a → P ((alg K).mul.toFun ((inc K).toFun x) a))
    (a : (alg K).V.carrier) : P a := by
  let U := alg K
  have aux (z : U.V.carrier) : ∀ b, P b → P (U.mul.toFun z b) := by
    let q : Expr K → U.V.carrier := Quot.mk rel
    refine Quot.inductionOn z fun e => ?_
    induction e with
    | zero =>
      intro b _
      change P (U.mul.toFun U.V.zero b)
      rw [bzl]
      exact zero
    | one =>
      intro b hb
      change P (U.mul.toFun U.one b)
      rwa [U.one_mul]
    | gen x => exact step x
    | add u v hu hv =>
      intro b hb
      change P (U.mul.toFun (U.V.add (q u) (q v)) b)
      rw [ba]
      exact plus _ _ (hu b hb) (hv b hb)
    | neg u hu =>
      intro b hb
      change P (U.mul.toFun (U.V.neg (q u)) b)
      rw [bl]
      exact neg _ (hu b hb)
    | smul c u hu =>
      intro b hb
      change P (U.mul.toFun (U.V.smul c (q u)) b)
      rw [bs]
      exact scale _ _ (hu b hb)
    | mul u v hu hv =>
      intro b hb
      change P (U.mul.toFun (U.mul.toFun (q u) (q v)) b)
      rw [U.mul_assoc]
      exact hu _ (hv b hb)
  simpa only [U.mul_one] using aux a U.one one

def diag (K : Type) [Field K] : LinMap (sl2Space K) (tensorSpace (alg K).V (alg K).V) where
  toFun x := (tensorSpace (alg K).V (alg K).V).add
    (tPure ((inc K).toFun x) (alg K).one) (tPure (alg K).one ((inc K).toFun x))
  map_add x y := by
    simp only [la, pa, ap]
    simp only [va]
    abel
  map_smul c x := by rw [ls, ps, sp, LinSpace.smul_add]

def diagonal (K : Type) [Field K] : Rep K where
  B := square (alg K)
  gen := diag K
  lie x y := by
    change (tensorSpace (alg K).V (alg K).V).sub
      ((tensorMul (alg K).mul).toFun ((diag K).toFun x) ((diag K).toFun y))
      ((tensorMul (alg K).mul).toFun ((diag K).toFun y) ((diag K).toFun x)) =
      (diag K).toFun (sl2Bracket x y)
    simp only [diag]
    rw [← bracket x y]
    simp only [LinSpace.sub, ba, ab, tm, (alg K).one_mul, (alg K).mul_one,
      pa, ap, pn, np]
    simp only [va, vn]
    abel

def delta (K : Type) [Field K] : LinMap (alg K).V (tensorSpace (alg K).V (alg K).V) :=
  lift (diagonal K)

lemma prim (x : Fin 3 → K) :
    (delta K).toFun ((inc K).toFun x) =
    (tensorSpace (alg K).V (alg K).V).add
      (tPure ((inc K).toFun x) (alg K).one) (tPure (alg K).one ((inc K).toFun x)) := rfl

lemma unital :
    (delta K).toFun (alg K).one = tPure (alg K).one (alg K).one := rfl

lemma mult (a b : (alg K).V.carrier) :
    (delta K).toFun ((alg K).mul.toFun a b) =
    (tensorMul (alg K).mul).toFun ((delta K).toFun a) ((delta K).toFun b) :=
  liftMul (diagonal K) a b

lemma onGenerators (f g : LinMap (alg K).V W)
    (h1 : f.toFun (alg K).one = g.toFun (alg K).one)
    (hs : ∀ x a, f.toFun a = g.toFun a →
      f.toFun ((alg K).mul.toFun ((inc K).toFun x) a) =
      g.toFun ((alg K).mul.toFun ((inc K).toFun x) a)) (a) :
    f.toFun a = g.toFun a := by
  refine generated (P := fun z => f.toFun z = g.toFun z) h1 ?_ ?_ ?_ ?_ hs a
  · rw [lz, lz]
  · intro u v hu hv
    rw [la, la, hu, hv]
  · intro u hu
    rw [ln, ln, hu]
  · intro c u hu
    rw [ls, ls, hu]

lemma flipMul (B : AssocAlg K) (a b : (tensorSpace B.V B.V).carrier) :
    (tensorSwap B.V B.V).toFun ((tensorMul B.mul).toFun a b) =
    (tensorMul B.mul).toFun ((tensorSwap B.V B.V).toFun a) ((tensorSwap B.V B.V).toFun b) := by
  induction a using tind with
  | add x y hx hy => simp only [ba, la, hx, hy]
  | pure x y =>
    induction b using tind with
    | add u v hu hv => simp only [ab, la, hu, hv]
    | pure u v => rfl

lemma symmetric (a : (alg K).V.carrier) :
    (tensorSwap (alg K).V (alg K).V).toFun ((delta K).toFun a) = (delta K).toFun a := by
  refine onGenerators (LinMap.comp (tensorSwap _ _) (delta K)) (delta K) ?_ ?_ a
  · rfl
  · intro x b hb
    simp only [comp] at hb ⊢
    rw [mult, flipMul, hb, prim x, la, sw, sw, LinSpace.add_comm]

abbrev dl (K : Type) [Field K] :=
  LinMap.comp (tensorAssoc (alg K).V (alg K).V (alg K).V)
    (tensorMap (delta K) (LinMap.id (alg K).V))

abbrev dr (K : Type) [Field K] :=
  tensorMap (LinMap.id (alg K).V) (delta K)

def lm (x : (alg K).V.carrier) : LinMap (alg K).V (alg K).V :=
  ⟨(alg K).mul.toFun x, (alg K).mul.map_add_right x, fun c => (alg K).mul.map_smul_right c x⟩

def total (x : Fin 3 → K) :=
  let i := LinMap.id (alg K).V
  let f := lm ((inc K).toFun x)
  LinMap.addMap (LinMap.addMap (tensorMap f (tensorMap i i)) (tensorMap i (tensorMap f i)))
    (tensorMap i (tensorMap i f))

lemma dlStep (x : Fin 3 → K) (t : (tensorSpace (alg K).V (alg K).V).carrier) :
    (dl K).toFun ((tensorMul (alg K).mul).toFun ((delta K).toFun ((inc K).toFun x)) t) =
    (total x).toFun ((dl K).toFun t) := by
  induction t using tind with
  | add a b ha hb => simp only [ab, la, ha, hb]
  | pure a b =>
    simp [dl, mult, prim, (alg K).one_mul]
    generalize (delta K).toFun a = s
    induction s using tind with
    | pure u v =>
      simp [total, lm, LinMap.addMap, (alg K).one_mul]
    | add u v hu hv =>
      simp only [ab, pa, la]
      rw [← hu, ← hv]
      simp only [va]
      abel

lemma drStep (x : Fin 3 → K) (t : (tensorSpace (alg K).V (alg K).V).carrier) :
    (dr K).toFun ((tensorMul (alg K).mul).toFun ((delta K).toFun ((inc K).toFun x)) t) =
    (total x).toFun ((dr K).toFun t) := by
  induction t using tind with
  | add a b ha hb => simp only [ab, la, ha, hb]
  | pure a b =>
    simp [dr, mult, prim, (alg K).one_mul]
    generalize (delta K).toFun b = s
    induction s using tind with
    | pure u v =>
      simp [total, lm, LinMap.addMap, (alg K).one_mul]
      simp only [va]
      abel
    | add u v hu hv =>
      simp only [ab, ap, la]
      rw [← hu, ← hv]
      simp only [va]
      abel

lemma coassociative (a : (alg K).V.carrier) :
    (dl K).toFun ((delta K).toFun a) = (dr K).toFun ((delta K).toFun a) := by
  refine onGenerators (LinMap.comp (dl K) (delta K)) (LinMap.comp (dr K) (delta K)) ?_ ?_ a
  · rfl
  · intro x b hb
    rw [comp _ (dl K), comp _ (dr K)] at hb ⊢
    rw [mult, dlStep x, drStep x, hb]

def U (K : Type) [Field K] : Bialgebra K where
  toAssocAlg := alg K
  comul := delta K
  coassoc := coassociative
  comul_one := unital
  comul_mul := mult

lemma existsU : ∃ (B : Bialgebra K) (ι : LinMap (sl2Space K) B.V),
    IsUniversalEnvelopingSl2 B ι := by
  refine ⟨U K, inc K, symmetric, prim, bracket, ?_⟩
  intro B φ h
  let P : Rep K := ⟨B, φ, h⟩
  exact ⟨lift P, rfl, liftMul P, fun _ => rfl⟩

end Universal

/- Detect the skew tensor by multiplication followed by the adjoint representation. -/
lemma extMap {f g : LinMap V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  exact LinMap.mk.injEq _ _ _ _ _ _ |>.mpr (funext h)

def endAlg (V : LinSpace K) : AssocAlg K where
  V := homSpace V V
  one := LinMap.id V
  mul :=
    { toFun := LinMap.comp
      map_add_left := fun _ _ _ => rfl
      map_smul_left := fun _ _ _ => rfl
      map_add_right := fun f g h => extMap fun x => f.map_add (g.toFun x) (h.toFun x)
      map_smul_right := fun c f g => extMap fun x => f.map_smul c (g.toFun x) }
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl

def adjoint (K : Type) [Field K] : LinMap (sl2Space K) (endAlg (sl2Space K)).V where
  toFun x :=
    { toFun := fun y => sl2Bracket x y
      map_add := by
        intro y z
        funext i
        rcases tri i with rfl | rfl | rfl <;> simp [sl2Space, sl2Bracket] <;> ring
      map_smul := by
        intro c y
        funext i
        rcases tri i with rfl | rfl | rfl <;> simp [sl2Space, sl2Bracket] <;> ring }
  map_add := by
    intro x y
    apply extMap
    intro z
    funext i
    rcases tri i with rfl | rfl | rfl <;>
      simp [endAlg, homSpace, LinMap.addMap, sl2Space, sl2Bracket] <;> ring
  map_smul := by
    intro c x
    apply extMap
    intro z
    funext i
    rcases tri i with rfl | rfl | rfl <;>
      simp [endAlg, homSpace, LinMap.smulMap, sl2Space, sl2Bracket] <;> ring

lemma adjLie (x y : (sl2Space K).carrier) :
    let B := endAlg (sl2Space K)
    let φ := adjoint K
    B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y)) (B.mul.toFun (φ.toFun y) (φ.toFun x)) =
    φ.toFun (sl2Bracket x y) := by
  apply extMap
  intro z
  funext i
  change sl2Bracket x (sl2Bracket y z) i + -sl2Bracket y (sl2Bracket x z) i =
    sl2Bracket (sl2Bracket x y) z i
  rcases tri i with rfl | rfl | rfl <;> simp [sl2Bracket] <;> ring

def wedge (x y : V.carrier) := (tensorSpace V V).sub (tPure x y) (tPure y x)

lemma nonvanishing [CharZero K] (ι : LinMap (sl2Space K) A.V) (hu : IsUniversalEnvelopingSl2 A ι) :
    wedge (ι.toFun (sl2H K)) (ι.toFun (sl2E K)) ≠ (tensorSpace A.V A.V).zero := by
  intro he
  obtain ⟨ψ, _, _, hψ⟩ := hu.2.2.2 (endAlg (sl2Space K)) (adjoint K) adjLie
  have hm := congrArg (tensorLift A.mul).toFun he
  simp only [wedge, LinSpace.sub, la, ln, tl, lz] at hm
  have hz : ι.toFun (sl2Bracket (sl2H K) (sl2E K)) = A.V.zero :=
    (hu.2.2.1 (sl2H K) (sl2E K)).symm.trans hm
  have hf := (hψ (sl2Bracket (sl2H K) (sl2E K))).symm.trans
    ((congrArg ψ.toFun hz).trans (lz ψ))
  have hc := congrArg (fun f : LinMap (sl2Space K) (sl2Space K) => f.toFun (sl2F K)) hf
  have hk := congrFun hc 1
  change sl2Bracket (sl2Bracket (sl2H K) (sl2E K)) (sl2F K) 1 = 0 at hk
  norm_num [sl2H, sl2E, sl2F, sl2Bracket] at hk

lemma adjWedge (ι : LinMap (sl2Space K) A.V) (hu : IsUniversalEnvelopingSl2 A ι)
    (x y z : (sl2Space K).carrier) :
    (rMatrixDelta A (wedge (ι.toFun x) (ι.toFun y))).toFun (ι.toFun z) =
    (tensorSpace A.V A.V).add
      (wedge (ι.toFun (sl2Bracket z x)) (ι.toFun y))
      (wedge (ι.toFun x) (ι.toFun (sl2Bracket z y))) := by
  have hz := hu.2.1 z
  unfold IsPrimitive at hz
  rw [rd, hz, ← hu.2.2.1 z x, ← hu.2.2.1 z y]
  simp only [wedge, comm, LinSpace.sub, ba, ab, br, bl, tm, A.one_mul, A.mul_one,
    pa, ap, pn, np]
  simp only [va, vn]
  abel

lemma minusOne (x : V.carrier) : V.smul (-1) x = V.neg x := by
  apply an
  have h : V.smul 0 x = V.zero := az (by rw [← V.add_smul, zero_add])
  calc
    _ = V.add (V.smul (-1) x) (V.smul 1 x) := by rw [V.one_smul]
    _ = _ := by rw [← V.add_smul, neg_add_cancel, h]

lemma skewHalf [CharZero K] (x y : V.carrier) :
    let S := tensorSpace V V
    skewSymm V (S.smul (-(((2 : Nat) : K)⁻¹)) (S.neg (wedge x y))) = wedge x y := by
  let S := tensorSpace V V
  have he : (tensorSwap V V).toFun (wedge x y) = S.neg (wedge x y) := by
    simp only [wedge, LinSpace.sub, la, ln, sw]
    simp only [va, vn]
    abel
  have nn (a : S.carrier) : S.neg (S.neg a) = a := by simp only [vn, neg_neg]
  let c := -(((2 : Nat) : K)⁻¹)
  have hc : c + c = -1 := by norm_num [c]
  change S.sub (S.smul c (S.neg (wedge x y)))
    ((tensorSwap V V).toFun (S.smul c (S.neg (wedge x y)))) = wedge x y
  rw [LinSpace.sub, ls, ln, he, nn, ← sn, ← S.add_smul, hc, minusOne, nn]

lemma brEE : sl2Bracket (sl2E K) (sl2E K) = (sl2Space K).zero := by
  funext i
  change sl2Bracket _ _ i = 0
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2E]
lemma brFF : sl2Bracket (sl2F K) (sl2F K) = (sl2Space K).zero := by
  funext i
  change sl2Bracket _ _ i = 0
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2F]
lemma brEF : sl2Bracket (sl2E K) (sl2F K) = sl2H K := by
  funext i
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2E, sl2F, sl2H]
lemma brFE : sl2Bracket (sl2F K) (sl2E K) = (sl2Space K).neg (sl2H K) := by
  funext i
  change sl2Bracket _ _ i = -sl2H K i
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2E, sl2F, sl2H]
lemma brHE : sl2Bracket (sl2H K) (sl2E K) = (sl2Space K).add (sl2E K) (sl2E K) := by
  funext i
  change sl2Bracket _ _ i = sl2E K i + sl2E K i
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2E, sl2H]
lemma brHF : sl2Bracket (sl2H K) (sl2F K) =
    (sl2Space K).neg ((sl2Space K).add (sl2F K) (sl2F K)) := by
  funext i
  change sl2Bracket _ _ i = -(sl2F K i + sl2F K i)
  rcases tri i with rfl | rfl | rfl <;> norm_num [sl2Bracket, sl2F, sl2H]

lemma evalStd [CharZero K] (ι : LinMap (sl2Space K) A.V) (hu : IsUniversalEnvelopingSl2 A ι) :
    let e := ι.toFun (sl2E K)
    let h := ι.toFun (sl2H K)
    let f := ι.toFun (sl2F K)
    let D := LinMap.smulMap (-(((2 : Nat) : K)⁻¹)) (rMatrixDelta A (wedge e f))
    skewSymm A.V (D.toFun e) = wedge h e ∧
    skewSymm A.V (D.toFun f) = wedge h f ∧
    skewSymm A.V (D.toFun h) = (tensorSpace A.V A.V).zero := by
  intro e h f D
  let S := tensorSpace A.V A.V
  let d := rMatrixDelta A (wedge e f)
  have he : d.toFun e = S.neg (wedge h e) := by
    unfold d e h f S
    rw [adjWedge A ι hu (sl2E K) (sl2F K) (sl2E K), brEE, brEF, lz]
    simp only [wedge, LinSpace.sub, pz, zp]
    simp only [va, vn, vz]
    abel
  have hf : d.toFun f = S.neg (wedge h f) := by
    unfold d f h e S
    rw [adjWedge A ι hu (sl2E K) (sl2F K) (sl2F K), brFE, brFF, lz, ln ι (sl2H K)]
    simp only [wedge, LinSpace.sub, pz, zp, pn, np]
    simp only [va, vn, vz]
    abel
  have hh : d.toFun h = S.zero := by
    unfold d h e f S
    rw [adjWedge A ι hu (sl2E K) (sl2F K) (sl2H K), brHE, brHF,
      la ι (sl2E K) (sl2E K), ln ι ((sl2Space K).add (sl2F K) (sl2F K)),
      la ι (sl2F K) (sl2F K)]
    simp only [wedge, LinSpace.sub, pa, ap, pn, np]
    simp only [va, vn, vz]
    abel
  have dz (c : K) : S.smul c S.zero = S.zero := ((LinMap.zeroMap S S).map_smul c S.zero).symm
  have dd (a) : D.toFun a = S.smul (-(((2 : Nat) : K)⁻¹)) (d.toFun a) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [dd, he]
    exact skewHalf h e
  · rw [dd, hf]
    exact skewHalf h f
  · rw [dd, hh, dz]
    exact (show S.sub S.zero ((tensorSwap A.V A.V).toFun S.zero) = S.zero by
      rw [LinSpace.sub, lz, zn, S.zero_add])

theorem bicomplex :
    (∀ (A : Bialgebra K),
      (∀ (f : LinMap A.V A.V),
        (∀ a b c, gsDh21 A (gsDh11 A f) a b c = A.V.zero) ∧
        (∀ a, gsDv12 A (gsDv11 A f) a = (tensorSpace A.V (tensorSpace A.V A.V)).zero) ∧
        (∀ a b, gsDv21 A (gsDh11 A f) a b = gsDh12 A (gsDv11 A f) a b) ∧
        IsGS2Cocycle A (gsDh11 A f) (LinMap.negMap (gsDv11 A f))) ∧
      (∀ (m₁ : LinMap (tensorSpace A.V A.V) A.V) (Δ₁ : LinMap A.V (tensorSpace A.V A.V)),
        IsGS2Cocycle A m₁ Δ₁ ↔ IsFirstOrderDeform A m₁ Δ₁)) := by
  intro B
  refine ⟨?_, deform B⟩
  intro f
  refine ⟨horizontal B f, vertical B f, mixed B f, horizontal B f, ?_, ?_⟩
  · intro a
    rw [negate, vertical, zn]
  · intro a b
    rw [mixed, negateH, LinSpace.add_comm, LinSpace.add_left_neg]

theorem matrices :
    (∀ (A : Bialgebra K), IsCocommutative A →
      (∀ (f : LinMap A.V A.V) (x : A.V.carrier), IsPrimitive A x →
        skewSymm A.V ((LinMap.negMap (gsDv11 A f)).toFun x) = (tensorSpace A.V A.V).zero) ∧
      (∀ (x y : A.V.carrier), IsPrimitive A x → IsPrimitive A y →
        let r := (tensorSpace A.V A.V).sub (tPure x y) (tPure y x)
        IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (rMatrixDelta A r))) := by
  intro B hc
  refine ⟨gauge B hc, ?_⟩
  intro x y hx hy r
  exact rCocycle B x y hx hy 1 _ (fun a => ((tensorSpace B.V B.V).one_smul _).symm)

theorem whitehead [CharZero K] :
    ((∀ δ, IsSl2BialgCocycle (K := K) δ →
        ∃ r : Fin 3 → K, (∀ x, δ x = adLambda2 x r) ∧
          (∀ r', (∀ x, δ x = adLambda2 x r') → r' = r)) ∧
     (∀ μ, IsSl2CE2Cocycle (K := K) μ →
        ∃ f : (Fin 3 → K) → (Fin 3 → K),
          (∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i) ∧
          (∀ c x, f (fun i => c * x i) = fun i => c * f x i) ∧
          (∀ x y i, μ x y i =
            sl2Bracket x (f y) i - sl2Bracket y (f x) i - f (sl2Bracket x y) i)) ∧
     (IsAlternating3 (cartan3Tensor K) ∧
      (∀ x i j k, adTensor3 x (cartan3Tensor K) i j k = 0) ∧
      (∀ T : Fin 3 → Fin 3 → Fin 3 → K,
        IsAlternating3 T → (∀ x i j k, adTensor3 x T i j k = 0) →
        ∃ c : K, ∀ i j k, T i j k = c * cartan3Tensor K i j k) ∧
      (∀ i j k, cybTensor (rStdTensor K) i j k = -cartan3Tensor K i j k) ∧
      cartan3Tensor K 0 1 2 ≠ 0)) := by
  refine ⟨firstWhitehead, secondWhitehead, cartAlt, invariant, ?_, yang, ?_⟩
  · exact fun T h _ => altSpan T h
  · exact one_ne_zero

theorem enveloping [CharZero K] :
    ((∃ (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V), IsUniversalEnvelopingSl2 U ι) ∧
     (∀ (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V), IsUniversalEnvelopingSl2 U ι →
        let eU := ι.toFun (sl2E K)
        let hU := ι.toFun (sl2H K)
        let fU := ι.toFun (sl2F K)
        let rU := (tensorSpace U.V U.V).sub (tPure eU fU) (tPure fU eU)
        let Δ_std := LinMap.smulMap (-(((2 : Nat) : K)⁻¹)) (rMatrixDelta U rU)
        let m₀ := LinMap.zeroMap (tensorSpace U.V U.V) U.V
        IsGS2Cocycle U m₀ Δ_std ∧
        ¬ IsGS2Coboundary U m₀ Δ_std ∧
        skewSymm U.V (Δ_std.toFun eU) = (tensorSpace U.V U.V).sub (tPure hU eU) (tPure eU hU) ∧
        skewSymm U.V (Δ_std.toFun fU) = (tensorSpace U.V U.V).sub (tPure hU fU) (tPure fU hU) ∧
        skewSymm U.V (Δ_std.toFun hU) = (tensorSpace U.V U.V).zero)) := by
  refine ⟨Universal.existsU, ?_⟩
  intro B ι hu e h f r D m
  have hs := evalStd B ι hu
  refine ⟨rCocycle B e f (hu.2.1 _) (hu.2.1 _) (-(((2 : Nat) : K)⁻¹)) D (fun _ => rfl),
    ?_, hs⟩
  rintro ⟨g, _, hg⟩
  apply nonvanishing B ι hu
  have he : skewSymm B.V (D.toFun e) = wedge h e := hs.1
  rw [← he, hg]
  exact gauge B hu.1 g e (hu.2.1 (sl2E K))

end Quantum

theorem OMA.solution : type_of% @OMA.S_mo_447275.main := by
  intro K _ hc
  let : CharZero K := charZero_of_inj_zero (by
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact (hc n h).elim)
  exact ⟨Quantum.bicomplex, Quantum.matrices, Quantum.whitehead, Quantum.enveloping⟩

