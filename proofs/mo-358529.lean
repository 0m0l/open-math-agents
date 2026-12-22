import OMAStatements.S_mo_358529
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Disproof of MathOverflow 358529 (`OMA.S_mo_358529.main`):

Let `R` be the 256-element finite ring
  `T_2(Z/4Z) x_{Z/2Z} T_2(Z/2Z)`
whose elements are quintuples `(a, b, c, d, f) : ZMod 4 x ZMod 4 x ZMod 4 x ZMod 2 x ZMod 2`
with componentwise addition and multiplication
  `(a1, b1, c1, d1, f1) * (a2, b2, c2, d2, f2)`
  `= (a1*a2, a1*b2 + b1*c2, c1*c2, (c1 mod 2)*d2 + d1*f2, f1*f2)`.

1. `R` is finite, hence both `R` and `R^op` are Artinian rings.
2. `R` is a 1-syzygy as an `R`-bimodule (left `R tensor_Z R^op`-module):
   the elements `u1 = e12 tensor op e11 + e22 tensor op e12` and
   `u2 = e23 tensor op e22 + e33 tensor op e23` in `R tensor_Z R^op`
   centralize `R`, defining an injective `R tensor_Z R^op`-linear map
   `R -> (R tensor_Z R^op) x (R tensor_Z R^op)`.
3. `R` does NOT have dominant dimension >= 1:
   any embedding `R -> I` into a projective-injective left `R`-module `I`
   splits off the projective summand `P3 = R e33` (of additive exponent 2)
   as a direct summand of `I`, forcing `P3` to be injective; this contradicts
   that the inclusion `2(Z/4Z) -> Z/4Z` of left `R`-modules (acting via `c`)
   cannot extend `2 -> e23` into `P3`.
-/

namespace MO358529

open scoped TensorProduct
open OMA.S_mo_358529

/-- The canonical ring homomorphism `ZMod 4 ->+* ZMod 2`. -/
def c42 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- Elements of the counterexample ring `R` of cardinality 256. -/
structure R where
  a : ZMod 4
  b : ZMod 4
  c : ZMod 4
  d : ZMod 2
  f : ZMod 2

lemma R.ext {x y : R} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) (hf : x.f = y.f) : x = y := by
  cases x
  cases y
  simp only at ha hb hc hd hf
  subst ha hb hc hd hf
  rfl

instance : Zero R := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One R := ⟨⟨1, 0, 1, 0, 1⟩⟩
instance : Add R := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.f + y.f⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d, -x.f⟩⟩
instance : Sub R := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d, x.f - y.f⟩⟩
instance : Mul R :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c,
               c42 x.c * y.d + x.d * y.f, x.f * y.f⟩⟩

instance : AddCommGroup R where
  add := (· + ·)
  add_assoc x y z := R.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add x := R.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := R.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := R.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel x := R.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := R.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)

instance : Ring R where
  mul := (· * ·)
  mul_assoc x y z := by
    apply R.ext
    · exact mul_assoc _ _ _
    · change x.a * y.a * z.b + (x.a * y.b + x.b * y.c) * z.c =
             x.a * (y.a * z.b + y.b * z.c) + x.b * (y.c * z.c)
      ring
    · exact mul_assoc _ _ _
    · change c42 (x.c * y.c) * z.d + (c42 x.c * y.d + x.d * y.f) * z.f =
             c42 x.c * (c42 y.c * z.d + y.d * z.f) + x.d * (y.f * z.f)
      rw [map_mul]
      ring
    · exact mul_assoc _ _ _
  one := 1
  one_mul x := by
    apply R.ext
    · exact one_mul _
    · change 1 * x.b + 0 * x.c = x.b; ring
    · exact one_mul _
    · change c42 1 * x.d + 0 * x.f = x.d; rw [map_one]; ring
    · exact one_mul _
  mul_one x := by
    apply R.ext
    · exact mul_one _
    · change x.a * 0 + x.b * 1 = x.b; ring
    · exact mul_one _
    · change c42 x.c * 0 + x.d * 1 = x.d; ring
    · exact mul_one _
  left_distrib x y z := by
    apply R.ext
    · exact left_distrib _ _ _
    · change x.a * (y.b + z.b) + x.b * (y.c + z.c) =
             (x.a * y.b + x.b * y.c) + (x.a * z.b + x.b * z.c)
      ring
    · exact left_distrib _ _ _
    · change c42 x.c * (y.d + z.d) + x.d * (y.f + z.f) =
             (c42 x.c * y.d + x.d * y.f) + (c42 x.c * z.d + x.d * z.f)
      ring
    · exact left_distrib _ _ _
  right_distrib x y z := by
    apply R.ext
    · exact right_distrib _ _ _
    · change (x.a + y.a) * z.b + (x.b + y.b) * z.c =
             (x.a * z.b + x.b * z.c) + (y.a * z.b + y.b * z.c)
      ring
    · exact right_distrib _ _ _
    · change c42 (x.c + y.c) * z.d + (x.d + y.d) * z.f =
             (c42 x.c * z.d + x.d * z.f) + (c42 y.c * z.d + y.d * z.f)
      rw [map_add]
      ring
    · exact right_distrib _ _ _
  zero_mul x := by
    apply R.ext
    · exact zero_mul _
    · change 0 * x.b + 0 * x.c = 0; ring
    · exact zero_mul _
    · change c42 0 * x.d + 0 * x.f = 0; rw [map_zero]; ring
    · exact zero_mul _
  mul_zero x := by
    apply R.ext
    · exact mul_zero _
    · change x.a * 0 + x.b * 0 = 0; ring
    · exact mul_zero _
    · change c42 x.c * 0 + x.d * 0 = 0; ring
    · exact mul_zero _

def equivProd : R ≃ ZMod 4 × ZMod 4 × ZMod 4 × ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b, x.c, x.d, x.f)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨a, b, c, d, f⟩; rfl

instance : Finite R := Finite.of_equiv _ equivProd.symm

instance : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv

instance : IsArtinianRing R := inferInstance
instance : IsArtinianRing Rᵐᵒᵖ := inferInstance

/-! ### Part 1: `R` is a 1-syzygy as an `R`-bimodule -/

def projA : R →ₗ[ℤ] ZMod 4 := AddMonoidHom.toIntLinearMap ⟨⟨fun x => x.a, rfl⟩, fun _ _ => rfl⟩
def projB : R →ₗ[ℤ] ZMod 4 := AddMonoidHom.toIntLinearMap ⟨⟨fun x => x.b, rfl⟩, fun _ _ => rfl⟩
def projC : R →ₗ[ℤ] ZMod 4 := AddMonoidHom.toIntLinearMap ⟨⟨fun x => x.c, rfl⟩, fun _ _ => rfl⟩
def projD : R →ₗ[ℤ] ZMod 2 := AddMonoidHom.toIntLinearMap ⟨⟨fun x => x.d, rfl⟩, fun _ _ => rfl⟩
def projF : R →ₗ[ℤ] ZMod 2 := AddMonoidHom.toIntLinearMap ⟨⟨fun x => x.f, rfl⟩, fun _ _ => rfl⟩

lemma zsmul_a (z : ℤ) (x : R) : (z • x).a = z • x.a := map_zsmul projA z x
lemma zsmul_b (z : ℤ) (x : R) : (z • x).b = z • x.b := map_zsmul projB z x
lemma zsmul_c (z : ℤ) (x : R) : (z • x).c = z • x.c := map_zsmul projC z x
lemma zsmul_d (z : ℤ) (x : R) : (z • x).d = z • x.d := map_zsmul projD z x
lemma zsmul_f (z : ℤ) (x : R) : (z • x).f = z • x.f := map_zsmul projF z x

lemma add_a (x y : R) : (x + y).a = x.a + y.a := rfl
lemma add_b (x y : R) : (x + y).b = x.b + y.b := rfl
lemma add_c (x y : R) : (x + y).c = x.c + y.c := rfl
lemma add_d (x y : R) : (x + y).d = x.d + y.d := rfl
lemma add_f (x y : R) : (x + y).f = x.f + y.f := rfl

def e11 : R := ⟨1, 0, 0, 0, 0⟩
def e12 : R := ⟨0, 1, 0, 0, 0⟩
def e22 : R := ⟨0, 0, 1, 0, 0⟩
def e23 : R := ⟨0, 0, 0, 1, 0⟩
def e33 : R := ⟨0, 0, 0, 0, 1⟩

lemma zmod4_val_zsmul_one (x : ZMod 4) : (x.val : ℤ) • (1 : ZMod 4) = x := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma zmod2_val_zsmul_one (x : ZMod 2) : (x.val : ℤ) • (1 : ZMod 2) = x := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma zmod4_val_zsmul_one_mod2 (x : ZMod 4) : (x.val : ℤ) • (1 : ZMod 2) = c42 x := by
  rw [zsmul_eq_mul, mul_one]
  fin_cases x <;> decide

lemma mul_e12 (x : R) : x * e12 = (x.a.val : ℤ) • e12 := by
  apply R.ext
  · rw [zsmul_a]; change x.a * 0 = _ • (0 : ZMod 4); simp
  · rw [zsmul_b]; change x.a * 1 + x.b * 0 = (x.a.val : ℤ) • (1 : ZMod 4)
    rw [zmod4_val_zsmul_one]; ring
  · rw [zsmul_c]; change x.c * 0 = _ • (0 : ZMod 4); simp
  · rw [zsmul_d]; change c42 x.c * 0 + x.d * 0 = _ • (0 : ZMod 2); simp
  · rw [zsmul_f]; change x.f * 0 = _ • (0 : ZMod 2); simp

lemma mul_e22 (x : R) : x * e22 = (x.b.val : ℤ) • e12 + (x.c.val : ℤ) • e22 := by
  apply R.ext
  · rw [add_a, zsmul_a, zsmul_a]; change x.a * 0 = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_b, zsmul_b, zsmul_b]
    change x.a * 0 + x.b * 1 = (x.b.val : ℤ) • (1 : ZMod 4) + (x.c.val : ℤ) • (0 : ZMod 4)
    rw [zmod4_val_zsmul_one, smul_zero]; ring
  · rw [add_c, zsmul_c, zsmul_c]
    change x.c * 1 = (x.b.val : ℤ) • (0 : ZMod 4) + (x.c.val : ℤ) • (1 : ZMod 4)
    rw [zmod4_val_zsmul_one, smul_zero]; ring
  · rw [add_d, zsmul_d, zsmul_d]
    change c42 x.c * 0 + x.d * 0 = _ • (0 : ZMod 2) + _ • (0 : ZMod 2); simp
  · rw [add_f, zsmul_f, zsmul_f]
    change x.f * 0 = _ • (0 : ZMod 2) + _ • (0 : ZMod 2); simp

lemma e11_mul (x : R) : e11 * x = (x.a.val : ℤ) • e11 + (x.b.val : ℤ) • e12 := by
  apply R.ext
  · rw [add_a, zsmul_a, zsmul_a]
    change 1 * x.a = (x.a.val : ℤ) • (1 : ZMod 4) + (x.b.val : ℤ) • (0 : ZMod 4)
    rw [zmod4_val_zsmul_one, smul_zero]; ring
  · rw [add_b, zsmul_b, zsmul_b]
    change 1 * x.b + 0 * x.c = (x.a.val : ℤ) • (0 : ZMod 4) + (x.b.val : ℤ) • (1 : ZMod 4)
    rw [zmod4_val_zsmul_one, smul_zero]; ring
  · rw [add_c, zsmul_c, zsmul_c]
    change 0 * x.c = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_d, zsmul_d, zsmul_d]
    change c42 0 * x.d + 0 * x.f = _ • (0 : ZMod 2) + _ • (0 : ZMod 2); simp [map_zero]
  · rw [add_f, zsmul_f, zsmul_f]
    change 0 * x.f = _ • (0 : ZMod 2) + _ • (0 : ZMod 2); simp

lemma e12_mul (x : R) : e12 * x = (x.c.val : ℤ) • e12 := by
  apply R.ext
  · rw [zsmul_a]; change 0 * x.a = _ • (0 : ZMod 4); simp
  · rw [zsmul_b]; change 0 * x.b + 1 * x.c = (x.c.val : ℤ) • (1 : ZMod 4)
    rw [zmod4_val_zsmul_one]; ring
  · rw [zsmul_c]; change 0 * x.c = _ • (0 : ZMod 4); simp
  · rw [zsmul_d]; change c42 0 * x.d + 0 * x.f = _ • (0 : ZMod 2); simp [map_zero]
  · rw [zsmul_f]; change 0 * x.f = _ • (0 : ZMod 2); simp

lemma mul_e23 (x : R) : x * e23 = (x.c.val : ℤ) • e23 := by
  apply R.ext
  · rw [zsmul_a]; change x.a * 0 = _ • (0 : ZMod 4); simp
  · rw [zsmul_b]; change x.a * 0 + x.b * 0 = _ • (0 : ZMod 4); simp
  · rw [zsmul_c]; change x.c * 0 = _ • (0 : ZMod 4); simp
  · rw [zsmul_d]; change c42 x.c * 1 + x.d * 0 = (x.c.val : ℤ) • (1 : ZMod 2)
    rw [zmod4_val_zsmul_one_mod2]; ring
  · rw [zsmul_f]; change x.f * 0 = _ • (0 : ZMod 2); simp

lemma mul_e33 (x : R) : x * e33 = (x.d.val : ℤ) • e23 + (x.f.val : ℤ) • e33 := by
  apply R.ext
  · rw [add_a, zsmul_a, zsmul_a]; change x.a * 0 = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_b, zsmul_b, zsmul_b]
    change x.a * 0 + x.b * 0 = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_c, zsmul_c, zsmul_c]; change x.c * 0 = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_d, zsmul_d, zsmul_d]
    change c42 x.c * 0 + x.d * 1 = (x.d.val : ℤ) • (1 : ZMod 2) + (x.f.val : ℤ) • (0 : ZMod 2)
    rw [zmod2_val_zsmul_one, smul_zero]; ring
  · rw [add_f, zsmul_f, zsmul_f]
    change x.f * 1 = (x.d.val : ℤ) • (0 : ZMod 2) + (x.f.val : ℤ) • (1 : ZMod 2)
    rw [zmod2_val_zsmul_one, smul_zero]; ring

lemma e22_mul (x : R) : e22 * x = (x.c.val : ℤ) • e22 + (x.d.val : ℤ) • e23 := by
  apply R.ext
  · rw [add_a, zsmul_a, zsmul_a]; change 0 * x.a = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_b, zsmul_b, zsmul_b]
    change 0 * x.b + 0 * x.c = _ • (0 : ZMod 4) + _ • (0 : ZMod 4); simp
  · rw [add_c, zsmul_c, zsmul_c]
    change 1 * x.c = (x.c.val : ℤ) • (1 : ZMod 4) + (x.d.val : ℤ) • (0 : ZMod 4)
    rw [zmod4_val_zsmul_one, smul_zero]; ring
  · rw [add_d, zsmul_d, zsmul_d]
    change c42 1 * x.d + 0 * x.f = (x.c.val : ℤ) • (0 : ZMod 2) + (x.d.val : ℤ) • (1 : ZMod 2)
    rw [map_one, zmod2_val_zsmul_one, smul_zero]; ring
  · rw [add_f, zsmul_f, zsmul_f]; change 0 * x.f = _ • (0 : ZMod 2) + _ • (0 : ZMod 2); simp

lemma e23_mul (x : R) : e23 * x = (x.f.val : ℤ) • e23 := by
  apply R.ext
  · rw [zsmul_a]; change 0 * x.a = _ • (0 : ZMod 4); simp
  · rw [zsmul_b]; change 0 * x.b + 0 * x.c = _ • (0 : ZMod 4); simp
  · rw [zsmul_c]; change 0 * x.c = _ • (0 : ZMod 4); simp
  · rw [zsmul_d]; change c42 0 * x.d + 1 * x.f = (x.f.val : ℤ) • (1 : ZMod 2)
    rw [map_zero, zmod2_val_zsmul_one]; ring
  · rw [zsmul_f]; change 0 * x.f = _ • (0 : ZMod 2); simp

noncomputable abbrev Ae : Type := R ⊗[ℤ] Rᵐᵒᵖ

noncomputable def u1 : Ae :=
  e12 ⊗ₜ[ℤ] MulOpposite.op e11 + e22 ⊗ₜ[ℤ] MulOpposite.op e12

noncomputable def u2 : Ae :=
  e23 ⊗ₜ[ℤ] MulOpposite.op e22 + e33 ⊗ₜ[ℤ] MulOpposite.op e23

lemma op_zsmul (z : ℤ) (x : R) : MulOpposite.op (z • x) = z • MulOpposite.op x :=
  map_zsmul (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) z x

lemma unop_zsmul (z : ℤ) (y : Rᵐᵒᵖ) : MulOpposite.unop (z • y) = z • MulOpposite.unop y :=
  map_zsmul (MulOpposite.opAddEquiv.symm : Rᵐᵒᵖ ≃+ R) z y

lemma mul_u1_eq (x : R) :
    (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u1 = ((1 : R) ⊗ₜ[ℤ] MulOpposite.op x) * u1 := by
  simp only [u1, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← MulOpposite.op_mul, mul_e12, mul_e22, e11_mul, e12_mul,
    MulOpposite.op_add, op_zsmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.smul_tmul, add_assoc]

lemma mul_u2_eq (x : R) :
    (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u2 = ((1 : R) ⊗ₜ[ℤ] MulOpposite.op x) * u2 := by
  simp only [u2, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← MulOpposite.op_mul, mul_e23, mul_e33, e22_mul, e23_mul,
    MulOpposite.op_add, op_zsmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.smul_tmul, add_assoc]

noncomputable instance instBimoduleR : Module Ae R := bimoduleAction R

lemma bimod_tmul_smul (a : R) (b : Rᵐᵒᵖ) (x : R) :
    (a ⊗ₜ[ℤ] b) • x = a * x * b.unop := by
  let mulL : R →ₐ[ℤ] Module.End ℤ R :=
    { toFun := fun a => LinearMap.mulLeft ℤ a
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp [add_mul]
      commutes' := fun r => by ext x; simp }
  let mulR : Rᵐᵒᵖ →ₐ[ℤ] Module.End ℤ R :=
    { toFun := fun b => LinearMap.mulRight ℤ b.unop
      map_one' := by ext x; simp
      map_mul' := fun b c => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun b c => by ext x; simp [mul_add]
      commutes' := fun r => by ext x; simp [Int.cast_comm] }
  have h : (a ⊗ₜ[ℤ] b) • x =
      (Algebra.TensorProduct.lift mulL mulR
        (fun a b => by ext x; simp [mulL, mulR, mul_assoc]) (a ⊗ₜ[ℤ] b)) x := rfl
  have h2 := congrArg (fun f : Module.End ℤ R => f x)
    (Algebra.TensorProduct.lift_tmul mulL mulR
      (fun a b => by ext x; simp [mulL, mulR, mul_assoc]) a b)
  exact h.trans (h2.trans (by simp [mulL, mulR, mul_assoc]))

lemma central_mul_smul (u : Ae)
    (hu : ∀ y : R, (y ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u = ((1 : R) ⊗ₜ[ℤ] MulOpposite.op y) * u)
    (r : Ae) (x : R) :
    ((r • x) ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u = r * ((x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u) := by
  induction r using TensorProduct.induction_on with
  | zero =>
    have h0 : (0 : Ae) • x = 0 := zero_smul Ae x
    rw [h0, TensorProduct.zero_tmul, zero_mul, zero_mul]
  | tmul a b =>
    rw [bimod_tmul_smul a b x]
    calc ((a * x * b.unop) ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u
        = ((a ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ))) * ((b.unop ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u) := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = ((a ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ))) *
            (((1 : R) ⊗ₜ[ℤ] MulOpposite.op b.unop) * u) := by
            rw [hu b.unop]
      _ = ((a ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * ((x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[ℤ] b))) * u := by
            simp only [MulOpposite.op_unop, mul_assoc]
      _ = ((a ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * (((1 : R) ⊗ₜ[ℤ] b) * (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)))) * u := by
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (a ⊗ₜ[ℤ] b) * ((x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u) := by
            simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add r1 r2 ih1 ih2 =>
    rw [add_smul, TensorProduct.add_tmul, add_mul, ih1, ih2, add_mul]

/-- The injective `R`-bimodule embedding `R -> Ae x Ae`. -/
noncomputable def bimodEmb : R →ₗ[Ae] Ae × Ae where
  toFun x := ((x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u1, (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u2)
  map_add' x y := by
    ext <;> simp [TensorProduct.add_tmul, add_mul]
  map_smul' r x := by
    ext
    · exact central_mul_smul u1 mul_u1_eq r x
    · exact central_mul_smul u2 mul_u2_eq r x

noncomputable def extract4 (p q : R →ₗ[ℤ] ZMod 4) : Ae →ₗ[ℤ] ZMod 4 :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x (y : Rᵐᵒᵖ) => p x * q y.unop)
      (fun x1 x2 y => by rw [map_add, add_mul])
      (fun n x y => by rw [map_smul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc])
      (fun x y1 y2 => by rw [MulOpposite.unop_add, map_add, mul_add])
      (fun n x y => by rw [unop_zsmul, map_smul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]))

noncomputable def extract2 (p q : R →ₗ[ℤ] ZMod 2) : Ae →ₗ[ℤ] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x (y : Rᵐᵒᵖ) => p x * q y.unop)
      (fun x1 x2 y => by rw [map_add, add_mul])
      (fun n x y => by rw [map_smul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc])
      (fun x y1 y2 => by rw [MulOpposite.unop_add, map_add, mul_add])
      (fun n x y => by rw [unop_zsmul, map_smul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]))

lemma extract4_tmul (p q : R →ₗ[ℤ] ZMod 4) (x : R) (y : Rᵐᵒᵖ) :
    extract4 p q (x ⊗ₜ[ℤ] y) = p x * q y.unop := rfl

lemma extract2_tmul (p q : R →ₗ[ℤ] ZMod 2) (x : R) (y : Rᵐᵒᵖ) :
    extract2 p q (x ⊗ₜ[ℤ] y) = p x * q y.unop := rfl

lemma bimodEmb_injective : Function.Injective bimodEmb := by
  intro x y hxy
  have h1 : (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u1 = (y ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u1 := congrArg Prod.fst hxy
  have h2 : (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u2 = (y ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) * u2 := congrArg Prod.snd hxy
  have ha : x.a = y.a := by
    have h := congrArg (extract4 projB projA) h1
    simp only [u1, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_add, extract4_tmul, MulOpposite.unop_op] at h
    change (x * e12).b * e11.a + (x * e22).b * e12.a =
           (y * e12).b * e11.a + (y * e22).b * e12.a at h
    rw [mul_e12, mul_e12, mul_e22, mul_e22] at h
    simp only [add_b, zsmul_b, e11, e12, e22, zmod4_val_zsmul_one,
      smul_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have hb : x.b = y.b := by
    have h := congrArg (extract4 projB projB) h1
    simp only [u1, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_add, extract4_tmul, MulOpposite.unop_op] at h
    change (x * e12).b * e11.b + (x * e22).b * e12.b =
           (y * e12).b * e11.b + (y * e22).b * e12.b at h
    rw [mul_e12, mul_e12, mul_e22, mul_e22] at h
    simp only [add_b, zsmul_b, e11, e12, e22, zmod4_val_zsmul_one,
      smul_zero, mul_one, mul_zero, add_zero, zero_add] at h
    exact h
  have hc : x.c = y.c := by
    have h := congrArg (extract4 projC projB) h1
    simp only [u1, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_add, extract4_tmul, MulOpposite.unop_op] at h
    change (x * e12).c * e11.b + (x * e22).c * e12.b =
           (y * e12).c * e11.b + (y * e22).c * e12.b at h
    rw [mul_e12, mul_e12, mul_e22, mul_e22] at h
    simp only [add_c, zsmul_c, e11, e12, e22, zmod4_val_zsmul_one,
      smul_zero, mul_one, mul_zero, zero_add] at h
    exact h
  have hd : x.d = y.d := by
    have h := congrArg (extract2 projD projD) h2
    simp only [u2, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_add, extract2_tmul, MulOpposite.unop_op] at h
    change (x * e23).d * e22.d + (x * e33).d * e23.d =
           (y * e23).d * e22.d + (y * e33).d * e23.d at h
    rw [mul_e23, mul_e23, mul_e33, mul_e33] at h
    simp only [add_d, zsmul_d, e22, e23, e33, zmod2_val_zsmul_one,
      smul_zero, mul_one, mul_zero, add_zero, zero_add] at h
    exact h
  have hf : x.f = y.f := by
    have h := congrArg (extract2 projF projD) h2
    simp only [u2, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      map_add, extract2_tmul, MulOpposite.unop_op] at h
    change (x * e23).f * e22.d + (x * e33).f * e23.d =
           (y * e23).f * e22.d + (y * e33).f * e23.d at h
    rw [mul_e23, mul_e23, mul_e33, mul_e33] at h
    simp only [add_f, zsmul_f, e22, e23, e33, zmod2_val_zsmul_one,
      smul_zero, mul_one, mul_zero, zero_add] at h
    exact h
  exact R.ext ha hb hc hd hf

lemma R_isBimoduleSyzygy_one : IsBimoduleSyzygy R 1 := by
  let Q : Type := (Ae × Ae) ⧸ LinearMap.range bimodEmb
  let K : Fin 2 → Type := fun i => match i with | ⟨0, _⟩ => R | ⟨1, _⟩ => Q
  let instAddK : ∀ i : Fin 2, AddCommGroup (K i) := fun i =>
    match i with
    | ⟨0, _⟩ => inferInstanceAs (AddCommGroup R)
    | ⟨1, _⟩ => inferInstanceAs (AddCommGroup Q)
  let instModK : ∀ i : Fin 2, Module Ae (K i) := fun i =>
    match i with
    | ⟨0, _⟩ => bimoduleAction R
    | ⟨1, _⟩ => inferInstanceAs (Module Ae Q)
  let P : Fin 1 → Type := fun _ => Ae × Ae
  let instAddP : ∀ i : Fin 1, AddCommGroup (P i) := fun _ => inferInstance
  let instModP : ∀ i : Fin 1, Module Ae (P i) := fun _ => inferInstance
  let instProjP : ∀ i : Fin 1, Module.Projective Ae (P i) := fun _ => inferInstance
  let ι : ∀ i : Fin 1, K i.castSucc →ₗ[Ae] P i := fun i =>
    match i with | ⟨0, _⟩ => bimodEmb
  let π : ∀ i : Fin 1, P i →ₗ[Ae] K i.succ := fun i =>
    match i with | ⟨0, _⟩ => Submodule.mkQ (LinearMap.range bimodEmb)
  refine ⟨K, instAddK, instModK, P, instAddP, instModP, instProjP, ι, π,
    ⟨LinearEquiv.refl Ae R⟩, ?_⟩
  intro i
  fin_cases i
  exact ⟨bimodEmb_injective, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩

/-! ### Part 2: `R` does NOT have dominant dimension >= 1 -/

/-- The projective left `R`-module `P3 = R * e33` of additive exponent 2. -/
structure P3 where
  d : ZMod 2
  f : ZMod 2

lemma P3.ext {x y : P3} (hd : x.d = y.d) (hf : x.f = y.f) : x = y := by
  cases x; cases y; simp only at hd hf; subst hd hf; rfl

instance : Zero P3 := ⟨⟨0, 0⟩⟩
instance : Add P3 := ⟨fun x y => ⟨x.d + y.d, x.f + y.f⟩⟩
instance : Neg P3 := ⟨fun x => ⟨-x.d, -x.f⟩⟩
instance : Sub P3 := ⟨fun x y => ⟨x.d - y.d, x.f - y.f⟩⟩

instance : AddCommGroup P3 where
  add := (· + ·)
  add_assoc x y z := P3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add x := P3.ext (zero_add _) (zero_add _)
  add_zero x := P3.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := P3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel x := P3.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := P3.ext (add_comm _ _) (add_comm _ _)

instance : Module R P3 where
  smul x p := ⟨c42 x.c * p.d + x.d * p.f, x.f * p.f⟩
  one_smul p := by
    apply P3.ext
    · change c42 1 * p.d + 0 * p.f = p.d; rw [map_one]; ring
    · change 1 * p.f = p.f; ring
  mul_smul x y p := by
    apply P3.ext
    · change c42 (x.c * y.c) * p.d + (c42 x.c * y.d + x.d * y.f) * p.f =
             c42 x.c * (c42 y.c * p.d + y.d * p.f) + x.d * (y.f * p.f)
      rw [map_mul]; ring
    · exact mul_assoc _ _ _
  smul_zero x := by
    apply P3.ext
    · change c42 x.c * 0 + x.d * 0 = 0; ring
    · change x.f * 0 = 0; ring
  smul_add x p q := by
    apply P3.ext
    · change c42 x.c * (p.d + q.d) + x.d * (p.f + q.f) =
             (c42 x.c * p.d + x.d * p.f) + (c42 x.c * q.d + x.d * q.f)
      ring
    · exact left_distrib _ _ _
  add_smul x y p := by
    apply P3.ext
    · change c42 (x.c + y.c) * p.d + (x.d + y.d) * p.f =
             (c42 x.c * p.d + x.d * p.f) + (c42 y.c * p.d + y.d * p.f)
      rw [map_add]; ring
    · exact right_distrib _ _ _
  zero_smul p := by
    apply P3.ext
    · change c42 0 * p.d + 0 * p.f = 0; rw [map_zero]; ring
    · change 0 * p.f = 0; ring

lemma P3.add_self (p : P3) : p + p = 0 := by
  rcases p with ⟨d, f⟩
  apply P3.ext <;> fin_cases d <;> fin_cases f <;> decide

/-- Left `R`-module `ZMod 4` where `R` acts via projection onto the `c`-component. -/
structure M4 where
  val : ZMod 4

lemma M4.ext {x y : M4} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

instance : Zero M4 := ⟨⟨0⟩⟩
instance : Add M4 := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg M4 := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub M4 := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup M4 where
  add := (· + ·)
  add_assoc x y z := M4.ext (add_assoc _ _ _)
  zero := 0
  zero_add x := M4.ext (zero_add _)
  add_zero x := M4.ext (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := M4.ext (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel x := M4.ext (neg_add_cancel _)
  add_comm x y := M4.ext (add_comm _ _)

instance : Module R M4 where
  smul x m := ⟨x.c * m.val⟩
  one_smul _ := M4.ext (one_mul _)
  mul_smul _ _ _ := M4.ext (mul_assoc _ _ _)
  smul_zero _ := M4.ext (mul_zero _)
  smul_add _ _ _ := M4.ext (left_distrib _ _ _)
  add_smul _ _ _ := M4.ext (right_distrib _ _ _)
  zero_smul _ := M4.ext (zero_mul _)

/-- Simple left `R`-module `S2 = ZMod 2` where `R` acts via `c mod 2`. -/
structure S2 where
  val : ZMod 2

lemma S2.ext {x y : S2} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

instance : Zero S2 := ⟨⟨0⟩⟩
instance : Add S2 := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg S2 := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub S2 := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup S2 where
  add := (· + ·)
  add_assoc x y z := S2.ext (add_assoc _ _ _)
  zero := 0
  zero_add x := S2.ext (zero_add _)
  add_zero x := S2.ext (add_zero _)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := S2.ext (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel x := S2.ext (neg_add_cancel _)
  add_comm x y := S2.ext (add_comm _ _)

instance : Module R S2 where
  smul x s := ⟨c42 x.c * s.val⟩
  one_smul s := S2.ext (by change c42 1 * s.val = s.val; rw [map_one, one_mul])
  mul_smul x y s := S2.ext (by
    change c42 (x.c * y.c) * s.val = c42 x.c * (c42 y.c * s.val)
    rw [map_mul, mul_assoc])
  smul_zero x := S2.ext (mul_zero _)
  smul_add x s t := S2.ext (left_distrib _ _ _)
  add_smul x y s := S2.ext (by
    change c42 (x.c + y.c) * s.val = c42 x.c * s.val + c42 y.c * s.val
    rw [map_add, right_distrib])
  zero_smul s := S2.ext (by change c42 0 * s.val = 0; rw [map_zero, zero_mul])

def proj3 : R →ₗ[R] P3 where
  toFun x := ⟨x.d, x.f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inc24_smul_aux (c : ZMod 4) (a : ZMod 2) :
    (2 : ZMod 4) * ((c42 c * a).val : ZMod 4) = c * (2 * (a.val : ZMod 4)) := by
  fin_cases c <;> fin_cases a <;> decide

def inc24 : S2 →ₗ[R] M4 where
  toFun s := ⟨2 * (s.val.val : ZMod 4)⟩
  map_add' s t := by
    rcases s with ⟨a⟩; rcases t with ⟨b⟩
    apply M4.ext
    change (2 : ZMod 4) * (((a + b).val : ZMod 4)) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4)
    fin_cases a <;> fin_cases b <;> decide
  map_smul' x s := by
    apply M4.ext
    exact inc24_smul_aux x.c s.val

lemma inc24_injective : Function.Injective inc24 := by
  rintro ⟨a⟩ ⟨b⟩ h
  have hv : (2 : ZMod 4) * (a.val : ZMod 4) = 2 * (b.val : ZMod 4) := congrArg M4.val h
  apply S2.ext
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · rfl

def g23 : S2 →ₗ[R] P3 where
  toFun s := ⟨s.val, 0⟩
  map_add' _ _ := P3.ext rfl (by change (0 : ZMod 2) = 0 + 0; ring)
  map_smul' x s := P3.ext (by change c42 x.c * s.val = c42 x.c * s.val + x.d * 0; ring)
    (by change (0 : ZMod 2) = x.f * 0; ring)

lemma eq_e33_of_e33_mul {y : R} (hy : y ≠ 0) (h : e33 * y = y) : y = e33 := by
  have ha : y.a = 0 := by
    have h1 := congrArg R.a h
    change 0 * y.a = y.a at h1
    simpa using h1.symm
  have hb : y.b = 0 := by
    have h1 := congrArg R.b h
    change 0 * y.b + 0 * y.c = y.b at h1
    simpa using h1.symm
  have hc : y.c = 0 := by
    have h1 := congrArg R.c h
    change 0 * y.c = y.c at h1
    simpa using h1.symm
  have hd : y.d = 0 := by
    have h1 := congrArg R.d h
    change c42 0 * y.d + 0 * y.f = y.d at h1
    simpa [map_zero] using h1.symm
  have hf : y.f = 1 := by
    rcases y with ⟨a, b, c, d, f⟩
    simp only at ha hb hc hd
    subst ha hb hc hd
    fin_cases f
    · exact absurd rfl hy
    · rfl
  exact R.ext ha hb hc hd hf

lemma R_not_hasDomDimGe_one : ¬ HasDomDimGe R 1 := by
  rintro ⟨K, _, _, I, _, _, hProj, hInj, ι, π, ⟨e0⟩, hexact⟩
  let f : R →ₗ[R] I 0 := (ι 0).comp e0.symm.toLinearMap
  have hf_inj : Function.Injective f := (hexact 0).1.comp e0.symm.injective
  let w : I 0 := f e33
  have he33_ne : (e33 : R) ≠ 0 := by
    intro h
    have : (1 : ZMod 2) = 0 := congrArg R.f h
    exact one_ne_zero this
  have hw_ne : w ≠ 0 := by
    intro hw
    have : e33 = 0 := hf_inj (by simpa [w] using hw)
    exact he33_ne this
  have he33_idem : e33 * e33 = e33 := by
    apply R.ext
    · change (0 : ZMod 4) * 0 = 0; ring
    · change (0 : ZMod 4) * 0 + 0 * 0 = 0; ring
    · change (0 : ZMod 4) * 0 = 0; ring
    · change c42 0 * 0 + 0 * 1 = 0; rw [map_zero]; ring
    · change (1 : ZMod 2) * 1 = 1; ring
  have hw_idem : e33 • w = w := by
    change e33 • f e33 = f e33
    rw [← f.map_smul, smul_eq_mul, he33_idem]
  have hsplit : ∃ s : I 0 →ₗ[R] (I 0 →₀ R),
      (Finsupp.linearCombination R id).comp s = LinearMap.id :=
    Module.projective_lifting_property (Finsupp.linearCombination R id) LinearMap.id
      (fun x => ⟨Finsupp.single x 1, by simp [Finsupp.linearCombination_single]⟩)
  rcases hsplit with ⟨s, hs⟩
  have hsw_ne : s w ≠ 0 := by
    intro h0
    have h1 : (Finsupp.linearCombination R id) (s w) = w := LinearMap.congr_fun hs w
    rw [h0, map_zero] at h1
    exact hw_ne h1.symm
  have hj_ex : ∃ j : I 0, (s w) j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsw_ne
    ext j
    exact hall j
  rcases hj_ex with ⟨j, hj⟩
  let coord : I 0 →ₗ[R] R := (Finsupp.lapply j).comp s
  have hcoord_w : coord w = e33 := by
    apply eq_e33_of_e33_mul hj
    calc e33 * coord w = coord (e33 • w) := by rw [coord.map_smul, smul_eq_mul]
      _ = coord w := by rw [hw_idem]
  let ψ : I 0 →ₗ[R] P3 := proj3.comp coord
  have hψw : ψ w = ⟨0, 1⟩ := by
    change proj3 (coord w) = ⟨0, 1⟩
    rw [hcoord_w]
    rfl
  let sec : P3 →ₗ[R] I 0 :=
    { toFun := fun p => (⟨0, 0, 0, p.d, p.f⟩ : R) • w
      map_add' := fun p q => by
        have hadd : (⟨0, 0, 0, p.d + q.d, p.f + q.f⟩ : R) =
            (⟨0, 0, 0, p.d, p.f⟩ : R) + ⟨0, 0, 0, q.d, q.f⟩ := by
          apply R.ext
          · change (0 : ZMod 4) = 0 + 0; ring
          · change (0 : ZMod 4) = 0 + 0; ring
          · change (0 : ZMod 4) = 0 + 0; ring
          · rfl
          · rfl
        change (⟨0, 0, 0, p.d + q.d, p.f + q.f⟩ : R) • w = _
        rw [hadd, add_smul]
      map_smul' := fun x p => by
        have hmul : (⟨0, 0, 0, c42 x.c * p.d + x.d * p.f, x.f * p.f⟩ : R) =
            x * ⟨0, 0, 0, p.d, p.f⟩ := by
          apply R.ext
          · change (0 : ZMod 4) = x.a * 0; ring
          · change (0 : ZMod 4) = x.a * 0 + x.b * 0; ring
          · change (0 : ZMod 4) = x.c * 0; ring
          · rfl
          · rfl
        change (⟨0, 0, 0, c42 x.c * p.d + x.d * p.f, x.f * p.f⟩ : R) • w =
          x • ((⟨0, 0, 0, p.d, p.f⟩ : R) • w)
        rw [hmul, mul_smul] }
  have hψ_sec : ∀ p : P3, ψ (sec p) = p := by
    intro p
    change ψ ((⟨0, 0, 0, p.d, p.f⟩ : R) • w) = p
    rw [ψ.map_smul, hψw]
    apply P3.ext
    · change c42 0 * 0 + p.d * 1 = p.d; rw [map_zero]; ring
    · change p.f * 1 = p.f; ring
  rcases (hInj 0).out inc24 inc24_injective (sec.comp g23) with ⟨H, hH⟩
  let G : M4 →ₗ[R] P3 := ψ.comp H
  have hG_one : G (inc24 ⟨1⟩) = ⟨1, 0⟩ := by
    change ψ (H (inc24 ⟨1⟩)) = ⟨1, 0⟩
    have hH1 : H (inc24 ⟨1⟩) = sec (g23 ⟨1⟩) := hH ⟨1⟩
    rw [hH1, hψ_sec]
    rfl
  have hinc_eq : inc24 ⟨1⟩ = (⟨1⟩ : M4) + ⟨1⟩ := by
    apply M4.ext
    decide
  have hG_zero : G (inc24 ⟨1⟩) = 0 := by
    rw [hinc_eq, map_add, P3.add_self]
  have hcontra : (⟨1, 0⟩ : P3) = 0 := hG_one.symm.trans hG_zero
  have : (1 : ZMod 2) = 0 := congrArg P3.d hcontra
  exact one_ne_zero this

end MO358529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358529.main) := by
  intro h
  have hdom : OMA.S_mo_358529.HasDomDimGe MO358529.R 1 :=
    h MO358529.R 1 (le_refl 1) MO358529.R_isBimoduleSyzygy_one
  exact MO358529.R_not_hasDomDimGe_one hdom
