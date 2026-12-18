import OMAStatements.S_mo_448404

open OMA.S_mo_448404

namespace OMA.MO448404

/-- The 5-dimensional real algebra `A = {((r, z), (0, w)) : r ∈ ℝ, z, w ∈ ℂ}`. -/
structure Alg where
  r : ℝ
  z : ℂ
  w : ℂ

namespace Alg

lemma ext {a b : Alg} (hr : a.r = b.r) (hz : a.z = b.z) (hw : a.w = b.w) : a = b := by
  cases a; cases b; cases hr; cases hz; cases hw; rfl

instance : Zero Alg := ⟨⟨0, 0, 0⟩⟩
instance : One Alg := ⟨⟨1, 0, 1⟩⟩
instance : Add Alg := ⟨fun a b => ⟨a.r + b.r, a.z + b.z, a.w + b.w⟩⟩
instance : Neg Alg := ⟨fun a => ⟨-a.r, -a.z, -a.w⟩⟩
instance : Sub Alg := ⟨fun a b => ⟨a.r - b.r, a.z - b.z, a.w - b.w⟩⟩
instance : Mul Alg := ⟨fun a b => ⟨a.r * b.r, (a.r : ℂ) * b.z + a.z * b.w, a.w * b.w⟩⟩
instance : SMul ℝ Alg := ⟨fun c a => ⟨c * a.r, (c : ℂ) * a.z, (c : ℂ) * a.w⟩⟩

@[simp] lemma zero_r : (0 : Alg).r = 0 := rfl
@[simp] lemma zero_z : (0 : Alg).z = 0 := rfl
@[simp] lemma zero_w : (0 : Alg).w = 0 := rfl
@[simp] lemma one_r : (1 : Alg).r = 1 := rfl
@[simp] lemma one_z : (1 : Alg).z = 0 := rfl
@[simp] lemma one_w : (1 : Alg).w = 1 := rfl
@[simp] lemma add_r (a b : Alg) : (a + b).r = a.r + b.r := rfl
@[simp] lemma add_z (a b : Alg) : (a + b).z = a.z + b.z := rfl
@[simp] lemma add_w (a b : Alg) : (a + b).w = a.w + b.w := rfl
@[simp] lemma neg_r (a : Alg) : (-a).r = -a.r := rfl
@[simp] lemma neg_z (a : Alg) : (-a).z = -a.z := rfl
@[simp] lemma neg_w (a : Alg) : (-a).w = -a.w := rfl
@[simp] lemma sub_r (a b : Alg) : (a - b).r = a.r - b.r := rfl
@[simp] lemma sub_z (a b : Alg) : (a - b).z = a.z - b.z := rfl
@[simp] lemma sub_w (a b : Alg) : (a - b).w = a.w - b.w := rfl
@[simp] lemma mul_r (a b : Alg) : (a * b).r = a.r * b.r := rfl
@[simp] lemma mul_z (a b : Alg) : (a * b).z = (a.r : ℂ) * b.z + a.z * b.w := rfl
@[simp] lemma mul_w (a b : Alg) : (a * b).w = a.w * b.w := rfl
@[simp] lemma smul_r (c : ℝ) (a : Alg) : (c • a).r = c * a.r := rfl
@[simp] lemma smul_z (c : ℝ) (a : Alg) : (c • a).z = (c : ℂ) * a.z := rfl
@[simp] lemma smul_w (c : ℝ) (a : Alg) : (c • a).w = (c : ℂ) * a.w := rfl

instance : Ring Alg where
  add_assoc _ _ _ := Alg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Alg.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Alg.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := Alg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Alg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Alg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib a b c := Alg.ext (mul_add _ _ _) (by simp; ring) (mul_add _ _ _)
  right_distrib a b c := Alg.ext (add_mul _ _ _) (by simp; ring) (add_mul _ _ _)
  zero_mul _ := Alg.ext (zero_mul _) (by simp) (zero_mul _)
  mul_zero _ := Alg.ext (mul_zero _) (by simp) (mul_zero _)
  mul_assoc a b c := Alg.ext (mul_assoc _ _ _) (by simp; ring) (mul_assoc _ _ _)
  one_mul _ := Alg.ext (one_mul _) (by simp) (one_mul _)
  mul_one _ := Alg.ext (mul_one _) (by simp) (mul_one _)

instance : Algebra ℝ Alg where
  algebraMap :=
    { toFun := fun c => ⟨c, 0, c⟩
      map_one' := Alg.ext rfl rfl (by simp)
      map_mul' := fun x y => Alg.ext rfl (by simp) (by simp)
      map_zero' := Alg.ext rfl rfl (by simp)
      map_add' := fun x y => Alg.ext rfl (by simp) (by simp) }
  commutes' c a := Alg.ext (mul_comm _ _) (by simp; ring) (by simp; ring)
  smul_def' c a := Alg.ext rfl (by simp) (by simp)

instance : FiniteDimensional ℝ Alg := by
  let e : (ℝ × ℂ × ℂ) ≃ₗ[ℝ] Alg :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => (a.r, a.z, a.w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Alg.ext rfl Complex.real_smul Complex.real_smul }
  exact Module.Finite.equiv e

def e1 : Alg := ⟨1, 0, 0⟩
def e2 : Alg := ⟨0, 0, 1⟩
def u0 : Alg := ⟨0, 1, 0⟩

end Alg

/-- The four indecomposable finite-dimensional left `Alg`-modules as clean structures. -/
structure S0 where
  x : ℝ
structure S1 where
  v : ℂ
structure S2 where
  x : ℝ
  v : ℂ
structure S3 where
  u : ℂ
  v : ℂ

lemma S0.ext {a b : S0} (h : a.x = b.x) : a = b := by cases a; cases b; cases h; rfl
lemma S1.ext {a b : S1} (h : a.v = b.v) : a = b := by cases a; cases b; cases h; rfl
lemma S2.ext {a b : S2} (h1 : a.x = b.x) (h2 : a.v = b.v) : a = b := by cases a; cases b; cases h1; cases h2; rfl
lemma S3.ext {a b : S3} (h1 : a.u = b.u) (h2 : a.v = b.v) : a = b := by cases a; cases b; cases h1; cases h2; rfl

instance : Zero S0 := ⟨⟨0⟩⟩
instance : Add S0 := ⟨fun a b => ⟨a.x + b.x⟩⟩
instance : Neg S0 := ⟨fun a => ⟨-a.x⟩⟩
instance : Sub S0 := ⟨fun a b => ⟨a.x - b.x⟩⟩
instance : SMul ℝ S0 := ⟨fun c a => ⟨c * a.x⟩⟩
instance : SMul Alg S0 := ⟨fun a p => ⟨a.r * p.x⟩⟩
@[simp] lemma S0.zero_x : (0 : S0).x = 0 := rfl
@[simp] lemma S0.add_x (a b : S0) : (a + b).x = a.x + b.x := rfl
@[simp] lemma S0.rsmul_x (c : ℝ) (a : S0) : (c • a).x = c * a.x := rfl
@[simp] lemma S0.asmul_x (a : Alg) (p : S0) : (a • p).x = a.r * p.x := rfl
instance : AddCommGroup S0 where
  add_assoc _ _ _ := S0.ext (add_assoc _ _ _)
  zero_add _ := S0.ext (zero_add _)
  add_zero _ := S0.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := S0.ext (neg_add_cancel _)
  add_comm _ _ := S0.ext (add_comm _ _)
  sub_eq_add_neg _ _ := S0.ext (sub_eq_add_neg _ _)
instance : Module ℝ S0 where
  one_smul _ := S0.ext (one_mul _)
  mul_smul _ _ _ := S0.ext (mul_assoc _ _ _)
  smul_zero _ := S0.ext (mul_zero _)
  smul_add _ _ _ := S0.ext (mul_add _ _ _)
  add_smul _ _ _ := S0.ext (add_mul _ _ _)
  zero_smul _ := S0.ext (zero_mul _)
instance : FiniteDimensional ℝ S0 := by
  let e : ℝ ≃ₗ[ℝ] S0 :=
    { toFun := S0.mk, invFun := S0.x, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e
instance : Module Alg S0 where
  one_smul _ := S0.ext (one_mul _)
  mul_smul _ _ _ := S0.ext (mul_assoc _ _ _)
  smul_zero _ := S0.ext (mul_zero _)
  smul_add _ _ _ := S0.ext (mul_add _ _ _)
  add_smul _ _ _ := S0.ext (add_mul _ _ _)
  zero_smul _ := S0.ext (zero_mul _)
instance : IsScalarTower ℝ Alg S0 := ⟨fun _ _ _ => S0.ext (mul_assoc _ _ _)⟩
instance : Nontrivial S0 := ⟨⟨⟨1⟩, ⟨0⟩, fun h => one_ne_zero (congrArg S0.x h)⟩⟩

instance : Zero S1 := ⟨⟨0⟩⟩
instance : Add S1 := ⟨fun a b => ⟨a.v + b.v⟩⟩
instance : Neg S1 := ⟨fun a => ⟨-a.v⟩⟩
instance : Sub S1 := ⟨fun a b => ⟨a.v - b.v⟩⟩
instance : SMul ℝ S1 := ⟨fun c a => ⟨(c : ℂ) * a.v⟩⟩
instance : SMul Alg S1 := ⟨fun a p => ⟨a.w * p.v⟩⟩
@[simp] lemma S1.zero_v : (0 : S1).v = 0 := rfl
@[simp] lemma S1.add_v (a b : S1) : (a + b).v = a.v + b.v := rfl
@[simp] lemma S1.rsmul_v (c : ℝ) (a : S1) : (c • a).v = (c : ℂ) * a.v := rfl
@[simp] lemma S1.asmul_v (a : Alg) (p : S1) : (a • p).v = a.w * p.v := rfl
instance : AddCommGroup S1 where
  add_assoc _ _ _ := S1.ext (add_assoc _ _ _)
  zero_add _ := S1.ext (zero_add _)
  add_zero _ := S1.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := S1.ext (neg_add_cancel _)
  add_comm _ _ := S1.ext (add_comm _ _)
  sub_eq_add_neg _ _ := S1.ext (sub_eq_add_neg _ _)
instance : Module ℝ S1 where
  one_smul _ := S1.ext (by simp)
  mul_smul _ _ _ := S1.ext (by simp [mul_assoc])
  smul_zero _ := S1.ext (by simp)
  smul_add _ _ _ := S1.ext (by simp [mul_add])
  add_smul _ _ _ := S1.ext (by simp [add_mul])
  zero_smul _ := S1.ext (by simp)
instance : FiniteDimensional ℝ S1 := by
  let e : ℂ ≃ₗ[ℝ] S1 :=
    { toFun := S1.mk, invFun := S1.v, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => S1.ext Complex.real_smul }
  exact Module.Finite.equiv e
instance : Module Alg S1 where
  one_smul _ := S1.ext (one_mul _)
  mul_smul _ _ _ := S1.ext (mul_assoc _ _ _)
  smul_zero _ := S1.ext (mul_zero _)
  smul_add _ _ _ := S1.ext (mul_add _ _ _)
  add_smul _ _ _ := S1.ext (add_mul _ _ _)
  zero_smul _ := S1.ext (zero_mul _)
instance : IsScalarTower ℝ Alg S1 := ⟨fun _ _ _ => S1.ext (by simp [mul_assoc])⟩
instance : Nontrivial S1 := ⟨⟨⟨1⟩, ⟨0⟩, fun h => one_ne_zero (congrArg S1.v h)⟩⟩

instance : Zero S2 := ⟨⟨0, 0⟩⟩
instance : Add S2 := ⟨fun a b => ⟨a.x + b.x, a.v + b.v⟩⟩
instance : Neg S2 := ⟨fun a => ⟨-a.x, -a.v⟩⟩
instance : Sub S2 := ⟨fun a b => ⟨a.x - b.x, a.v - b.v⟩⟩
instance : SMul ℝ S2 := ⟨fun c a => ⟨c * a.x, (c : ℂ) * a.v⟩⟩
instance : SMul Alg S2 := ⟨fun a p => ⟨a.r * p.x + (a.z * p.v).im, a.w * p.v⟩⟩
@[simp] lemma S2.zero_x : (0 : S2).x = 0 := rfl
@[simp] lemma S2.zero_v : (0 : S2).v = 0 := rfl
@[simp] lemma S2.add_x (a b : S2) : (a + b).x = a.x + b.x := rfl
@[simp] lemma S2.add_v (a b : S2) : (a + b).v = a.v + b.v := rfl
@[simp] lemma S2.rsmul_x (c : ℝ) (a : S2) : (c • a).x = c * a.x := rfl
@[simp] lemma S2.rsmul_v (c : ℝ) (a : S2) : (c • a).v = (c : ℂ) * a.v := rfl
@[simp] lemma S2.asmul_x (a : Alg) (p : S2) : (a • p).x = a.r * p.x + (a.z * p.v).im := rfl
@[simp] lemma S2.asmul_v (a : Alg) (p : S2) : (a • p).v = a.w * p.v := rfl
instance : AddCommGroup S2 where
  add_assoc _ _ _ := S2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := S2.ext (zero_add _) (zero_add _)
  add_zero _ := S2.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := S2.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := S2.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := S2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
instance : Module ℝ S2 where
  one_smul _ := S2.ext (by simp) (by simp)
  mul_smul _ _ _ := S2.ext (by simp [mul_assoc]) (by simp [mul_assoc])
  smul_zero _ := S2.ext (by simp) (by simp)
  smul_add _ _ _ := S2.ext (by simp [mul_add]) (by simp [mul_add])
  add_smul _ _ _ := S2.ext (by simp [add_mul]) (by simp [add_mul])
  zero_smul _ := S2.ext (by simp) (by simp)
instance : FiniteDimensional ℝ S2 := by
  let e : (ℝ × ℂ) ≃ₗ[ℝ] S2 :=
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun a => (a.x, a.v)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => S2.ext rfl Complex.real_smul }
  exact Module.Finite.equiv e
instance : Module Alg S2 where
  one_smul _ := S2.ext (by simp) (by simp)
  mul_smul a b p := S2.ext (by
    simp only [S2.asmul_x, S2.asmul_v, Alg.mul_r, Alg.mul_z, add_mul, Complex.add_im,
      mul_assoc (a.r : ℂ), Complex.im_ofReal_mul, mul_assoc a.z]; ring) (by simp [mul_assoc])
  smul_zero _ := S2.ext (by simp) (by simp)
  smul_add _ _ _ := S2.ext (by simp [mul_add]; ring) (by simp [mul_add])
  add_smul _ _ _ := S2.ext (by simp [add_mul]; ring) (by simp [add_mul])
  zero_smul _ := S2.ext (by simp) (by simp)
instance : IsScalarTower ℝ Alg S2 := ⟨fun c a p => S2.ext (by
  simp only [S2.asmul_x, S2.rsmul_x, Alg.smul_r, Alg.smul_z, mul_assoc (c : ℂ), Complex.im_ofReal_mul]
  ring) (by simp [mul_assoc])⟩
instance : Nontrivial S2 := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩, fun h => one_ne_zero (congrArg S2.v h)⟩⟩

instance : Zero S3 := ⟨⟨0, 0⟩⟩
instance : Add S3 := ⟨fun a b => ⟨a.u + b.u, a.v + b.v⟩⟩
instance : Neg S3 := ⟨fun a => ⟨-a.u, -a.v⟩⟩
instance : Sub S3 := ⟨fun a b => ⟨a.u - b.u, a.v - b.v⟩⟩
instance : SMul ℝ S3 := ⟨fun c a => ⟨(c : ℂ) * a.u, (c : ℂ) * a.v⟩⟩
instance : SMul Alg S3 := ⟨fun a p => ⟨(a.r : ℂ) * p.u + a.z * p.v, a.w * p.v⟩⟩
@[simp] lemma S3.zero_u : (0 : S3).u = 0 := rfl
@[simp] lemma S3.zero_v : (0 : S3).v = 0 := rfl
@[simp] lemma S3.add_u (a b : S3) : (a + b).u = a.u + b.u := rfl
@[simp] lemma S3.add_v (a b : S3) : (a + b).v = a.v + b.v := rfl
@[simp] lemma S3.rsmul_u (c : ℝ) (a : S3) : (c • a).u = (c : ℂ) * a.u := rfl
@[simp] lemma S3.rsmul_v (c : ℝ) (a : S3) : (c • a).v = (c : ℂ) * a.v := rfl
@[simp] lemma S3.asmul_u (a : Alg) (p : S3) : (a • p).u = (a.r : ℂ) * p.u + a.z * p.v := rfl
@[simp] lemma S3.asmul_v (a : Alg) (p : S3) : (a • p).v = a.w * p.v := rfl
instance : AddCommGroup S3 where
  add_assoc _ _ _ := S3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := S3.ext (zero_add _) (zero_add _)
  add_zero _ := S3.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := S3.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := S3.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := S3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
instance : Module ℝ S3 where
  one_smul _ := S3.ext (by simp) (by simp)
  mul_smul _ _ _ := S3.ext (by simp [mul_assoc]) (by simp [mul_assoc])
  smul_zero _ := S3.ext (by simp) (by simp)
  smul_add _ _ _ := S3.ext (by simp [mul_add]) (by simp [mul_add])
  add_smul _ _ _ := S3.ext (by simp [add_mul]) (by simp [add_mul])
  zero_smul _ := S3.ext (by simp) (by simp)
instance : FiniteDimensional ℝ S3 := by
  let e : (ℂ × ℂ) ≃ₗ[ℝ] S3 :=
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun a => (a.u, a.v)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => S3.ext Complex.real_smul Complex.real_smul }
  exact Module.Finite.equiv e
instance : Module Alg S3 where
  one_smul _ := S3.ext (by simp) (by simp)
  mul_smul _ _ _ := S3.ext (by simp; ring) (by simp [mul_assoc])
  smul_zero _ := S3.ext (by simp) (by simp)
  smul_add _ _ _ := S3.ext (by simp; ring) (by simp [mul_add])
  add_smul _ _ _ := S3.ext (by simp; ring) (by simp [add_mul])
  zero_smul _ := S3.ext (by simp) (by simp)
instance : IsScalarTower ℝ Alg S3 := ⟨fun _ _ _ => S3.ext (by simp; ring) (by simp [mul_assoc])⟩
instance : Nontrivial S3 := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩, fun h => one_ne_zero (congrArg S3.v h)⟩⟩

/-- The two isomorphic 1-dimensional submodules `C = ℝ × {0}` and `C' = (iℝ) × {0}` of `S3`. -/
def Csub : Submodule Alg S3 where
  carrier := {p : S3 | p.u.im = 0 ∧ p.v = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ => ⟨by simp [h1, h2], by simp [h2]⟩

def Csub' : Submodule Alg S3 where
  carrier := {p : S3 | p.u.re = 0 ∧ p.v = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ => ⟨by simp [h1, h2], by simp [h2]⟩

lemma Csub_iso : Nonempty (Csub ≃ₗ[Alg] Csub') :=
  ⟨{ toFun := fun x => ⟨⟨Complex.I * x.1.u, 0⟩, ⟨by simp [x.2.1], rfl⟩⟩
     invFun := fun y => ⟨⟨-Complex.I * y.1.u, 0⟩, ⟨by simp [y.2.1], rfl⟩⟩
     left_inv := fun ⟨⟨u, v⟩, _, h2⟩ => Subtype.ext (S3.ext (by simp [← mul_assoc]) h2.symm)
     right_inv := fun ⟨⟨u, v⟩, _, h2⟩ => Subtype.ext (S3.ext (by simp [← mul_assoc]) h2.symm)
     map_add' := fun _ _ => Subtype.ext (S3.ext (mul_add _ _ _) (add_zero 0).symm)
     map_smul' := fun a ⟨⟨u, v⟩, _, h2⟩ => Subtype.ext (S3.ext (by
       change Complex.I * ((a.r : ℂ) * u + a.z * v) = (a.r : ℂ) * (Complex.I * u) + a.z * 0
       have hv : v = 0 := h2; rw [hv]; ring) (by change (0 : ℂ) = a.w * 0; simp)) }⟩

lemma Csub_disjoint : Csub ⊓ Csub' = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
  exact S3.ext (Complex.ext h3 h1) h2

lemma Csub_indec : IsIndecomposable Alg Csub := by
  refine ⟨⟨⟨⟨1, 0⟩, ⟨rfl, rfl⟩⟩, 0, fun h => one_ne_zero (congrArg (fun x : Csub => x.1.u) h)⟩, ?_⟩
  intro P Q hPQ
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    have hPtop : P = ⊤ := by
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      have hre : x.1.u.re ≠ 0 := fun h => hx0 (Subtype.ext (S3.ext (Complex.ext h x.2.1) x.2.2))
      rw [eq_top_iff]; intro y _
      have hy : y = (⟨y.1.u.re / x.1.u.re, 0, 0⟩ : Alg) • x :=
        Subtype.ext (S3.ext (by
          change y.1.u = ((y.1.u.re / x.1.u.re : ℝ) : ℂ) * x.1.u + 0 * x.1.v
          exact Complex.ext (by simp [div_mul_cancel₀ _ hre]) (by simp [x.2.1, y.2.1]))
          (by change y.1.v = 0 * x.1.v; simp [y.2.2]))
      rw [hy]; exact P.smul_mem _ hxP
    rw [eq_bot_iff]; intro y hyQ
    have : y ∈ P ⊓ Q := ⟨hPtop ▸ Submodule.mem_top, hyQ⟩
    rwa [hPQ.inf_eq_bot] at this

lemma Csub'_indec : IsIndecomposable Alg Csub' := by
  obtain ⟨e⟩ := Csub_iso
  have : Nontrivial Csub := Csub_indec.1
  refine ⟨e.injective.nontrivial, fun P Q hPQ => ?_⟩
  have h1 : IsCompl (P.comap e.toLinearMap) (Q.comap e.toLinearMap) := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [← Submodule.comap_inf, hPQ.inf_eq_bot, Submodule.comap_bot, LinearEquiv.ker]
    · rw [eq_top_iff]; intro x _
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (hPQ.sup_eq_top ▸ Submodule.mem_top : e x ∈ P ⊔ Q)
      have hx : x = e.symm p + e.symm q := by apply e.injective; simpa using hpq.symm
      rw [hx]; exact Submodule.add_mem_sup (by simpa using hp) (by simpa using hq)
  rcases Csub_indec.2 _ _ h1 with h | h
  · left; rw [eq_bot_iff]; intro y hy
    have : e.symm y ∈ P.comap e.toLinearMap := by simpa using hy
    rw [h] at this; exact e.symm.injective (by simpa using this)
  · right; rw [eq_bot_iff]; intro y hy
    have : e.symm y ∈ Q.comap e.toLinearMap := by simpa using hy
    rw [h] at this; exact e.symm.injective (by simpa using this)

lemma end_S3_eq (ψ : Module.End Alg S3) : ∃ b : ℂ, ∀ p : S3, ψ p = ⟨p.u * b, p.v * b⟩ := by
  let b : ℂ := (ψ ⟨0, 1⟩).v
  have h01 : ψ ⟨0, 1⟩ = ⟨0, b⟩ := by
    have he2 : Alg.e2 • (⟨0, 1⟩ : S3) = ⟨0, 1⟩ := S3.ext (by simp [Alg.e2]) (by simp [Alg.e2])
    have h1 := ψ.map_smul Alg.e2 ⟨0, 1⟩
    rw [he2] at h1
    rw [h1]; exact S3.ext (by simp [Alg.e2]) (by simp [Alg.e2, b])
  refine ⟨b, fun ⟨u, v⟩ => ?_⟩
  have hgen : (⟨0, u, v⟩ : Alg) • (⟨0, 1⟩ : S3) = ⟨u, v⟩ := S3.ext (by simp) (by simp)
  calc ψ ⟨u, v⟩ = ψ ((⟨0, u, v⟩ : Alg) • ⟨0, 1⟩) := by rw [hgen]
    _ = (⟨0, u, v⟩ : Alg) • ψ ⟨0, 1⟩ := ψ.map_smul _ _
    _ = (⟨0, u, v⟩ : Alg) • ⟨0, b⟩ := by rw [h01]
    _ = ⟨u * b, v * b⟩ := S3.ext (by simp) rfl

lemma S3_indec : IsIndecomposable Alg S3 := by
  refine ⟨inferInstance, fun P Q hPQ => ?_⟩
  let e := Submodule.prodEquivOfIsCompl P Q hPQ
  let ψ : Module.End Alg S3 := P.subtype.comp ((LinearMap.fst Alg P Q).comp e.symm.toLinearMap)
  have hψP : ∀ x ∈ P, ψ x = x := fun x hx => by
    have hsym : e.symm x = (⟨x, hx⟩, 0) := e.symm_apply_eq.2 (by simp [e])
    simp [ψ, hsym]
  have hψQ : ∀ y ∈ Q, ψ y = 0 := fun y hy => by
    have hsym : e.symm y = (0, ⟨y, hy⟩) := e.symm_apply_eq.2 (by simp [e])
    simp [ψ, hsym]
  obtain ⟨b, hb⟩ := end_S3_eq ψ
  have hidem : ∀ p : S3, ψ (ψ p) = ψ p := fun p => hψP (ψ p) (e.symm p).1.2
  have hb2 : b * b = b := by
    have := congrArg S3.v (hidem ⟨0, 1⟩); simpa [hb] using this
  rcases mul_eq_zero.1 (show b * (b - 1) = 0 by linear_combination hb2) with rfl | hb1
  · left; rw [eq_bot_iff]; intro x hx; have := hψP x hx; rw [hb] at this; exact this.symm.trans (S3.ext (mul_zero _) (mul_zero _))
  · have hb_eq : b = 1 := sub_eq_zero.1 hb1
    right; rw [eq_bot_iff]; intro y hy; have := hψQ y hy; rw [hb, hb_eq] at this
    exact (S3.ext (mul_one y.u) (mul_one y.v)).symm.trans this

lemma S3_end_cond (ψ : Module.End Alg S3) :
    Submodule.map ψ Csub ⊓ Submodule.map ψ Csub' = ⊥ ∧
    (IsNilpotent ψ → Submodule.map ψ Csub = ⊥ ∧ Submodule.map ψ Csub' = ⊥) := by
  obtain ⟨b, hb⟩ := end_S3_eq ψ
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyz⟩⟩
    by_cases hb0 : b = 0
    · rw [hb, hb0]; exact S3.ext (mul_zero _) (mul_zero _)
    · have hxy : x = y := S3.ext
        (mul_right_cancel₀ hb0 (by simpa [hb] using (congrArg S3.u hyz).symm))
        (mul_right_cancel₀ hb0 (by simpa [hb] using (congrArg S3.v hyz).symm))
      have hx0 : x = 0 := by have : x ∈ Csub ⊓ Csub' := ⟨hx, hxy ▸ hy⟩; rwa [Csub_disjoint] at this
      simp [hx0]
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℕ, (ψ ^ n) ⟨0, 1⟩ = ⟨0, b ^ n⟩ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, hb]
        exact S3.ext (zero_mul b) (pow_succ b n).symm
    have hb0 : b = 0 := eq_zero_of_pow_eq_zero (by have := congrArg S3.v (hpow k); rw [hk] at this; exact this.symm)
    have hψ0 : ψ = 0 := by ext p; exact S3.ext (by simp [hb, hb0]) (by simp [hb, hb0])
    simp [hψ0]

lemma S3_ext1 : Ext1Vanishes Alg S3 Csub := by
  intro E _ _ _ p _ hp _
  obtain ⟨e0, he0⟩ := hp ⟨0, 1⟩
  let s : S3 →ₗ[Alg] E :=
    { toFun := fun q => (⟨0, q.u, q.v⟩ : Alg) • e0
      map_add' := fun _ _ => by rw [← add_smul]; congr 1; apply Alg.ext <;> simp
      map_smul' := fun _ _ => by rw [smul_smul]; congr 1; apply Alg.ext <;> simp }
  refine ⟨s, ?_⟩
  ext ⟨u, v⟩
  change p ((⟨0, u, v⟩ : Alg) • e0) = ⟨u, v⟩
  rw [p.map_smul, he0]
  exact S3.ext (by simp) (by simp)

/-- Classification of finite-dimensional indecomposable `Alg`-modules into `{S0, S1, S2, S3}`. -/
def Model : Fin 4 → Type
  | ⟨0, _⟩ => S0 | ⟨1, _⟩ => S1 | ⟨2, _⟩ => S2 | ⟨3, _⟩ => S3

instance modelAddCommGroup : ∀ i : Fin 4, AddCommGroup (Model i)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup S0) | ⟨1, _⟩ => inferInstanceAs (AddCommGroup S1)
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup S2) | ⟨3, _⟩ => inferInstanceAs (AddCommGroup S3)
instance modelModuleR : ∀ i : Fin 4, Module ℝ (Model i)
  | ⟨0, _⟩ => inferInstanceAs (Module ℝ S0) | ⟨1, _⟩ => inferInstanceAs (Module ℝ S1)
  | ⟨2, _⟩ => inferInstanceAs (Module ℝ S2) | ⟨3, _⟩ => inferInstanceAs (Module ℝ S3)
instance modelModuleAlg : ∀ i : Fin 4, Module Alg (Model i)
  | ⟨0, _⟩ => inferInstanceAs (Module Alg S0) | ⟨1, _⟩ => inferInstanceAs (Module Alg S1)
  | ⟨2, _⟩ => inferInstanceAs (Module Alg S2) | ⟨3, _⟩ => inferInstanceAs (Module Alg S3)
instance modelTower : ∀ i : Fin 4, IsScalarTower ℝ Alg (Model i)
  | ⟨0, _⟩ => inferInstanceAs (IsScalarTower ℝ Alg S0) | ⟨1, _⟩ => inferInstanceAs (IsScalarTower ℝ Alg S1)
  | ⟨2, _⟩ => inferInstanceAs (IsScalarTower ℝ Alg S2) | ⟨3, _⟩ => inferInstanceAs (IsScalarTower ℝ Alg S3)
instance modelFinDim : ∀ i : Fin 4, FiniteDimensional ℝ (Model i)
  | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℝ S0) | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℝ S1)
  | ⟨2, _⟩ => inferInstanceAs (FiniteDimensional ℝ S2) | ⟨3, _⟩ => inferInstanceAs (FiniteDimensional ℝ S3)

private lemma iso_of_summand {N T : Type} [AddCommGroup N] [Module Alg N]
    [AddCommGroup T] [Module Alg T] [Nontrivial T] (hN : IsIndecomposable Alg N)
    (P Q : Submodule Alg N) (hPQ : IsCompl P Q) (e : T ≃ₗ[Alg] P) : Nonempty (N ≃ₗ[Alg] T) := by
  have hPne : P ≠ ⊥ := fun h =>
    not_subsingleton T (by
      have : Subsingleton P := h ▸ inferInstanceAs (Subsingleton (⊥ : Submodule Alg N))
      exact e.injective.subsingleton)
  have hPtop : P = ⊤ := by rw [← hPQ.sup_eq_top, (hN.2 P Q hPQ).resolve_left hPne, sup_bot_eq]
  exact ⟨(LinearEquiv.ofTop P hPtop).symm.trans e.symm⟩

private lemma compl_above {E F : Type} [Field F] [AddCommGroup E] [Module F E]
    (A B : Submodule F E) (hAB : Disjoint A B) :
    ∃ W : Submodule F E, IsCompl A W ∧ B ≤ W := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  refine ⟨B ⊔ D, ⟨?_, codisjoint_iff.2 ?_⟩, le_sup_left⟩
  · rw [Submodule.disjoint_def]; intro x hxA hxW
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxW
    have hd0 : d = 0 := by
      have : d ∈ (A ⊔ B) ⊓ D := ⟨by
        have := Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb)
        simpa using this, hd⟩
      rwa [hD.inf_eq_bot] at this
    subst hd0; rw [add_zero] at hxA ⊢; exact Submodule.disjoint_def.1 hAB b hxA hb
  · rw [← sup_assoc, hD.sup_eq_top]

lemma classify_indec (N : Type) [AddCommGroup N] [Module ℝ N] [Module Alg N]
    [IsScalarTower ℝ Alg N] (hN : IsIndecomposable Alg N) :
    ∃ i : Fin 4, Nonempty (N ≃ₗ[Alg] Model i) := by
  let N1 : Submodule ℝ N :=
    { carrier := {x | Alg.e1 • x = x}
      add_mem' := fun ha hb => by change Alg.e1 • _ = _; rw [smul_add, ha, hb]
      zero_mem' := smul_zero _
      smul_mem' := fun c x hx => by
        change Alg.e1 • (c • x) = c • x
        rw [← algebraMap_smul Alg c, smul_smul,
          show Alg.e1 * algebraMap ℝ Alg c = algebraMap ℝ Alg c * Alg.e1 by
            apply Alg.ext <;> simp [Alg.e1, Algebra.algebraMap_eq_smul_one],
          ← smul_smul, hx] }
  let N2 : Submodule ℝ N :=
    { carrier := {x | Alg.e2 • x = x}
      add_mem' := fun ha hb => by change Alg.e2 • _ = _; rw [smul_add, ha, hb]
      zero_mem' := smul_zero _
      smul_mem' := fun c x hx => by
        change Alg.e2 • (c • x) = c • x
        rw [← algebraMap_smul Alg c, smul_smul,
          show Alg.e2 * algebraMap ℝ Alg c = algebraMap ℝ Alg c * Alg.e2 by
            apply Alg.ext <;> simp [Alg.e2, Algebra.algebraMap_eq_smul_one],
          ← smul_smul, hx] }
  have hpeirce : ∀ x : N, x = Alg.e1 • x + Alg.e2 • x := fun x => by
    rw [← add_smul, show Alg.e1 + Alg.e2 = 1 by apply Alg.ext <;> simp [Alg.e1, Alg.e2], one_smul]
  have he1_mem : ∀ x : N, Alg.e1 • x ∈ N1 := fun x => by
    change Alg.e1 • (Alg.e1 • x) = Alg.e1 • x
    rw [smul_smul, show Alg.e1 * Alg.e1 = Alg.e1 by apply Alg.ext <;> simp [Alg.e1]]
  have he2_mem : ∀ x : N, Alg.e2 • x ∈ N2 := fun x => by
    change Alg.e2 • (Alg.e2 • x) = Alg.e2 • x
    rw [smul_smul, show Alg.e2 * Alg.e2 = Alg.e2 by apply Alg.ext <;> simp [Alg.e2]]
  have he1_N2 : ∀ x : N2, Alg.e1 • (x : N) = 0 := fun ⟨x, hx⟩ => by
    calc Alg.e1 • x = Alg.e1 • (Alg.e2 • x) := by rw [hx]
      _ = (Alg.e1 * Alg.e2) • x := smul_smul _ _ _
      _ = 0 := by rw [show Alg.e1 * Alg.e2 = 0 by apply Alg.ext <;> simp [Alg.e1, Alg.e2], zero_smul]
  have he2_N1 : ∀ x : N1, Alg.e2 • (x : N) = 0 := fun ⟨x, hx⟩ => by
    calc Alg.e2 • x = Alg.e2 • (Alg.e1 • x) := by rw [hx]
      _ = (Alg.e2 * Alg.e1) • x := smul_smul _ _ _
      _ = 0 := by rw [show Alg.e2 * Alg.e1 = 0 by apply Alg.ext <;> simp [Alg.e1, Alg.e2], zero_smul]
  let _ : Module ℂ N2 :=
    { smul := fun w x => ⟨(⟨0, 0, w⟩ : Alg) • (x : N), by
        change Alg.e2 • ((⟨0, 0, w⟩ : Alg) • (x : N)) = _
        rw [smul_smul, show Alg.e2 * ⟨0, 0, w⟩ = ⟨0, 0, w⟩ by apply Alg.ext <;> simp [Alg.e2]]⟩
      one_smul := fun ⟨_, hx⟩ => Subtype.ext hx
      mul_smul := fun w₁ w₂ ⟨x, _⟩ => Subtype.ext (by
        change (⟨0, 0, w₁ * w₂⟩ : Alg) • x = (⟨0, 0, w₁⟩ : Alg) • ((⟨0, 0, w₂⟩ : Alg) • x)
        rw [smul_smul]; congr 1; apply Alg.ext <;> simp)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun w₁ w₂ ⟨x, _⟩ => Subtype.ext (by
        change (⟨0, 0, w₁ + w₂⟩ : Alg) • x = (⟨0, 0, w₁⟩ : Alg) • x + (⟨0, 0, w₂⟩ : Alg) • x
        rw [← add_smul]; congr 1; apply Alg.ext <;> simp)
      zero_smul := fun ⟨x, _⟩ => Subtype.ext (zero_smul Alg x) }
  have hR_smul_N2 : ∀ (c : ℝ) (x : N2), ((c : ℂ) • x : N2) = c • x := fun c ⟨x, hx⟩ => Subtype.ext (by
    change (⟨0, 0, (c : ℂ)⟩ : Alg) • x = c • x
    rw [← algebraMap_smul Alg c x]
    calc (⟨0, 0, (c : ℂ)⟩ : Alg) • x = ((⟨0, 0, (c : ℂ)⟩ : Alg) * Alg.e2) • x := by
          congr 1; apply Alg.ext <;> simp [Alg.e2]
      _ = (algebraMap ℝ Alg c * Alg.e2) • x := by
          congr 1; apply Alg.ext <;> simp [Alg.e2, Algebra.algebraMap_eq_smul_one]
      _ = algebraMap ℝ Alg c • (Alg.e2 • x) := (smul_smul _ _ _).symm
      _ = algebraMap ℝ Alg c • x := by rw [hx])
  let _ : IsScalarTower ℝ ℂ N2 := ⟨fun c w x => by
    rw [← hR_smul_N2 c (w • x), smul_smul, Complex.real_smul]⟩
  let f : N2 →ₗ[ℝ] N1 :=
    { toFun := fun x => ⟨Alg.u0 • (x : N), by
        change Alg.e1 • (Alg.u0 • (x : N)) = Alg.u0 • (x : N)
        rw [smul_smul, show Alg.e1 * Alg.u0 = Alg.u0 by apply Alg.ext <;> simp [Alg.e1, Alg.u0]]⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change Alg.u0 • (c • (x : N)) = c • (Alg.u0 • (x : N))
        rw [← algebraMap_smul Alg c, ← algebraMap_smul Alg c, smul_smul, smul_smul]
        congr 1; apply Alg.ext <;> simp [Alg.u0, Algebra.algebraMap_eq_smul_one]) }
  have hact_N1 : ∀ (a : Alg) (y : N1), a • (y : N) = a.r • (y : N) := fun a ⟨y, hy⟩ => by
    rw [← algebraMap_smul Alg a.r y]
    calc a • y = a • (Alg.e1 • y) := by rw [hy]
      _ = (a * Alg.e1) • y := smul_smul _ _ _
      _ = (algebraMap ℝ Alg a.r * Alg.e1) • y := by
          congr 1; apply Alg.ext <;> simp [Alg.e1, Algebra.algebraMap_eq_smul_one]
      _ = algebraMap ℝ Alg a.r • (Alg.e1 • y) := (smul_smul _ _ _).symm
      _ = algebraMap ℝ Alg a.r • y := by rw [hy]
  have hact_N2 : ∀ (a : Alg) (x : N2), a • (x : N) = (f (a.z • x) : N) + ((a.w • x : N2) : N) := fun a ⟨x, hx⟩ => by
    change a • x = Alg.u0 • ((⟨0, 0, a.z⟩ : Alg) • x) + (⟨0, 0, a.w⟩ : Alg) • x
    rw [smul_smul, ← add_smul]
    calc a • x = a • (Alg.e2 • x) := by rw [hx]
      _ = (a * Alg.e2) • x := smul_smul _ _ _
      _ = (Alg.u0 * ⟨0, 0, a.z⟩ + ⟨0, 0, a.w⟩) • x := by
          congr 1; apply Alg.ext <;> simp [Alg.e2, Alg.u0]
  let mkSub (V1 : Submodule ℝ N1) (V2 : Submodule ℂ N2) (hf : ∀ x ∈ V2, f x ∈ V1) : Submodule Alg N :=
    { carrier := {n : N | ∃ y ∈ V1, ∃ x ∈ V2, n = (y : N) + (x : N)}
      zero_mem' := ⟨0, V1.zero_mem, 0, V2.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, x₁, hx₁, rfl⟩ ⟨y₂, hy₂, x₂, hx₂, rfl⟩
        exact ⟨y₁ + y₂, V1.add_mem hy₁ hy₂, x₁ + x₂, V2.add_mem hx₁ hx₂, by simp only [Submodule.coe_add]; abel⟩
      smul_mem' := by
        rintro a _ ⟨y, hy, x, hx, rfl⟩
        rw [smul_add, hact_N1, hact_N2]
        exact ⟨a.r • y + f (a.z • x), V1.add_mem (V1.smul_mem a.r hy) (hf _ (V2.smul_mem a.z hx)),
          a.w • x, V2.smul_mem a.w hx, by simp only [Submodule.coe_add, Submodule.coe_smul]; abel⟩ }
  have hmk_compl : ∀ (V1 W1 : Submodule ℝ N1) (V2 W2 : Submodule ℂ N2)
      (hV : ∀ x ∈ V2, f x ∈ V1) (hW : ∀ x ∈ W2, f x ∈ W1),
      IsCompl V1 W1 → IsCompl V2 W2 → IsCompl (mkSub V1 V2 hV) (mkSub W1 W2 hW) := by
    intro V1 W1 V2 W2 hV hW h1 h2
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [eq_bot_iff]; rintro n ⟨⟨y₁, hy₁, x₁, hx₁, hne1⟩, ⟨y₂, hy₂, x₂, hx₂, hne2⟩⟩
      have heq1 : y₁ = y₂ := Subtype.ext (by
        have h := congrArg (fun z : N => Alg.e1 • z) (hne1.symm.trans hne2)
        have h1' : Alg.e1 • (y₁ : N) = y₁ := y₁.2
        have h2' : Alg.e1 • (y₂ : N) = y₂ := y₂.2
        simpa [smul_add, h1', h2', he1_N2] using h)
      have heq2 : x₁ = x₂ := Subtype.ext (by
        have h := congrArg (fun z : N => Alg.e2 • z) (hne1.symm.trans hne2)
        have h1' : Alg.e2 • (x₁ : N) = x₁ := x₁.2
        have h2' : Alg.e2 • (x₂ : N) = x₂ := x₂.2
        simpa [smul_add, h1', h2', he2_N1] using h)
      have hy0 : y₁ = 0 := by have : y₁ ∈ V1 ⊓ W1 := ⟨hy₁, heq1 ▸ hy₂⟩; rwa [h1.inf_eq_bot] at this
      have hx0 : x₁ = 0 := by have : x₁ ∈ V2 ⊓ W2 := ⟨hx₁, heq2 ▸ hx₂⟩; rwa [h2.inf_eq_bot] at this
      simp [hne1, hy0, hx0]
    · rw [eq_top_iff]; intro n _
      obtain ⟨y₁, hy₁, y₂, hy₂, hyeq⟩ := Submodule.mem_sup.1 (h1.sup_eq_top ▸ Submodule.mem_top : ⟨Alg.e1 • n, he1_mem n⟩ ∈ V1 ⊔ W1)
      obtain ⟨x₁, hx₁, x₂, hx₂, hxeq⟩ := Submodule.mem_sup.1 (h2.sup_eq_top ▸ Submodule.mem_top : ⟨Alg.e2 • n, he2_mem n⟩ ∈ V2 ⊔ W2)
      have hyeq' : (y₁ : N) + (y₂ : N) = Alg.e1 • n := congrArg Subtype.val hyeq
      have hxeq' : (x₁ : N) + (x₂ : N) = Alg.e2 • n := congrArg Subtype.val hxeq
      have hdecomp : n = ((y₁ : N) + (x₁ : N)) + ((y₂ : N) + (x₂ : N)) := by
        rw [hpeirce n, ← hyeq', ← hxeq']; abel
      rw [hdecomp]; exact Submodule.add_mem_sup ⟨y₁, hy₁, x₁, hx₁, rfl⟩ ⟨y₂, hy₂, x₂, hx₂, rfl⟩
  by_cases hC1 : ∃ x : N2, x ≠ 0 ∧ f x = 0 ∧ f (Complex.I • x) = 0
  · obtain ⟨x, hx0, hfx, hfix⟩ := hC1
    let V2 : Submodule ℂ N2 := Submodule.span ℂ {x}
    have hV2_f : ∀ u ∈ V2, f u ∈ (⊥ : Submodule ℝ N1) := fun u hu => by
      obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have hw : w • x = w.re • x + w.im • (Complex.I • x) := by
        rw [← hR_smul_N2, ← hR_smul_N2, smul_smul, ← add_smul, Complex.re_add_im w]
      rw [hw, map_add, map_smul, map_smul, hfx, hfix, smul_zero, smul_zero, add_zero]; rfl
    obtain ⟨W2, hW2⟩ := Submodule.exists_isCompl V2
    let P := mkSub ⊥ V2 hV2_f; let Q := mkSub ⊤ W2 (fun _ _ => Submodule.mem_top)
    let phi : S1 →ₗ[Alg] P :=
      { toFun := fun s => ⟨((s.v • x : N2) : N), 0, rfl, s.v • x, Submodule.smul_mem _ s.v (Submodule.subset_span rfl), by simp⟩
        map_add' := fun a b => Subtype.ext (by change (((a.v + b.v) • x : N2) : N) = _; rw [add_smul]; rfl)
        map_smul' := fun a s => Subtype.ext (by
          change (((a.w * s.v) • x : N2) : N) = a • ((s.v • x : N2) : N)
          rw [hact_N2, (Submodule.mem_bot ℝ).1 (hV2_f _ (Submodule.smul_mem V2 a.z (Submodule.smul_mem V2 s.v (Submodule.subset_span rfl)))),
            Submodule.coe_zero, zero_add, mul_smul]) }
    have hbij : Function.Bijective phi := ⟨by
      rw [injective_iff_map_eq_zero]; rintro ⟨w⟩ h0
      have h0' : ((w • x : N2) : N) = 0 := congrArg Subtype.val h0
      exact S1.ext (smul_left_injective ℂ hx0 ((Subtype.ext h0').trans (zero_smul ℂ x).symm)), by
      rintro ⟨_, y, hy, u, hu, rfl⟩
      obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 hu
      exact ⟨⟨w⟩, Subtype.ext (by
        change ((w • x : N2) : N) = (y : N) + (u : N)
        rw [hw, (Submodule.mem_bot ℝ).1 hy, Submodule.coe_zero, zero_add])⟩⟩
    exact ⟨⟨1, by decide⟩, iso_of_summand (T := S1) hN P Q (hmk_compl ⊥ ⊤ V2 W2 hV2_f (fun _ _ => Submodule.mem_top) isCompl_bot_top hW2) (LinearEquiv.ofBijective phi hbij)⟩
  · push Not at hC1
    by_cases hC2 : ∃ x : N2, x ≠ 0 ∧ f x = 0
    · obtain ⟨x, hx0, hfx⟩ := hC2
      have hfix0 : f (Complex.I • x) ≠ 0 := hC1 x hx0 hfx
      let K : Submodule ℝ N2 := LinearMap.ker f
      let Rx : Submodule ℝ K := Submodule.span ℝ {⟨x, hfx⟩}
      obtain ⟨K', hK'⟩ := Submodule.exists_isCompl Rx
      let K'sub : Submodule ℝ N2 := K'.map K.subtype
      let W' : Submodule ℂ N2 :=
        { carrier := {u : N2 | ∃ k₁ ∈ K'sub, ∃ k₂ ∈ K'sub, u = k₁ + Complex.I • k₂}
          zero_mem' := ⟨0, K'sub.zero_mem, 0, K'sub.zero_mem, by simp⟩
          add_mem' := by
            rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
            exact ⟨a₁ + a₂, K'sub.add_mem ha₁ ha₂, b₁ + b₂, K'sub.add_mem hb₁ hb₂, by rw [smul_add]; abel⟩
          smul_mem' := by
            rintro w _ ⟨k₁, hk₁, k₂, hk₂, rfl⟩
            have hdec : w • (k₁ + Complex.I • k₂) =
                (w.re • k₁ - w.im • k₂) + Complex.I • (w.im • k₁ + w.re • k₂) := by
              have hw1 : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp
              have hw2 : w * Complex.I = -(w.im : ℂ) + Complex.I * (w.re : ℂ) := by apply Complex.ext <;> simp
              rw [← hR_smul_N2 w.re k₁, ← hR_smul_N2 w.im k₂, ← hR_smul_N2 w.im k₁, ← hR_smul_N2 w.re k₂,
                smul_add, smul_add, smul_smul, smul_smul, smul_smul, hw2, add_smul, neg_smul]
              conv_lhs => arg 1; rw [hw1]
              rw [add_smul]; abel
            rw [hdec]
            exact ⟨w.re • k₁ - w.im • k₂, K'sub.sub_mem (K'sub.smul_mem _ hk₁) (K'sub.smul_mem _ hk₂),
              w.im • k₁ + w.re • k₂, K'sub.add_mem (K'sub.smul_mem _ hk₁) (K'sub.smul_mem _ hk₂), rfl⟩ }
      let V2 : Submodule ℂ N2 := Submodule.span ℂ {x}
      have hV2_disj : Disjoint V2 W' := by
        rw [Submodule.disjoint_def]; rintro _ huV ⟨k₁, hk₁, k₂, hk₂, rfl⟩
        obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 huV
        have hk₁K : k₁ ∈ K := by rcases hk₁ with ⟨⟨k, hk⟩, _, rfl⟩; exact hk
        have hk₂K : k₂ ∈ K := by rcases hk₂ with ⟨⟨k, hk⟩, _, rfl⟩; exact hk
        have h1 : w.re • x - k₁ = Complex.I • (k₂ - w.im • x) := by
          have hw' : w • x = w.re • x + Complex.I • (w.im • x) := by
            rw [← hR_smul_N2, ← hR_smul_N2, smul_smul, mul_comm Complex.I, ← add_smul, Complex.re_add_im w]
          rw [hw'] at hw
          rw [smul_sub, sub_eq_iff_eq_add]
          calc w.re • x = (w.re • x + Complex.I • (w.im • x)) - Complex.I • (w.im • x) := by abel
            _ = (k₁ + Complex.I • k₂) - Complex.I • (w.im • x) := by rw [hw]
            _ = Complex.I • k₂ - Complex.I • (w.im • x) + k₁ := by abel
        have hzero : k₂ - w.im • x = 0 := by
          by_contra hne
          exact hC1 _ hne (K.sub_mem hk₂K (K.smul_mem _ hfx)) (h1 ▸ K.sub_mem (K.smul_mem _ hfx) hk₁K)
        have hk₂_eq : k₂ = w.im • x := sub_eq_zero.1 hzero
        have hk₁_eq : k₁ = w.re • x := (sub_eq_zero.1 (by rw [h1, hzero, smul_zero])).symm
        have hk0 : ∀ (k : N2) (c : ℝ), k ∈ K'sub → k = c • x → k = 0 := fun k c hk hc => by
          rcases hk with ⟨a, haK', rfl⟩
          have : a ∈ Rx ⊓ K' := ⟨Submodule.mem_span_singleton.2 ⟨c, Subtype.ext hc.symm⟩, haK'⟩
          rw [hK'.inf_eq_bot] at this; exact congrArg Subtype.val this
        simp [hk0 k₁ w.re hk₁ hk₁_eq, hk0 k₂ w.im hk₂ hk₂_eq]
      obtain ⟨W2, hVW2, hW'_le⟩ := compl_above V2 W' hV2_disj
      let V1 : Submodule ℝ N1 := Submodule.span ℝ {f (Complex.I • x)}
      let fW2 : Submodule ℝ N1 := (W2.restrictScalars ℝ).map f
      have hV1_disj : Disjoint V1 fW2 := by
        rw [Submodule.disjoint_def]; rintro _ hyV ⟨v, hvW2, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hyV
        by_cases hc0 : c = 0
        · rw [← hc, hc0, zero_smul]
        · have hker : c • (Complex.I • x) - v ∈ K := by change f _ = 0; rw [map_sub, map_smul, hc, sub_self]
          obtain ⟨a, haRx, b, hbK', hab⟩ := Submodule.mem_sup.1 (hK'.sup_eq_top ▸ Submodule.mem_top : (⟨_, hker⟩ : K) ∈ Rx ⊔ K')
          obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 haRx
          have heq : (Complex.I * (c : ℂ) - (d : ℂ)) • x = v + (b : N2) := by
            have hab' : (a : N2) + (b : N2) = c • (Complex.I • x) - v := congrArg Subtype.val hab
            have ha' : (a : N2) = d • x := congrArg Subtype.val hd.symm
            rw [sub_smul, mul_smul, hR_smul_N2, hR_smul_N2,
              show Complex.I • (c • x) = c • (Complex.I • x) by
                rw [← hR_smul_N2, ← hR_smul_N2, smul_smul, smul_smul, mul_comm], ← ha']
            calc c • (Complex.I • x) - (a : N2) = ((a : N2) + (b : N2) + v) - (a : N2) := by
                  rw [eq_add_of_sub_eq hab'.symm]
              _ = v + (b : N2) := by abel
          have hbW2 : (b : N2) ∈ W2 := hW'_le ⟨(b : N2), ⟨b, hbK', rfl⟩, 0, K'sub.zero_mem, by simp⟩
          have hv_in : (Complex.I * (c : ℂ) - (d : ℂ)) • x ∈ V2 ⊓ W2 :=
            ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), heq ▸ W2.add_mem hvW2 hbW2⟩
          rw [hVW2.inf_eq_bot] at hv_in
          have hcoef0 : Complex.I * (c : ℂ) - (d : ℂ) = 0 := smul_left_injective ℂ hx0 (by simpa using hv_in)
          exact absurd (by simpa using congrArg Complex.im hcoef0) hc0
      obtain ⟨W1, hVW1, hfW2_le⟩ := compl_above V1 fW2 hV1_disj
      have hV_f : ∀ u ∈ V2, f u ∈ V1 := fun u hu => by
        obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.1 hu
        have hw : w • x = w.re • x + w.im • (Complex.I • x) := by
          rw [← hR_smul_N2, ← hR_smul_N2, smul_smul, ← add_smul, Complex.re_add_im w]
        rw [hw, map_add, map_smul, map_smul, hfx, smul_zero, zero_add]
        exact Submodule.smul_mem _ w.im (Submodule.subset_span rfl)
      let P := mkSub V1 V2 hV_f; let Q := mkSub W1 W2 (fun u hu => hfW2_le ⟨u, hu, rfl⟩)
      let phi : S2 →ₗ[Alg] P :=
        { toFun := fun s => ⟨((s.x • f (Complex.I • x) : N1) : N) + ((s.v • x : N2) : N),
            s.x • f (Complex.I • x), Submodule.smul_mem _ s.x (Submodule.subset_span rfl),
            s.v • x, Submodule.smul_mem _ s.v (Submodule.subset_span rfl), rfl⟩
          map_add' := fun a b => Subtype.ext (by
            change (((a.x + b.x) • f (Complex.I • x) : N1) : N) + (((a.v + b.v) • x : N2) : N) = _
            rw [add_smul, add_smul]; simp only [Submodule.coe_add]; abel)
          map_smul' := fun b s => Subtype.ext (by
            change (((b.r * s.x + (b.z * s.v).im) • f (Complex.I • x) : N1) : N) + (((b.w * s.v) • x : N2) : N) =
              b • (((s.x • f (Complex.I • x) : N1) : N) + ((s.v • x : N2) : N))
            rw [smul_add, hact_N1, hact_N2]
            have hzw : f (b.z • (s.v • x)) = (b.z * s.v).im • f (Complex.I • x) := by
              rw [smul_smul, show (b.z * s.v) • x = (b.z * s.v).re • x + (b.z * s.v).im • (Complex.I • x) by
                rw [← hR_smul_N2, ← hR_smul_N2, smul_smul, ← add_smul, Complex.re_add_im (b.z * s.v)],
                map_add, map_smul, map_smul, hfx, smul_zero, zero_add]
            rw [hzw, add_smul, mul_smul, mul_smul]; simp only [Submodule.coe_add, Submodule.coe_smul]; abel) }
      have hbij : Function.Bijective phi := ⟨by
        rw [injective_iff_map_eq_zero]; rintro ⟨a, w⟩ h0
        have h0' : ((a • f (Complex.I • x) : N1) : N) + ((w • x : N2) : N) = 0 := congrArg Subtype.val h0
        have hwx : Alg.e2 • ((w • x : N2) : N) = ((w • x : N2) : N) := (w • x : N2).2
        have h := congrArg (fun z : N => Alg.e2 • z) h0'
        rw [smul_add, he2_N1 (a • f (Complex.I • x)), hwx, zero_add, smul_zero] at h
        have hw0 : w = 0 := smul_left_injective ℂ hx0 ((Subtype.ext h).trans (zero_smul ℂ x).symm)
        subst hw0; simp only [zero_smul, Submodule.coe_zero, add_zero] at h0'
        exact S2.ext (smul_left_injective ℝ hfix0 ((Subtype.ext h0').trans (zero_smul ℝ _).symm)) rfl, by
        rintro ⟨_, y, hy, u, hu, rfl⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy
        obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 hu
        exact ⟨⟨a, w⟩, Subtype.ext (by
          change ((a • f (Complex.I • x) : N1) : N) + ((w • x : N2) : N) = (y : N) + (u : N)
          rw [ha, hw])⟩⟩
      exact ⟨⟨2, by decide⟩, iso_of_summand (T := S2) hN P Q (hmk_compl V1 W1 V2 W2 hV_f (fun u hu => hfW2_le ⟨u, hu, rfl⟩) hVW1 hVW2) (LinearEquiv.ofBijective phi hbij)⟩
    · push Not at hC2
      by_cases hN2 : ∃ x : N2, x ≠ 0
      · obtain ⟨x, hx0⟩ := hN2
        have hf_inj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]; intro u hu; by_contra hne; exact hC2 u hne hu
        let V2 : Submodule ℂ N2 := Submodule.span ℂ {x}
        obtain ⟨W2, hW2⟩ := Submodule.exists_isCompl V2
        let V1 : Submodule ℝ N1 := (V2.restrictScalars ℝ).map f
        let fW2 : Submodule ℝ N1 := (W2.restrictScalars ℝ).map f
        have hV1_disj : Disjoint V1 fW2 := by
          rw [Submodule.disjoint_def]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hfv⟩
          have hu0 : u = 0 := by have : u ∈ V2 ⊓ W2 := ⟨hu, (hf_inj hfv.symm) ▸ hv⟩; rwa [hW2.inf_eq_bot] at this
          simp [hu0]
        obtain ⟨W1, hVW1, hfW2_le⟩ := compl_above V1 fW2 hV1_disj
        let P := mkSub V1 V2 (fun u hu => ⟨u, hu, rfl⟩)
        let Q := mkSub W1 W2 (fun u hu => hfW2_le ⟨u, hu, rfl⟩)
        let phi : S3 →ₗ[Alg] P :=
          { toFun := fun s => ⟨(f (s.u • x) : N) + ((s.v • x : N2) : N),
              f (s.u • x), ⟨s.u • x, Submodule.smul_mem _ s.u (Submodule.subset_span rfl), rfl⟩,
              s.v • x, Submodule.smul_mem _ s.v (Submodule.subset_span rfl), rfl⟩
            map_add' := fun a b => Subtype.ext (by
              change (f ((a.u + b.u) • x) : N) + (((a.v + b.v) • x : N2) : N) = _
              rw [add_smul, add_smul, map_add]; simp only [Submodule.coe_add]; abel)
            map_smul' := fun a s => Subtype.ext (by
              change (f (((a.r : ℂ) * s.u + a.z * s.v) • x) : N) + (((a.w * s.v) • x : N2) : N) =
                a • ((f (s.u • x) : N) + ((s.v • x : N2) : N))
              rw [smul_add, hact_N1, hact_N2, add_smul, map_add, mul_smul, mul_smul, mul_smul, hR_smul_N2, map_smul]
              simp only [Submodule.coe_add, Submodule.coe_smul]; abel) }
        have hbij : Function.Bijective phi := ⟨by
          rw [injective_iff_map_eq_zero]; rintro ⟨u, v⟩ h0
          have h0' : (f (u • x) : N) + ((v • x : N2) : N) = 0 := congrArg Subtype.val h0
          have hvx : Alg.e2 • ((v • x : N2) : N) = ((v • x : N2) : N) := (v • x : N2).2
          have h := congrArg (fun z : N => Alg.e2 • z) h0'
          rw [smul_add, he2_N1 (f (u • x)), hvx, zero_add, smul_zero] at h
          have hv0 : v = 0 := smul_left_injective ℂ hx0 ((Subtype.ext h).trans (zero_smul ℂ x).symm)
          subst hv0; simp only [zero_smul, Submodule.coe_zero, add_zero] at h0'
          exact S3.ext (smul_left_injective ℂ hx0 ((hf_inj ((Subtype.ext h0').trans (map_zero f).symm)).trans (zero_smul ℂ x).symm)) rfl, by
          rintro ⟨_, _, ⟨u', hu', rfl⟩, v', hv', rfl⟩
          obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hu'
          obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 hv'
          exact ⟨⟨u, v⟩, Subtype.ext (by
            change (f (u • x) : N) + ((v • x : N2) : N) = (f u' : N) + (v' : N)
            rw [hu, hv])⟩⟩
        exact ⟨⟨3, by decide⟩, iso_of_summand (T := S3) hN P Q (hmk_compl V1 W1 V2 W2 (fun u hu => ⟨u, hu, rfl⟩) (fun u hu => hfW2_le ⟨u, hu, rfl⟩) hVW1 hW2) (LinearEquiv.ofBijective phi hbij)⟩
      · push Not at hN2
        have hN1_nontriv : ∃ y : N1, y ≠ 0 := by
          have : Nontrivial N := hN.1
          obtain ⟨z, hz0⟩ := exists_ne (0 : N)
          have hz2 : Alg.e2 • z = 0 := congrArg Subtype.val (hN2 ⟨Alg.e2 • z, he2_mem z⟩)
          have hz1 : Alg.e1 • z = z := by have := hpeirce z; rw [hz2, add_zero] at this; exact this.symm
          exact ⟨⟨z, hz1⟩, fun h => hz0 (congrArg Subtype.val h)⟩
        obtain ⟨y, hy0⟩ := hN1_nontriv
        let V1 : Submodule ℝ N1 := Submodule.span ℝ {y}
        obtain ⟨W1, hW1⟩ := Submodule.exists_isCompl V1
        let P := mkSub V1 ⊥ (fun u hu => by rw [(Submodule.mem_bot ℂ).1 hu, map_zero]; exact V1.zero_mem)
        let Q := mkSub W1 ⊤ (fun u _ => by rw [hN2 u, map_zero]; exact W1.zero_mem)
        let phi : S0 →ₗ[Alg] P :=
          { toFun := fun s => ⟨((s.x • y : N1) : N), s.x • y, Submodule.smul_mem _ s.x (Submodule.subset_span rfl), 0, rfl, by simp⟩
            map_add' := fun a b => Subtype.ext (by change (((a.x + b.x) • y : N1) : N) = _; rw [add_smul]; rfl)
            map_smul' := fun b s => Subtype.ext (by
              change (((b.r * s.x) • y : N1) : N) = b • ((s.x • y : N1) : N); rw [hact_N1, mul_smul]; rfl) }
        have hbij : Function.Bijective phi := ⟨by
          rw [injective_iff_map_eq_zero]; rintro ⟨a⟩ h0
          have h0' : ((a • y : N1) : N) = 0 := congrArg Subtype.val h0
          exact S0.ext (smul_left_injective ℝ hy0 ((Subtype.ext h0').trans (zero_smul ℝ y).symm)), by
          rintro ⟨_, y', hy', u, hu, rfl⟩
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
          exact ⟨⟨a⟩, Subtype.ext (by
            change ((a • y : N1) : N) = (y' : N) + (u : N)
            rw [ha, (Submodule.mem_bot ℂ).1 hu, Submodule.coe_zero, add_zero])⟩⟩
        exact ⟨⟨0, by decide⟩, iso_of_summand (T := S0) hN P Q (hmk_compl V1 W1 ⊥ ⊤ (fun u hu => by rw [(Submodule.mem_bot ℂ).1 hu, map_zero]; exact V1.zero_mem) (fun u _ => by rw [hN2 u, map_zero]; exact W1.zero_mem) hW1 isCompl_bot_top) (LinearEquiv.ofBijective phi hbij)⟩

lemma alg_finite_rep_type : HasFiniteRepType ℝ Alg :=
  ⟨4, Model, modelAddCommGroup, modelModuleR, modelModuleAlg, modelTower, modelFinDim,
    fun N _ _ _ _ _ hN => classify_indec N hN⟩

end OMA.MO448404

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448404.main) := by
  intro h
  exact h ℝ OMA.MO448404.Alg OMA.MO448404.S3 OMA.MO448404.Csub OMA.MO448404.Csub'
    OMA.MO448404.S3_indec OMA.MO448404.Csub_indec OMA.MO448404.Csub'_indec
    OMA.MO448404.Csub_iso OMA.MO448404.Csub_disjoint OMA.MO448404.S3_ext1
    OMA.MO448404.S3_end_cond OMA.MO448404.alg_finite_rep_type
