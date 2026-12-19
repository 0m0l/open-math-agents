import OMAStatements.S_mo_163140

/-!
# Counterexample to Poincaré duality for quasi-free algebras

We disprove `OMA.S_mo_163140.main` over `ℚ` using the 3-dimensional upper-triangular
matrix algebra `T₂(ℚ)`. We prove that `T₂(ℚ)` is quasi-free (its universal differential
bimodule `Ω¹(T₂(ℚ))` is a direct summand of `(T₂(ℚ)ᵉ)²`, hence projective over `T₂(ℚ)ᵉ`),
and show that both `Ext⁰_{Aᵉ}(A, Aᵉ)` and `Ext¹_{Aᵉ}(A, Aᵉ)` are nonzero.
-/

namespace OMA.Proof_mo_163140

open OMA.S_mo_163140 CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

noncomputable section

/-- The 2x2 upper-triangular matrix algebra over `ℚ`. -/
structure T2 where
  a : ℚ
  b : ℚ
  c : ℚ

private theorem T2.ext {x y : T2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨ha, hb, hc⟩

instance : Zero T2 := ⟨⟨0, 0, 0⟩⟩
instance : One T2 := ⟨⟨1, 0, 1⟩⟩
instance : Add T2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg T2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub T2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul T2 := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩⟩

@[simp] private theorem t2_zero_a : (0 : T2).a = 0 := rfl
@[simp] private theorem t2_zero_b : (0 : T2).b = 0 := rfl
@[simp] private theorem t2_zero_c : (0 : T2).c = 0 := rfl
@[simp] private theorem t2_one_a : (1 : T2).a = 1 := rfl
@[simp] private theorem t2_one_b : (1 : T2).b = 0 := rfl
@[simp] private theorem t2_one_c : (1 : T2).c = 1 := rfl
@[simp] private theorem t2_add_a (x y : T2) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem t2_add_b (x y : T2) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem t2_add_c (x y : T2) : (x + y).c = x.c + y.c := rfl
@[simp] private theorem t2_neg_a (x : T2) : (-x).a = -x.a := rfl
@[simp] private theorem t2_neg_b (x : T2) : (-x).b = -x.b := rfl
@[simp] private theorem t2_neg_c (x : T2) : (-x).c = -x.c := rfl
@[simp] private theorem t2_sub_a (x y : T2) : (x - y).a = x.a - y.a := rfl
@[simp] private theorem t2_sub_b (x y : T2) : (x - y).b = x.b - y.b := rfl
@[simp] private theorem t2_sub_c (x y : T2) : (x - y).c = x.c - y.c := rfl
@[simp] private theorem t2_mul_a (x y : T2) : (x * y).a = x.a * y.a := rfl
@[simp] private theorem t2_mul_b (x y : T2) : (x * y).b = x.a * y.b + x.b * y.c := rfl
@[simp] private theorem t2_mul_c (x y : T2) : (x * y).c = x.c * y.c := rfl

instance : Ring T2 where
  add := (· + ·)
  add_assoc x y z := T2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add x := T2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero x := T2.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  zsmul := zsmulRec
  neg_add_cancel x := T2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := T2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := T2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul := (· * ·)
  mul_assoc x y z := T2.ext (mul_assoc _ _ _) (by simp; ring) (mul_assoc _ _ _)
  one := 1
  one_mul x := T2.ext (one_mul _) (by simp) (one_mul _)
  mul_one x := T2.ext (mul_one _) (by simp) (mul_one _)
  zero_mul x := T2.ext (zero_mul _) (by simp) (zero_mul _)
  mul_zero x := T2.ext (mul_zero _) (by simp) (mul_zero _)
  left_distrib x y z := T2.ext (left_distrib _ _ _) (by simp; ring) (left_distrib _ _ _)
  right_distrib x y z := T2.ext (right_distrib _ _ _) (by simp; ring) (right_distrib _ _ _)

instance : Algebra ℚ T2 where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => T2.ext rfl (by simp) rfl
      map_zero' := rfl
      map_add' := fun r s => T2.ext rfl (by simp) rfl }
  smul r x := ⟨r * x.a, r * x.b, r * x.c⟩
  commutes' r x := T2.ext (mul_comm _ _)
    (by change r * x.b + 0 * x.c = x.a * 0 + x.b * r; ring) (mul_comm _ _)
  smul_def' r x := T2.ext rfl (by change r * x.b = r * x.b + 0 * x.c; ring) rfl

@[simp] private theorem t2_smul_a (r : ℚ) (x : T2) : (r • x).a = r * x.a := rfl
@[simp] private theorem t2_smul_b (r : ℚ) (x : T2) : (r • x).b = r * x.b := rfl
@[simp] private theorem t2_smul_c (r : ℚ) (x : T2) : (r • x).c = r * x.c := rfl

private theorem t2_add (x y : T2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private theorem t2_mul (x y : T2) : x * y = ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩ := rfl

private def e1 : T2 := ⟨1, 0, 0⟩
private def e2 : T2 := ⟨0, 0, 1⟩
private def x0 : T2 := ⟨0, 1, 0⟩

private theorem e1_add_e2 : e1 + e2 = (1 : T2) := by
  apply T2.ext <;> simp [e1, e2]

private def c1 : T2 →ₗ[ℚ] ℚ where
  toFun u := u.a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cx : T2 →ₗ[ℚ] ℚ where
  toFun u := u.b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def c2 : T2 →ₗ[ℚ] ℚ where
  toFun u := u.c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev Ae := Enveloping ℚ T2

private def pairing (f g : T2 →ₗ[ℚ] ℚ) : Ae →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => f u * g v.unop
          map_add' := fun v₁ v₂ => by simp [map_add, mul_add]
          map_smul' := fun r v => by simp [map_smul, mul_left_comm] }
      map_add' := fun u₁ u₂ => by ext v; simp [map_add, add_mul]
      map_smul' := fun r u => by ext v; simp [map_smul, mul_assoc] }

private theorem pairing_tmul (f g : T2 →ₗ[ℚ] ℚ) (u v : T2) :
    pairing f g (u ⊗ₜ[ℚ] MulOpposite.op v) = f u * g v := rfl

private def pair11 : Ae →ₗ[ℚ] ℚ := pairing c1 c1
private def pair12 : Ae →ₗ[ℚ] ℚ := pairing c1 c2
private def pair1x : Ae →ₗ[ℚ] ℚ := pairing c1 cx
private def pairx1 : Ae →ₗ[ℚ] ℚ := pairing cx c1
private def pairx2 : Ae →ₗ[ℚ] ℚ := pairing cx c2
private def pair22 : Ae →ₗ[ℚ] ℚ := pairing c2 c2

private def p1 : Ae := e1 ⊗ₜ[ℚ] MulOpposite.op e2
private def p0 : Ae := e1 ⊗ₜ[ℚ] MulOpposite.op e1 + e2 ⊗ₜ[ℚ] MulOpposite.op e2
private def q0 : Ae := e1 ⊗ₜ[ℚ] MulOpposite.op e2 + e2 ⊗ₜ[ℚ] MulOpposite.op e1
private def delta : Ae := e1 ⊗ₜ[ℚ] MulOpposite.op x0 - x0 ⊗ₜ[ℚ] MulOpposite.op e2

private def toBim {k A : Type} [Field k] [Ring A] [Algebra k A] (x : A) : BimoduleSelf k A := x
private def ofBim {k A : Type} [Field k] [Ring A] [Algebra k A] (x : BimoduleSelf k A) : A := x

private theorem bimoduleSelf_smul_tmul {k A : Type} [Field k] [Ring A] [Algebra k A]
    (a b x : A) :
    (a ⊗ₜ[k] MulOpposite.op b) • toBim (k := k) x = toBim (k := k) (a * x * b) := by
  change (BimoduleSelf.envelopingActionAlgHom k A (a ⊗ₜ[k] MulOpposite.op b)) x = a * x * b
  simp [BimoduleSelf.envelopingActionAlgHom, BimoduleSelf.rightMulAlgHom, mul_assoc]

private theorem envelopingMul_tmul (u v : T2) :
    ofBim (envelopingMul ℚ T2 (u ⊗ₜ[ℚ] MulOpposite.op v)) = u * v := by
  change ofBim ((u ⊗ₜ[ℚ] MulOpposite.op v) • toBim (k := ℚ) (1 : T2)) = u * v
  rw [bimoduleSelf_smul_tmul, mul_one]
  rfl

private theorem mul_p0_q0_one : p0 + q0 = (1 : Ae) := by
  have h1 : (1 : Ae) = (1 : T2) ⊗ₜ[ℚ] MulOpposite.op (1 : T2) := rfl
  rw [h1, ← e1_add_e2]
  simp only [p0, q0, TensorProduct.add_tmul, MulOpposite.op_add, TensorProduct.tmul_add]
  abel

private theorem q0_mul_q0 : q0 * q0 = q0 := by
  have h1 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
  have h2 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
  have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
  have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e1, e2]
  simp only [q0, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    h1, h2, h12, h21, TensorProduct.zero_tmul, add_zero, zero_add]

private theorem p0_mul_p0 : p0 * p0 = p0 := by
  have h1 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
  have h2 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
  have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
  have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e1, e2]
  simp only [p0, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    h1, h2, h12, h21, TensorProduct.zero_tmul, add_zero, zero_add]

private theorem p1_mul_delta : p1 * delta = delta := by
  have h1 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
  have h1x : e1 * x0 = x0 := by apply T2.ext <;> simp [e1, x0]
  have hx2 : x0 * e2 = x0 := by apply T2.ext <;> simp [x0, e2]
  have h2 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
  simp only [p1, delta, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    h1, h1x, hx2, h2]

private theorem mul_p1_eq (w : Ae) : w * p1 = pair12 w • p1 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
    have hu : u * e1 = u.a • e1 := by apply T2.ext <;> simp [e1]
    have hv : e2 * v = v.c • e2 := by apply T2.ext <;> simp [e2]
    change (u ⊗ₜ[ℚ] MulOpposite.op v) * (e1 ⊗ₜ[ℚ] MulOpposite.op e2) =
      pair12 (u ⊗ₜ[ℚ] MulOpposite.op v) • (e1 ⊗ₜ[ℚ] MulOpposite.op e2)
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, hu, hv, MulOpposite.op_smul]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, mul_comm v.c u.a,
      pair12, pairing_tmul]
    rfl
  | add w₁ w₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂, add_smul]

private theorem mul_delta_eq (w : Ae) : w * delta = pair12 w • delta := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
    have hu1 : u * e1 = u.a • e1 := by apply T2.ext <;> simp [e1]
    have hux : u * x0 = u.a • x0 := by apply T2.ext <;> simp [x0]
    have hvx : x0 * v = v.c • x0 := by apply T2.ext <;> simp [x0]
    have hv2 : e2 * v = v.c • e2 := by apply T2.ext <;> simp [e2]
    change (u ⊗ₜ[ℚ] MulOpposite.op v) * delta = pair12 (u ⊗ₜ[ℚ] MulOpposite.op v) • delta
    simp only [delta, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      hu1, hux, hvx, hv2, MulOpposite.op_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      smul_smul, mul_comm v.c u.a, pair12, pairing_tmul, c1, c2, smul_sub]
    rfl
  | add w₁ w₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂, add_smul]

private theorem mul_q0_ker (w : Ae) : envelopingMul ℚ T2 (w * q0) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
    have h12 : u * e1 * (e2 * v) = 0 := by apply T2.ext <;> simp [e1, e2]
    have h21 : u * e2 * (e1 * v) = 0 := by apply T2.ext <;> simp [e1, e2]
    change envelopingMul ℚ T2
      ((u ⊗ₜ[ℚ] MulOpposite.op v) * (e1 ⊗ₜ[ℚ] MulOpposite.op e2 + e2 ⊗ₜ[ℚ] MulOpposite.op e1)) = 0
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, map_add]
    change toBim (k := ℚ) (ofBim (envelopingMul ℚ T2 ((u * e1) ⊗ₜ[ℚ] MulOpposite.op (e2 * v))) +
      ofBim (envelopingMul ℚ T2 ((u * e2) ⊗ₜ[ℚ] MulOpposite.op (e1 * v)))) = 0
    rw [envelopingMul_tmul, envelopingMul_tmul, h12, h21, add_zero]
    rfl
  | add w₁ w₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]

private theorem envelopingMul_coords (w : Ae) :
    ofBim (envelopingMul ℚ T2 w) =
      ⟨pair11 w, pair1x w + pairx2 w, pair22 w⟩ := by
  induction w using TensorProduct.induction_on with
  | zero =>
    have hz : ofBim (envelopingMul ℚ T2 0) = 0 := by simp [ofBim]; rfl
    rw [hz]
    simp [map_zero]
    rfl
  | tmul u v =>
    rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
    rw [envelopingMul_tmul]
    simp [pair11, pair1x, pairx2, pair22, pairing_tmul, c1, cx, c2, t2_mul]
  | add w₁ w₂ ih₁ ih₂ =>
    have ha : ofBim (envelopingMul ℚ T2 (w₁ + w₂)) =
        ofBim (envelopingMul ℚ T2 w₁) + ofBim (envelopingMul ℚ T2 w₂) := by
      rw [map_add]; rfl
    rw [ha, ih₁, ih₂, t2_add]
    simp only [map_add]
    apply T2.ext <;> ring

private theorem mul_p0_expand (w : Ae) :
    w * p0 =
      pair11 w • (e1 ⊗ₜ[ℚ] MulOpposite.op e1) +
      pair1x w • (e1 ⊗ₜ[ℚ] MulOpposite.op x0) +
      pairx2 w • (x0 ⊗ₜ[ℚ] MulOpposite.op e2) +
      pair22 w • (e2 ⊗ₜ[ℚ] MulOpposite.op e2) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
    have hu1 : u * e1 = u.a • e1 := by apply T2.ext <;> simp [e1]
    have hv1 : e1 * v = v.a • e1 + v.b • x0 := by apply T2.ext <;> simp [e1, x0]
    have hu2 : u * e2 = u.b • x0 + u.c • e2 := by apply T2.ext <;> simp [x0, e2]
    have hv2 : e2 * v = v.c • e2 := by apply T2.ext <;> simp [e2]
    change (u ⊗ₜ[ℚ] MulOpposite.op v) *
      (e1 ⊗ₜ[ℚ] MulOpposite.op e1 + e2 ⊗ₜ[ℚ] MulOpposite.op e2) = _
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, hu1, hv1, hu2, hv2]
    simp only [MulOpposite.op_add, MulOpposite.op_smul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add,
      smul_smul, mul_comm v.a u.a, mul_comm v.b u.a, mul_comm v.c u.b, mul_comm v.c u.c,
      pair11, pair1x, pairx2, pair22, pairing_tmul, c1, cx, c2]
    abel
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [add_mul, ih₁, ih₂, map_add, add_smul]
    abel

private theorem mul_p0_of_ker {w : Ae} (hw : envelopingMul ℚ T2 w = 0) :
    w * p0 = pair1x w • delta := by
  have hc : ofBim (envelopingMul ℚ T2 w) = 0 := hw
  rw [envelopingMul_coords] at hc
  have h11 : pair11 w = 0 := congrArg T2.a hc
  have h1x2 : pair1x w + pairx2 w = 0 := congrArg T2.b hc
  have h22 : pair22 w = 0 := congrArg T2.c hc
  have hx2 : pairx2 w = -pair1x w := eq_neg_of_add_eq_zero_right h1x2
  rw [mul_p0_expand, h11, h22, hx2, zero_smul, zero_smul, zero_add, add_zero,
    delta, smul_sub, sub_eq_add_neg, ← neg_smul]

private theorem pair1x_delta : pair1x delta = 1 := by
  simp only [delta, map_sub, pair1x, pairing_tmul, c1, cx, e1, x0, e2]
  norm_num

private theorem pair12_p1 : pair12 p1 = 1 := by
  simp only [p1, pair12, pairing_tmul, c1, c2, e1, e2]
  norm_num

private theorem pair1x_mul_of_ker (r : Ae) {w : Ae} (hw : envelopingMul ℚ T2 w = 0) :
    pair1x (r * w) = pair1x w * pair12 r := by
  have hrw : envelopingMul ℚ T2 (r * w) = 0 := by
    change envelopingMul ℚ T2 (r • w) = 0
    rw [map_smul, hw, smul_zero]
  have h1 : pair1x (r * w) • delta = (pair1x w * pair12 r) • delta := by
    calc
      pair1x (r * w) • delta = (r * w) * p0 := (mul_p0_of_ker hrw).symm
      _ = r * (w * p0) := mul_assoc _ _ _
      _ = r * (pair1x w • delta) := by rw [mul_p0_of_ker hw]
      _ = pair1x w • (r * delta) := mul_smul_comm _ _ _
      _ = pair1x w • (pair12 r • delta) := by rw [mul_delta_eq]
      _ = (pair1x w * pair12 r) • delta := smul_smul _ _ _
  have h2 := congrArg pair1x h1
  simpa [map_smul, pair1x_delta] using h2

private theorem quasiFree_T2 : QuasiFree ℚ T2 := by
  let Ω := LinearMap.ker (envelopingMul ℚ T2)
  let i : Ω →ₗ[Ae] (Ae × Ae) :=
    { toFun := fun w => (pair1x w.1 • p1, w.1 * q0)
      map_add' := fun w₁ w₂ => by
        ext <;> simp [map_add, add_smul, add_mul]
      map_smul' := fun r w => by
        have hw : envelopingMul ℚ T2 w.1 = 0 := w.2
        apply Prod.ext
        · change pair1x (r * w.1) • p1 = r * (pair1x w.1 • p1)
          rw [pair1x_mul_of_ker r hw, mul_smul_comm, mul_p1_eq, smul_smul, mul_comm]
        · change (r * w.1) * q0 = r * (w.1 * q0)
          exact mul_assoc _ _ _ }
  let s : (Ae × Ae) →ₗ[Ae] Ω :=
    { toFun := fun uv =>
        ⟨uv.1 * delta + uv.2 * q0, by
          change envelopingMul ℚ T2 (uv.1 * delta + uv.2 * q0) = 0
          rw [map_add, mul_q0_ker, add_zero]
          have hd : envelopingMul ℚ T2 delta = 0 := by
            simp only [delta, map_sub]
            change toBim (k := ℚ) (ofBim (envelopingMul ℚ T2 (e1 ⊗ₜ[ℚ] MulOpposite.op x0)) -
              ofBim (envelopingMul ℚ T2 (x0 ⊗ₜ[ℚ] MulOpposite.op e2))) = 0
            rw [envelopingMul_tmul, envelopingMul_tmul]
            have : e1 * x0 - x0 * e2 = 0 := by apply T2.ext <;> simp [e1, x0, e2]
            exact congrArg (toBim (k := ℚ)) this
          change envelopingMul ℚ T2 (uv.1 • delta) = 0
          rw [map_smul, hd, smul_zero]⟩
      map_add' := fun u v => by ext1; simp [add_mul]; abel
      map_smul' := fun r uv => by
        ext1
        change (r * uv.1) * delta + (r * uv.2) * q0 = r * (uv.1 * delta + uv.2 * q0)
        simp [mul_add, mul_assoc] }
  have hsi : s.comp i = LinearMap.id := by
    ext w
    change (pair1x w.1 • p1) * delta + (w.1 * q0) * q0 = w.1
    rw [smul_mul_assoc, p1_mul_delta, mul_assoc, q0_mul_q0, ← mul_p0_of_ker w.2,
      ← mul_add, mul_p0_q0_one, mul_one]
  exact Module.Projective.of_split i s hsi

private def z0 : Ae := x0 ⊗ₜ[ℚ] MulOpposite.op e1 + e2 ⊗ₜ[ℚ] MulOpposite.op x0

private theorem z0_comm (a : T2) :
    (a ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = ((1 : T2) ⊗ₜ[ℚ] MulOpposite.op a) * z0 := by
  have ha1 : a * x0 = a.a • x0 := by apply T2.ext <;> simp [x0]
  have ha2 : a * e2 = a.b • x0 + a.c • e2 := by apply T2.ext <;> simp [x0, e2]
  have h1a : e1 * a = a.a • e1 + a.b • x0 := by apply T2.ext <;> simp [e1, x0]
  have hxa : x0 * a = a.c • x0 := by apply T2.ext <;> simp [x0]
  simp only [z0, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← MulOpposite.op_mul, ha1, ha2, h1a, hxa]
  simp only [MulOpposite.op_add, MulOpposite.op_smul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  abel

private theorem ext0_nontrivial :
    ¬ Subsingleton
      (Ext.{0} (ModuleCat.of Ae (BimoduleSelf ℚ T2)) (ModuleCat.of Ae Ae) 0) := by
  intro hsub
  let f₀_lin : BimoduleSelf ℚ T2 →ₗ[Ae] Ae :=
    { toFun := fun y => (ofBim y ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0
      map_add' := fun y₁ y₂ => by
        change ((ofBim y₁ + ofBim y₂) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = _
        rw [TensorProduct.add_tmul, add_mul]
      map_smul' := fun r y => by
        induction r using TensorProduct.induction_on with
        | zero =>
          have h0y : (0 : T2 ⊗[ℚ] T2ᵐᵒᵖ) • y = 0 := by
            rw [← sub_self (1 : Ae), sub_smul, one_smul, sub_self]
          change (ofBim ((0 : T2 ⊗[ℚ] T2ᵐᵒᵖ) • y) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 =
            (0 : T2 ⊗[ℚ] T2ᵐᵒᵖ) * ((ofBim y ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0)
          rw [h0y, zero_mul]
          change ((0 : T2) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = 0
          simp
        | tmul u v =>
          rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
          change (ofBim ((u ⊗ₜ[ℚ] MulOpposite.op v) • y) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 =
            (u ⊗ₜ[ℚ] MulOpposite.op v) * ((ofBim y ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0)
          have hy : (u ⊗ₜ[ℚ] MulOpposite.op v) • y = toBim (k := ℚ) (u * ofBim y * v) :=
            bimoduleSelf_smul_tmul u v (ofBim y)
          rw [hy]
          change ((u * ofBim y * v) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = _
          calc
            ((u * ofBim y * v) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0
                = ((u * ofBim y) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * ((v ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0) := by
                  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            _ = ((u * ofBim y) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * (((1 : T2) ⊗ₜ[ℚ] MulOpposite.op v) * z0) := by
                  rw [z0_comm]
            _ = ((u ⊗ₜ[ℚ] MulOpposite.op v) * (ofBim y ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ))) * z0 := by
                  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
                    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]
            _ = (u ⊗ₜ[ℚ] MulOpposite.op v) * ((ofBim y ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0) := mul_assoc _ _ _
        | add r₁ r₂ ih₁ ih₂ =>
          change (ofBim ((r₁ + r₂) • y) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = _
          rw [add_smul]
          change ((ofBim (r₁ • y) + ofBim (r₂ • y)) ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * z0 = _
          rw [TensorProduct.add_tmul, add_mul, ih₁, ih₂]
          exact (add_smul r₁ r₂ _).symm }
  let f₀ : ModuleCat.of Ae (BimoduleSelf ℚ T2) ⟶ ModuleCat.of Ae Ae := ModuleCat.ofHom f₀_lin
  have hzero : Ext.mk₀ f₀ = 0 := Subsingleton.elim _ _
  have hf₀ : f₀ = 0 := (Ext.mk₀_eq_zero_iff f₀).mp hzero
  have hval : f₀_lin (toBim (k := ℚ) (1 : T2)) = 0 := ConcreteCategory.congr_hom hf₀ _
  have h1 : f₀_lin (toBim (k := ℚ) (1 : T2)) = z0 := one_mul z0
  rw [h1] at hval
  have hp := congrArg pairx1 hval
  have hp1 : pairx1 z0 = 1 := by
    simp [z0, pairx1, pairing_tmul, cx, c1, x0, e1, e2]
  rw [hp1, map_zero] at hp
  norm_num at hp

private theorem ext1_nontrivial :
    ¬ Subsingleton
      (Ext.{0} (ModuleCat.of Ae (BimoduleSelf ℚ T2)) (ModuleCat.of Ae Ae) 1) := by
  intro hsub
  let P1 : Submodule Ae Ae := LinearMap.range (LinearMap.mulRight Ae p1)
  let P0 : Submodule Ae Ae := LinearMap.range (LinearMap.mulRight Ae p0)
  let d_lin : P1 →ₗ[Ae] P0 :=
    { toFun := fun u => ⟨u.1 * delta, by
        rcases u with ⟨_, ⟨w, rfl⟩⟩
        refine ⟨w * p1 * delta, ?_⟩
        change (w * p1 * delta) * p0 = (LinearMap.mulRight Ae p1) w * delta
        have hdp0 : delta * p0 = delta := by
          have h11 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
          have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
          have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e2, e1]
          have h22 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
          have h1 : x0 * e1 = 0 := by apply T2.ext <;> simp [x0, e1]
          have h2 : e2 * x0 = 0 := by apply T2.ext <;> simp [e2, x0]
          have h1x : e1 * x0 = x0 := by apply T2.ext <;> simp [e1, x0]
          have hx2 : x0 * e2 = x0 := by apply T2.ext <;> simp [x0, e2]
          simp only [delta, p0, sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
            ← MulOpposite.op_mul, h11, h12, h22, h1, h2, h1x, hx2,
            TensorProduct.zero_tmul, sub_zero, zero_sub]
          abel
        rw [mul_assoc (w * p1) delta p0, hdp0]
        rfl⟩
      map_add' := fun u₁ u₂ => by ext1; simp [add_mul]
      map_smul' := fun r u => by ext1; simp [mul_assoc] }
  let d_hom : ModuleCat.of Ae P1 ⟶ ModuleCat.of Ae P0 :=
    ModuleCat.ofHom
      { toFun := d_lin
        map_add' := fun u₁ u₂ => d_lin.map_add u₁ u₂
        map_smul' := fun r u => d_lin.map_smul r u }
  let mu_hom : ModuleCat.of Ae P0 ⟶ ModuleCat.of Ae (BimoduleSelf ℚ T2) :=
    ModuleCat.ofHom
      { toFun := fun u => envelopingMul ℚ T2 u.1
        map_add' := fun u₁ u₂ => map_add (envelopingMul ℚ T2) u₁.1 u₂.1
        map_smul' := fun r u => map_smul (envelopingMul ℚ T2) r u.1 }
  have h_zero : d_hom ≫ mu_hom = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨_, ⟨w, rfl⟩⟩
    change envelopingMul ℚ T2 ((w * p1) * delta) = 0
    rw [mul_assoc w p1 delta, p1_mul_delta]
    change envelopingMul ℚ T2 (w • delta) = 0
    rw [map_smul]
    have hd : envelopingMul ℚ T2 delta = 0 := by
      simp only [delta, map_sub]
      change toBim (k := ℚ) (ofBim (envelopingMul ℚ T2 (e1 ⊗ₜ[ℚ] MulOpposite.op x0)) -
        ofBim (envelopingMul ℚ T2 (x0 ⊗ₜ[ℚ] MulOpposite.op e2))) = 0
      rw [envelopingMul_tmul, envelopingMul_tmul]
      have : e1 * x0 - x0 * e2 = 0 := by apply T2.ext <;> simp [e1, x0, e2]
      exact congrArg (toBim (k := ℚ)) this
    rw [hd, smul_zero]
  let S : ShortComplex (ModuleCat Ae) :=
    ShortComplex.mk d_hom mu_hom h_zero
  have hS : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro ⟨w, hw⟩ hmu
      rcases hw with ⟨u, rfl⟩
      have hker : envelopingMul ℚ T2 (u * p0) = 0 := hmu
      have hu : (u * p0) * p0 = pair1x (u * p0) • delta := mul_p0_of_ker hker
      rw [mul_assoc, p0_mul_p0] at hu
      refine ⟨⟨pair1x (u * p0) • p1, ⟨pair1x (u * p0) • 1, by simp⟩⟩, ?_⟩
      ext1
      change (pair1x (u * p0) • p1) * delta = u * p0
      rw [smul_mul_assoc, p1_mul_delta, ← hu]
    · rw [ModuleCat.mono_iff_injective]
      intro ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩ h
      have h1 : (u₁ * p1) * delta = (u₂ * p1) * delta := congrArg Subtype.val h
      rw [mul_p1_eq u₁, mul_p1_eq u₂, smul_mul_assoc, smul_mul_assoc,
        p1_mul_delta] at h1
      have h2 := congrArg pair1x h1
      simp only [map_smul, pair1x_delta, smul_eq_mul, mul_one] at h2
      ext1
      change u₁ * p1 = u₂ * p1
      rw [mul_p1_eq u₁, mul_p1_eq u₂, h2]
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      let y' : T2 := ofBim (k := ℚ) (A := T2) y
      let u : Ae := (y'.a • e1) ⊗ₜ[ℚ] MulOpposite.op e1 +
        (y'.b • e1) ⊗ₜ[ℚ] MulOpposite.op x0 +
        (y'.c • e2) ⊗ₜ[ℚ] MulOpposite.op e2
      have hu : u * p0 = u := by
        have h11 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
        have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
        have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e2, e1]
        have h22 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
        have h1x : e1 * x0 = x0 := by apply T2.ext <;> simp [e1, x0]
        have h2x : e2 * x0 = 0 := by apply T2.ext <;> simp [e2, x0]
        simp only [u, p0, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          ← MulOpposite.op_mul, smul_mul_assoc, h11, h12, h21, h22, h1x, h2x,
          TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
      refine ⟨⟨u, ⟨u, hu⟩⟩, ?_⟩
      change toBim (k := ℚ) (ofBim (envelopingMul ℚ T2 u)) = y
      have hmul : ofBim (envelopingMul ℚ T2 u) = y' := by
        simp only [u, map_add]
        change ofBim (envelopingMul ℚ T2 ((y'.a • e1) ⊗ₜ[ℚ] MulOpposite.op e1)) +
          ofBim (envelopingMul ℚ T2 ((y'.b • e1) ⊗ₜ[ℚ] MulOpposite.op x0)) +
          ofBim (envelopingMul ℚ T2 ((y'.c • e2) ⊗ₜ[ℚ] MulOpposite.op e2)) = y'
        rw [envelopingMul_tmul, envelopingMul_tmul, envelopingMul_tmul]
        apply T2.ext <;> simp [e1, x0, e2]
      exact hmul
  have hdp0 : delta * p0 = delta := by
    have h11 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
    have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
    have h22 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
    have h1 : x0 * e1 = 0 := by apply T2.ext <;> simp [x0, e1]
    have h2 : e2 * x0 = 0 := by apply T2.ext <;> simp [e2, x0]
    have h1x : e1 * x0 = x0 := by apply T2.ext <;> simp [e1, x0]
    have hx2 : x0 * e2 = x0 := by apply T2.ext <;> simp [x0, e2]
    simp only [delta, p0, sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      ← MulOpposite.op_mul, h11, h12, h22, h1, h2, h1x, hx2,
      TensorProduct.zero_tmul, sub_zero, zero_sub]
    abel
  let ι : S.X₁ ⟶ ModuleCat.of Ae Ae := ModuleCat.ofHom P1.subtype
  have hzero : (hS.extClass.comp (Ext.mk₀ ι) rfl :
      Ext.{0} (ModuleCat.of Ae (BimoduleSelf ℚ T2)) (ModuleCat.of Ae Ae) 1) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of Ae Ae) (Ext.mk₀ ι) rfl hzero
  obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective S.X₂ (ModuleCat.of Ae Ae)).surjective x₂
  rw [Ext.mk₀_comp_mk₀] at hx₂
  have hfh : S.f ≫ h = ι := (Ext.mk₀_bijective S.X₁ (ModuleCat.of Ae Ae)).injective hx₂
  have hp1_mem : p1 ∈ P1 := ⟨1, one_mul p1⟩
  have hval := ConcreteCategory.congr_hom hfh ⟨p1, hp1_mem⟩
  have hdelta_mem : delta ∈ P0 := ⟨delta, hdp0⟩
  have hleft : (S.f ≫ h) ⟨p1, hp1_mem⟩ = (ConcreteCategory.hom h) ⟨delta, hdelta_mem⟩ := by
    change (ConcreteCategory.hom h) (d_lin ⟨p1, hp1_mem⟩) = _
    congr 1; ext1; exact p1_mul_delta
  have hright : ι ⟨p1, hp1_mem⟩ = p1 := rfl
  rw [hleft, hright] at hval
  have he1_mem : e1 ⊗ₜ[ℚ] MulOpposite.op e1 ∈ P0 := ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, by
    have h11 : e1 * e1 = e1 := by apply T2.ext <;> simp [e1]
    have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
    have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e2, e1]
    simp [p0, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, h11, h12, h21]⟩
  have he2_mem : e2 ⊗ₜ[ℚ] MulOpposite.op e2 ∈ P0 := ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, by
    have h22 : e2 * e2 = e2 := by apply T2.ext <;> simp [e2]
    have h12 : e1 * e2 = 0 := by apply T2.ext <;> simp [e1, e2]
    have h21 : e2 * e1 = 0 := by apply T2.ext <;> simp [e2, e1]
    simp [p0, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, h22, h12, h21]⟩
  have hdecomp : (⟨delta, hdelta_mem⟩ : P0) =
      ((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) • ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩ -
      (x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) • ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩ := by
    ext1
    change delta = ((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) * (e1 ⊗ₜ[ℚ] MulOpposite.op e1) -
      (x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * (e2 ⊗ₜ[ℚ] MulOpposite.op e2)
    have h1x : e1 * x0 = x0 := by apply T2.ext <;> simp [e1, x0]
    have hx2 : x0 * e2 = x0 := by apply T2.ext <;> simp [x0, e2]
    simp [delta, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, h1x, hx2]
  have hval' : ((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) •
        (ConcreteCategory.hom h) ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩ -
      (x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) •
        (ConcreteCategory.hom h) ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩ = p1 := by
    have hsub1 := map_sub (ConcreteCategory.hom h)
      (((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) • ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩)
      ((x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) • ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩)
    have hsm1 := map_smul (ConcreteCategory.hom h) ((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0)
      ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩
    have hsm2 := map_smul (ConcreteCategory.hom h) (x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ))
      ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩
    rw [← hsm1, ← hsm2, ← hsub1, ← hdecomp]
    exact hval
  have hz1 : pair12 (((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) •
      (ConcreteCategory.hom h) ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩) = 0 := by
    let w := (ConcreteCategory.hom h) ⟨e1 ⊗ₜ[ℚ] MulOpposite.op e1, he1_mem⟩
    change pair12 (((1 : T2) ⊗ₜ[ℚ] MulOpposite.op x0) * w) = 0
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, one_mul, pair12, pairing_tmul]
      have h0 : c2 (v * x0) = 0 := by simp [c2, x0]
      simp [h0]
    | add w₁ w₂ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]
  have hz2 : pair12 ((x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) •
      (ConcreteCategory.hom h) ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩) = 0 := by
    let w := (ConcreteCategory.hom h) ⟨e2 ⊗ₜ[ℚ] MulOpposite.op e2, he2_mem⟩
    change pair12 ((x0 ⊗ₜ[ℚ] (1 : T2ᵐᵒᵖ)) * w) = 0
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rcases MulOpposite.op_surjective v with ⟨v, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pair12, pairing_tmul]
      have h0 : c1 (x0 * u) = 0 := by simp [c1, x0]
      simp [h0]
    | add w₁ w₂ ih₁ ih₂ => simp [mul_add, map_add, ih₁, ih₂]
  have hc := congrArg pair12 hval'
  rw [map_sub, hz1, hz2, sub_zero, pair12_p1] at hc
  norm_num at hc

end

end OMA.Proof_mo_163140

open OMA.S_mo_163140 OMA.Proof_mo_163140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163140.main) := by
  intro h
  obtain ⟨d, hd⟩ := h ℚ T2 quasiFree_T2
  by_cases hd0 : d = 0
  · subst hd0
    exact ext1_nontrivial (hd 1 (by omega))
  · exact ext0_nontrivial (hd 0 (Ne.symm hd0))
