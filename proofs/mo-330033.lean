import OMAStatements.S_mo_330033

open OMA.S_mo_330033

section MO330033

/-! ### Part 1: Explicit algebras `B` (dim 7), `C` (dim 5), and `Alg = B × C` (dim 12) -/

private structure B where
  e1 : ℚ
  e2 : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  ab : ℚ
  c2 : ℚ

private lemma q290 {x y : B} (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2) (h3 : x.a = y.a)
    (h4 : x.b = y.b) (h5 : x.c = y.c) (h6 : x.ab = y.ab) (h7 : x.c2 = y.c2) : x = y := by
  cases x; cases y; congr

private instance : Zero B := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
private instance : One B := ⟨⟨1, 1, 0, 0, 0, 0, 0⟩⟩
private instance : Add B :=
  ⟨fun x y => ⟨x.e1 + y.e1, x.e2 + y.e2, x.a + y.a, x.b + y.b, x.c + y.c, x.ab + y.ab, x.c2 + y.c2⟩⟩
private instance : Neg B :=
  ⟨fun x => ⟨-x.e1, -x.e2, -x.a, -x.b, -x.c, -x.ab, -x.c2⟩⟩
private instance : Sub B :=
  ⟨fun x y => ⟨x.e1 - y.e1, x.e2 - y.e2, x.a - y.a, x.b - y.b, x.c - y.c, x.ab - y.ab, x.c2 - y.c2⟩⟩
private instance : SMul ℚ B :=
  ⟨fun q x => ⟨q * x.e1, q * x.e2, q * x.a, q * x.b, q * x.c, q * x.ab, q * x.c2⟩⟩
private instance : Mul B :=
  ⟨fun x y =>
    ⟨x.e1 * y.e1,
     x.e2 * y.e2,
     x.e1 * y.a + x.a * y.e2,
     x.e2 * y.b + x.b * y.e1,
     x.e2 * y.c + x.c * y.e2,
     x.e1 * y.ab + x.ab * y.e1 + x.a * y.b,
     x.e2 * y.c2 + x.c2 * y.e2 + x.b * y.a + x.c * y.c⟩⟩

@[local simp] private lemma q168 : (0 : B).e1 = 0 := rfl
@[local simp] private lemma q164 : (0 : B).e2 = 0 := rfl
@[local simp] private lemma q206 : (0 : B).a = 0 := rfl
@[local simp] private lemma q219 : (0 : B).b = 0 := rfl
@[local simp] private lemma q221 : (0 : B).c = 0 := rfl
@[local simp] private lemma q157 : (0 : B).ab = 0 := rfl
@[local simp] private lemma q174 : (0 : B).c2 = 0 := rfl
@[local simp] private lemma q203 : (1 : B).e1 = 1 := rfl
@[local simp] private lemma q208 : (1 : B).e2 = 1 := rfl
@[local simp] private lemma q254 : (1 : B).a = 0 := rfl
@[local simp] private lemma q258 : (1 : B).b = 0 := rfl
@[local simp] private lemma q248 : (1 : B).c = 0 := rfl
@[local simp] private lemma q185 : (1 : B).ab = 0 := rfl
@[local simp] private lemma q216 : (1 : B).c2 = 0 := rfl
@[local simp] private lemma q224 (x y : B) : (x + y).e1 = x.e1 + y.e1 := rfl
@[local simp] private lemma q195 (x y : B) : (x + y).e2 = x.e2 + y.e2 := rfl
@[local simp] private lemma q251 (x y : B) : (x + y).a = x.a + y.a := rfl
@[local simp] private lemma q228 (x y : B) : (x + y).b = x.b + y.b := rfl
@[local simp] private lemma q236 (x y : B) : (x + y).c = x.c + y.c := rfl
@[local simp] private lemma q178 (x y : B) : (x + y).ab = x.ab + y.ab := rfl
@[local simp] private lemma q202 (x y : B) : (x + y).c2 = x.c2 + y.c2 := rfl
@[local simp] private lemma q197 (x : B) : (-x).e1 = -x.e1 := rfl
@[local simp] private lemma q207 (x : B) : (-x).e2 = -x.e2 := rfl
@[local simp] private lemma q262 (x : B) : (-x).a = -x.a := rfl
@[local simp] private lemma q250 (x : B) : (-x).b = -x.b := rfl
@[local simp] private lemma q238 (x : B) : (-x).c = -x.c := rfl
@[local simp] private lemma q222 (x : B) : (-x).ab = -x.ab := rfl
@[local simp] private lemma q217 (x : B) : (-x).c2 = -x.c2 := rfl
@[local simp] private lemma q214 (x y : B) : (x - y).e1 = x.e1 - y.e1 := rfl
@[local simp] private lemma q212 (x y : B) : (x - y).e2 = x.e2 - y.e2 := rfl
@[local simp] private lemma q230 (x y : B) : (x - y).a = x.a - y.a := rfl
@[local simp] private lemma q231 (x y : B) : (x - y).b = x.b - y.b := rfl
@[local simp] private lemma q235 (x y : B) : (x - y).c = x.c - y.c := rfl
@[local simp] private lemma q209 (x y : B) : (x - y).ab = x.ab - y.ab := rfl
@[local simp] private lemma q199 (x y : B) : (x - y).c2 = x.c2 - y.c2 := rfl
@[local simp] private lemma q159 (q : ℚ) (x : B) : (q • x).e1 = q * x.e1 := rfl
@[local simp] private lemma q175 (q : ℚ) (x : B) : (q • x).e2 = q * x.e2 := rfl
@[local simp] private lemma q193 (q : ℚ) (x : B) : (q • x).a = q * x.a := rfl
@[local simp] private lemma q198 (q : ℚ) (x : B) : (q • x).b = q * x.b := rfl
@[local simp] private lemma q180 (q : ℚ) (x : B) : (q • x).c = q * x.c := rfl
@[local simp] private lemma q151 (q : ℚ) (x : B) : (q • x).ab = q * x.ab := rfl
@[local simp] private lemma q160 (q : ℚ) (x : B) : (q • x).c2 = q * x.c2 := rfl
@[local simp] private lemma q226 (x y : B) : (x * y).e1 = x.e1 * y.e1 := rfl
@[local simp] private lemma q179 (x y : B) : (x * y).e2 = x.e2 * y.e2 := rfl
@[local simp] private lemma q241 (x y : B) : (x * y).a = x.e1 * y.a + x.a * y.e2 := rfl
@[local simp] private lemma q264 (x y : B) : (x * y).b = x.e2 * y.b + x.b * y.e1 := rfl
@[local simp] private lemma q263 (x y : B) : (x * y).c = x.e2 * y.c + x.c * y.e2 := rfl
@[local simp] private lemma q177 (x y : B) : (x * y).ab = x.e1 * y.ab + x.ab * y.e1 + x.a * y.b := rfl
@[local simp] private lemma q191 (x y : B) : (x * y).c2 = x.e2 * y.c2 + x.c2 * y.e2 + x.b * y.a + x.c * y.c := rfl

private instance : Ring B where
  add_assoc x y z := by apply q290 <;> simp [add_assoc]
  zero_add x := by apply q290 <;> simp
  add_zero x := by apply q290 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q290 <;> simp
  add_comm x y := by apply q290 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q290 <;> simp [sub_eq_add_neg]
  left_distrib x y z := by apply q290 <;> simp <;> ring
  right_distrib x y z := by apply q290 <;> simp <;> ring
  zero_mul x := by apply q290 <;> simp
  mul_zero x := by apply q290 <;> simp
  mul_assoc x y z := by apply q290 <;> simp <;> ring
  one_mul x := by apply q290 <;> simp
  mul_one x := by apply q290 <;> simp

private instance : Algebra ℚ B where
  algebraMap :=
    { toFun := fun q => ⟨q, q, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply q290 <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply q290 <;> simp }
  commutes' r x := by apply q290 <;> simp <;> ring
  smul_def' r x := by apply q290 <;> simp

@[local simp] private lemma q73 (q : ℚ) : (algebraMap ℚ B q).e1 = q := rfl
@[local simp] private lemma q81 (q : ℚ) : (algebraMap ℚ B q).e2 = q := rfl
@[local simp] private lemma q123 (q : ℚ) : (algebraMap ℚ B q).a = 0 := rfl
@[local simp] private lemma q122 (q : ℚ) : (algebraMap ℚ B q).b = 0 := rfl
@[local simp] private lemma q127 (q : ℚ) : (algebraMap ℚ B q).c = 0 := rfl
@[local simp] private lemma q99 (q : ℚ) : (algebraMap ℚ B q).ab = 0 := rfl
@[local simp] private lemma q97 (q : ℚ) : (algebraMap ℚ B q).c2 = 0 := rfl

private def q172 : B ≃ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x.e1, x.e2, x.a, x.b, x.c, x.ab, x.c2]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
  left_inv x := by apply q290 <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

private instance : Module.Finite ℚ B :=
  Module.Finite.equiv q172.symm

private structure C where
  e3 : ℚ
  e4 : ℚ
  e5 : ℚ
  u : ℚ
  v : ℚ

private lemma q286 {x y : C} (h1 : x.e3 = y.e3) (h2 : x.e4 = y.e4) (h3 : x.e5 = y.e5)
    (h4 : x.u = y.u) (h5 : x.v = y.v) : x = y := by
  cases x; cases y; congr

private instance : Zero C := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance : One C := ⟨⟨1, 1, 1, 0, 0⟩⟩
private instance : Add C :=
  ⟨fun x y => ⟨x.e3 + y.e3, x.e4 + y.e4, x.e5 + y.e5, x.u + y.u, x.v + y.v⟩⟩
private instance : Neg C :=
  ⟨fun x => ⟨-x.e3, -x.e4, -x.e5, -x.u, -x.v⟩⟩
private instance : Sub C :=
  ⟨fun x y => ⟨x.e3 - y.e3, x.e4 - y.e4, x.e5 - y.e5, x.u - y.u, x.v - y.v⟩⟩
private instance : SMul ℚ C :=
  ⟨fun q x => ⟨q * x.e3, q * x.e4, q * x.e5, q * x.u, q * x.v⟩⟩
private instance : Mul C :=
  ⟨fun x y =>
    ⟨x.e3 * y.e3,
     x.e4 * y.e4,
     x.e5 * y.e5,
     x.e3 * y.u + x.u * y.e4,
     x.e4 * y.v + x.v * y.e5⟩⟩

@[local simp] private lemma q158 : (0 : C).e3 = 0 := rfl
@[local simp] private lemma q155 : (0 : C).e4 = 0 := rfl
@[local simp] private lemma q152 : (0 : C).e5 = 0 := rfl
@[local simp] private lemma q182 : (0 : C).u = 0 := rfl
@[local simp] private lemma q186 : (0 : C).v = 0 := rfl
@[local simp] private lemma q220 : (1 : C).e3 = 1 := rfl
@[local simp] private lemma q210 : (1 : C).e4 = 1 := rfl
@[local simp] private lemma q225 : (1 : C).e5 = 1 := rfl
@[local simp] private lemma q249 : (1 : C).u = 0 := rfl
@[local simp] private lemma q260 : (1 : C).v = 0 := rfl
@[local simp] private lemma q201 (x y : C) : (x + y).e3 = x.e3 + y.e3 := rfl
@[local simp] private lemma q205 (x y : C) : (x + y).e4 = x.e4 + y.e4 := rfl
@[local simp] private lemma q187 (x y : C) : (x + y).e5 = x.e5 + y.e5 := rfl
@[local simp] private lemma q240 (x y : C) : (x + y).u = x.u + y.u := rfl
@[local simp] private lemma q261 (x y : C) : (x + y).v = x.v + y.v := rfl
@[local simp] private lemma q184 (x : C) : (-x).e3 = -x.e3 := rfl
@[local simp] private lemma q194 (x : C) : (-x).e4 = -x.e4 := rfl
@[local simp] private lemma q196 (x : C) : (-x).e5 = -x.e5 := rfl
@[local simp] private lemma q255 (x : C) : (-x).u = -x.u := rfl
@[local simp] private lemma q256 (x : C) : (-x).v = -x.v := rfl
@[local simp] private lemma q176 (x y : C) : (x - y).e3 = x.e3 - y.e3 := rfl
@[local simp] private lemma q204 (x y : C) : (x - y).e4 = x.e4 - y.e4 := rfl
@[local simp] private lemma q213 (x y : C) : (x - y).e5 = x.e5 - y.e5 := rfl
@[local simp] private lemma q266 (x y : C) : (x - y).u = x.u - y.u := rfl
@[local simp] private lemma q267 (x y : C) : (x - y).v = x.v - y.v := rfl
@[local simp] private lemma q171 (q : ℚ) (x : C) : (q • x).e3 = q * x.e3 := rfl
@[local simp] private lemma q165 (q : ℚ) (x : C) : (q • x).e4 = q * x.e4 := rfl
@[local simp] private lemma q166 (q : ℚ) (x : C) : (q • x).e5 = q * x.e5 := rfl
@[local simp] private lemma q192 (q : ℚ) (x : C) : (q • x).u = q * x.u := rfl
@[local simp] private lemma q181 (q : ℚ) (x : C) : (q • x).v = q * x.v := rfl
@[local simp] private lemma q218 (x y : C) : (x * y).e3 = x.e3 * y.e3 := rfl
@[local simp] private lemma q183 (x y : C) : (x * y).e4 = x.e4 * y.e4 := rfl
@[local simp] private lemma q215 (x y : C) : (x * y).e5 = x.e5 * y.e5 := rfl
@[local simp] private lemma q243 (x y : C) : (x * y).u = x.e3 * y.u + x.u * y.e4 := rfl
@[local simp] private lemma q257 (x y : C) : (x * y).v = x.e4 * y.v + x.v * y.e5 := rfl

private instance : Ring C where
  add_assoc x y z := by apply q286 <;> simp [add_assoc]
  zero_add x := by apply q286 <;> simp
  add_zero x := by apply q286 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q286 <;> simp
  add_comm x y := by apply q286 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q286 <;> simp [sub_eq_add_neg]
  left_distrib x y z := by apply q286 <;> simp <;> ring
  right_distrib x y z := by apply q286 <;> simp <;> ring
  zero_mul x := by apply q286 <;> simp
  mul_zero x := by apply q286 <;> simp
  mul_assoc x y z := by apply q286 <;> simp <;> ring
  one_mul x := by apply q286 <;> simp
  mul_one x := by apply q286 <;> simp

private instance : Algebra ℚ C where
  algebraMap :=
    { toFun := fun q => ⟨q, q, q, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply q286 <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply q286 <;> simp }
  commutes' r x := by apply q286 <;> simp <;> ring
  smul_def' r x := by apply q286 <;> simp

@[local simp] private lemma q67 (q : ℚ) : (algebraMap ℚ C q).e3 = q := rfl
@[local simp] private lemma q85 (q : ℚ) : (algebraMap ℚ C q).e4 = q := rfl
@[local simp] private lemma q79 (q : ℚ) : (algebraMap ℚ C q).e5 = q := rfl
@[local simp] private lemma q111 (q : ℚ) : (algebraMap ℚ C q).u = 0 := rfl
@[local simp] private lemma q149 (q : ℚ) : (algebraMap ℚ C q).v = 0 := rfl

private def q167 : C ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun x := ![x.e3, x.e4, x.e5, x.u, x.v]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv x := by apply q286 <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

private instance : Module.Finite ℚ C :=
  Module.Finite.equiv q167.symm

private abbrev Alg : Type := B × C

private lemma q227 {x y : Alg} (h1 : x.1.e1 = y.1.e1) (h2 : x.1.e2 = y.1.e2)
    (h3 : x.1.a = y.1.a) (h4 : x.1.b = y.1.b) (h5 : x.1.c = y.1.c) (h6 : x.1.ab = y.1.ab)
    (h7 : x.1.c2 = y.1.c2) (h8 : x.2.e3 = y.2.e3) (h9 : x.2.e4 = y.2.e4)
    (h10 : x.2.e5 = y.2.e5) (h11 : x.2.u = y.2.u) (h12 : x.2.v = y.2.v) : x = y :=
  Prod.ext (q290 h1 h2 h3 h4 h5 h6 h7) (q286 h8 h9 h10 h11 h12)

private def q294 (x : B) : B := ⟨x.e1, x.e2, x.b, x.a, x.c, x.ab, x.c2⟩
private def q295 (x : C) : C := ⟨x.e5, x.e4, x.e3, x.v, x.u⟩

private def q142 : Algᵐᵒᵖ ≃+* Alg where
  toFun x := (q294 x.unop.1, q295 x.unop.2)
  invFun y := MulOpposite.op (q294 y.1, q295 y.2)
  left_inv x := by
    apply MulOpposite.unop_injective
    apply q227 <;> rfl
  right_inv y := by apply q227 <;> rfl
  map_mul' x y := by
    apply q227 <;> simp [q294, q295] <;> ring
  map_add' x y := by
    apply q227 <;> simp [q294, q295]

/-! ### Part 2: `ℕ`-grading on `Alg` -/

private def q229 : Submodule ℚ Alg where
  carrier := { x | x.1.a = 0 ∧ x.1.b = 0 ∧ x.1.c = 0 ∧ x.1.ab = 0 ∧ x.1.c2 = 0 ∧
    x.2.u = 0 ∧ x.2.v = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def q253 : Submodule ℚ Alg where
  carrier := { x | x.1.e1 = 0 ∧ x.1.e2 = 0 ∧ x.1.ab = 0 ∧ x.1.c2 = 0 ∧
    x.2.e3 = 0 ∧ x.2.e4 = 0 ∧ x.2.e5 = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def q242 : Submodule ℚ Alg where
  carrier := { x | x.1.e1 = 0 ∧ x.1.e2 = 0 ∧ x.1.a = 0 ∧ x.1.b = 0 ∧ x.1.c = 0 ∧
    x.2.e3 = 0 ∧ x.2.e4 = 0 ∧ x.2.e5 = 0 ∧ x.2.u = 0 ∧ x.2.v = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def q271 : ℕ → Submodule ℚ Alg
  | 0 => q229
  | 1 => q253
  | 2 => q242
  | _ + 3 => ⊥

private def q285 (x : Alg) : Alg := (⟨x.1.e1, x.1.e2, 0, 0, 0, 0, 0⟩, ⟨x.2.e3, x.2.e4, x.2.e5, 0, 0⟩)
private def q284 (x : Alg) : Alg := (⟨0, 0, x.1.a, x.1.b, x.1.c, 0, 0⟩, ⟨0, 0, 0, x.2.u, x.2.v⟩)
private def q282 (x : Alg) : Alg := (⟨0, 0, 0, 0, 0, x.1.ab, x.1.c2⟩, ⟨0, 0, 0, 0, 0⟩)

private lemma q154 (x : Alg) : q285 x ∈ q271 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma q162 (x : Alg) : q284 x ∈ q271 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma q170 (x : Alg) : q282 x ∈ q271 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma q189 (x : Alg) : q285 x + q284 x + q282 x = x := by
  apply q227 <;> simp [q285, q284, q282]

private abbrev q163 : DirectSum.Decomposition q271 where
  decompose' x :=
    DirectSum.of (fun i => q271 i) 0 ⟨q285 x, q154 x⟩ +
    DirectSum.of (fun i => q271 i) 1 ⟨q284 x, q162 x⟩ +
    DirectSum.of (fun i => q271 i) 2 ⟨q282 x, q170 x⟩
  left_inv x := by
    simp only [DirectSum.coeAddMonoidHom_of, map_add]
    exact q189 x
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨q285 0, q154 0⟩ : q271 0) = 0 := Subtype.ext (by apply q227 <;> rfl)
      have h1 : (⟨q284 0, q162 0⟩ : q271 1) = 0 := Subtype.ext (by apply q227 <;> rfl)
      have h2 : (⟨q282 0, q170 0⟩ : q271 2) = 0 := Subtype.ext (by apply q227 <;> rfl)
      simp [h0, h1, h2]
    | of i x =>
      rcases i with _ | _ | _ | i
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7⟩
        have hp0 : q285 x = x := by apply q227 <;> simp [q285, h1, h2, h3, h4, h5, h6, h7]
        have hp1 : q284 x = 0 := by apply q227 <;> simp [q284, h1, h2, h3, h6, h7]
        have hp2 : q282 x = 0 := by apply q227 <;> simp [q282, h4, h5]
        have h10 : (⟨q284 x, q162 x⟩ : q271 1) = 0 := Subtype.ext hp1
        have h20 : (⟨q282 x, q170 x⟩ : q271 2) = 0 := Subtype.ext hp2
        simp [h10, h20, hp0]
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7⟩
        have hp0 : q285 x = 0 := by apply q227 <;> simp [q285, h1, h2, h5, h6, h7]
        have hp1 : q284 x = x := by apply q227 <;> simp [q284, h1, h2, h3, h4, h5, h6, h7]
        have hp2 : q282 x = 0 := by apply q227 <;> simp [q282, h3, h4]
        have h00 : (⟨q285 x, q154 x⟩ : q271 0) = 0 := Subtype.ext hp0
        have h20 : (⟨q282 x, q170 x⟩ : q271 2) = 0 := Subtype.ext hp2
        simp [h00, h20, hp1]
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hp0 : q285 x = 0 := by apply q227 <;> simp [q285, h1, h2, h6, h7, h8]
        have hp1 : q284 x = 0 := by apply q227 <;> simp [q284, h3, h4, h5, h9, h10]
        have hp2 : q282 x = x := by apply q227 <;> simp [q282, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
        have h00 : (⟨q285 x, q154 x⟩ : q271 0) = 0 := Subtype.ext hp0
        have h10 : (⟨q284 x, q162 x⟩ : q271 1) = 0 := Subtype.ext hp1
        simp [h00, h10, hp2]
      · rcases x with ⟨x, hx⟩
        have hx0 : x = 0 := hx
        subst hx0
        have h0 : (⟨q285 0, q154 0⟩ : q271 0) = 0 := Subtype.ext (by apply q227 <;> rfl)
        have h1 : (⟨q284 0, q162 0⟩ : q271 1) = 0 := Subtype.ext (by apply q227 <;> rfl)
        have h2 : (⟨q282 0, q170 0⟩ : q271 2) = 0 := Subtype.ext (by apply q227 <;> rfl)
        have hbot : (⟨0, hx⟩ : q271 (i + 3)) = 0 := rfl
        simp [h0, h1, h2, hbot]
    | add d1 d2 ih1 ih2 =>
      have hadd : ∀ a b : Alg,
          (DirectSum.of (fun i => q271 i) 0 ⟨q285 (a + b), q154 (a + b)⟩ +
           DirectSum.of (fun i => q271 i) 1 ⟨q284 (a + b), q162 (a + b)⟩ +
           DirectSum.of (fun i => q271 i) 2 ⟨q282 (a + b), q170 (a + b)⟩) =
          (DirectSum.of (fun i => q271 i) 0 ⟨q285 a, q154 a⟩ +
           DirectSum.of (fun i => q271 i) 1 ⟨q284 a, q162 a⟩ +
           DirectSum.of (fun i => q271 i) 2 ⟨q282 a, q170 a⟩) +
          (DirectSum.of (fun i => q271 i) 0 ⟨q285 b, q154 b⟩ +
           DirectSum.of (fun i => q271 i) 1 ⟨q284 b, q162 b⟩ +
           DirectSum.of (fun i => q271 i) 2 ⟨q282 b, q170 b⟩) := by
        intro a b
        have hp0 : (⟨q285 (a + b), q154 (a + b)⟩ : q271 0) =
            ⟨q285 a, q154 a⟩ + ⟨q285 b, q154 b⟩ := by
          apply Subtype.ext; apply q227 <;> simp [q285]
        have hp1 : (⟨q284 (a + b), q162 (a + b)⟩ : q271 1) =
            ⟨q284 a, q162 a⟩ + ⟨q284 b, q162 b⟩ := by
          apply Subtype.ext; apply q227 <;> simp [q284]
        have hp2 : (⟨q282 (a + b), q170 (a + b)⟩ : q271 2) =
            ⟨q282 a, q170 a⟩ + ⟨q282 b, q170 b⟩ := by
          apply Subtype.ext; apply q227 <;> simp [q282]
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      rw [map_add]
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private instance : GradedAlgebra q271 where
  toDecomposition := q163
  one_mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mul_mem i j x y hx hy := by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h6, h7, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h5, h6, h7, g1, g2, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      change x * y = 0
      apply q227 <;> simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      change x * y = 0
      apply q227 <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      change x * y = 0
      apply q227 <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp

/-! ### Part 3: Quadratic quiver presentation `IsQuadraticQuiverAlg Alg q271` -/

private abbrev q211 : FinQuiver where
  V := Fin 5
  E := Fin 5
  src := ![0, 1, 1, 2, 3]
  tgt := ![1, 0, 1, 3, 4]

private abbrev FA : Type := FreeAlgebra ℚ (Fin 5 ⊕ Fin 5)

private def fv (i : Fin 5) : FA := FreeAlgebra.ι ℚ (Sum.inl i)
private def fe (i : Fin 5) : FA := FreeAlgebra.ι ℚ (Sum.inr i)

private def q223 : Set FA :=
  { fe 0 * fe 2, fe 2 * fe 1, fe 1 * fe 0 - fe 2 * fe 2, fe 3 * fe 4 }

private def q280 : TwoSidedIdeal FA :=
  TwoSidedIdeal.span (quiverRels q211 ∪ q223)

private def q272 : Fin 5 ⊕ Fin 5 → Alg
  | Sum.inl 0 => (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  | Sum.inl 1 => (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  | Sum.inl 2 => (0, ⟨1, 0, 0, 0, 0⟩)
  | Sum.inl 3 => (0, ⟨0, 1, 0, 0, 0⟩)
  | Sum.inl 4 => (0, ⟨0, 0, 1, 0, 0⟩)
  | Sum.inr 0 => (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  | Sum.inr 1 => (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  | Sum.inr 2 => (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  | Sum.inr 3 => (0, ⟨0, 0, 0, 1, 0⟩)
  | Sum.inr 4 => (0, ⟨0, 0, 0, 0, 1⟩)

private def q289 : FA →ₐ[ℚ] Alg :=
  FreeAlgebra.lift ℚ q272

private def q288 : Fin 12 → FA
  | 0 => fv 0
  | 1 => fv 1
  | 2 => fe 0
  | 3 => fe 1
  | 4 => fe 2
  | 5 => fe 0 * fe 1
  | 6 => fe 2 * fe 2
  | 7 => fv 2
  | 8 => fv 3
  | 9 => fv 4
  | 10 => fe 3
  | 11 => fe 4

private def q274 (x : Alg) : Fin 12 → ℚ
  | 0 => x.1.e1
  | 1 => x.1.e2
  | 2 => x.1.a
  | 3 => x.1.b
  | 4 => x.1.c
  | 5 => x.1.ab
  | 6 => x.1.c2
  | 7 => x.2.e3
  | 8 => x.2.e4
  | 9 => x.2.e5
  | 10 => x.2.u
  | 11 => x.2.v

private def q292 (i : Fin 12) : Alg := q289 (q288 i)

private def q296 : Fin 12 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 2
  | 11 => 3

private def q293 : Fin 12 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 3
  | 11 => 4

private lemma q173 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ, add_assoc]

private def q273 : Alg →ₗ[ℚ] FA where
  toFun x := ∑ i : Fin 12, q274 x i • q288 i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  map_smul' q x := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl

private lemma q46 (x : Alg) : q289 (q273 x) = x := by
  simp only [q273, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  simp only [q173, q274, q288, fv, fe, q289, map_mul, FreeAlgebra.lift_ι_apply,
    q272]
  apply q227 <;> simp

private lemma q27 (x : Alg) : x = ∑ i : Fin 12, q274 x i • q292 i := by
  have h := q46 x
  simp only [q273, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] at h
  exact h.symm

private lemma q26 (q : ℚ) {w : FA} (hw : w ∈ q280) : q • w ∈ q280 := by
  rw [Algebra.smul_def]
  exact q280.mul_mem_left _ _ hw

private lemma q32 {ι : Type*} (s : Finset ι) {f : ι → FA}
    (hf : ∀ i ∈ s, f i ∈ q280) : (∑ i ∈ s, f i) ∈ q280 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q280.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact q280.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma q98 (x : Fin 5) : fv x * fv x - fv x ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))

private lemma q83 {x y : Fin 5} (hxy : x ≠ y) : fv x * fv y ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inl ⟨x, y, hxy, rfl⟩)))

private lemma q126 : (∑ x : Fin 5, fv x) - 1 ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inl rfl))))

private lemma q147 (a : Fin 5) : fv (q211.src a) * fe a - fe a ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))

private lemma q130 (a : Fin 5) : fe a * fv (q211.tgt a) - fe a ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))

private lemma q277 : fe 0 * fe 2 ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [q223]))

private lemma q281 : fe 2 * fe 1 ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [q223]))

private lemma q153 : fe 1 * fe 0 - fe 2 * fe 2 ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [q223]))

private lemma q275 : fe 3 * fe 4 ∈ q280 :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [q223]))

private lemma q37 (i : Fin 12) : fv (q296 i) * q288 i - q288 i ∈ q280 := by
  fin_cases i
  · exact q98 0
  · exact q98 1
  · exact q147 0
  · exact q147 1
  · exact q147 2
  · change fv 0 * (fe 0 * fe 1) - fe 0 * fe 1 ∈ q280
    rw [← mul_assoc, ← sub_mul]
    exact q280.mul_mem_right _ (fe 1) (q147 0)
  · change fv 1 * (fe 2 * fe 2) - fe 2 * fe 2 ∈ q280
    rw [← mul_assoc, ← sub_mul]
    exact q280.mul_mem_right _ (fe 2) (q147 2)
  · exact q98 2
  · exact q98 3
  · exact q98 4
  · exact q147 3
  · exact q147 4

private lemma q42 (i : Fin 12) : q288 i * fv (q293 i) - q288 i ∈ q280 := by
  fin_cases i
  · exact q98 0
  · exact q98 1
  · exact q130 0
  · exact q130 1
  · exact q130 2
  · change fe 0 * fe 1 * fv 0 - fe 0 * fe 1 ∈ q280
    rw [mul_assoc, ← mul_sub]
    exact q280.mul_mem_left (fe 0) _ (q130 1)
  · change fe 2 * fe 2 * fv 1 - fe 2 * fe 2 ∈ q280
    rw [mul_assoc, ← mul_sub]
    exact q280.mul_mem_left (fe 2) _ (q130 2)
  · exact q98 2
  · exact q98 3
  · exact q98 4
  · exact q130 3
  · exact q130 4

private lemma q25 {i j : Fin 12} (hne : q293 i ≠ q296 j) :
    q288 i * q288 j ∈ q280 := by
  have h1 : (q288 i * fv (q293 i) - q288 i) * q288 j ∈ q280 :=
    q280.mul_mem_right _ _ (q42 i)
  have h2 : (q288 i * fv (q293 i)) * (fv (q296 j) * q288 j - q288 j) ∈ q280 :=
    q280.mul_mem_left _ _ (q37 j)
  have h3 : q288 i * (fv (q293 i) * fv (q296 j)) * q288 j ∈ q280 :=
    q280.mul_mem_right _ _ (q280.mul_mem_left _ _ (q83 hne))
  have hcomb : q288 i * q288 j =
      q288 i * (fv (q293 i) * fv (q296 j)) * q288 j -
      (q288 i * fv (q293 i)) * (fv (q296 j) * q288 j - q288 j) -
      (q288 i * fv (q293 i) - q288 i) * q288 j := by
    noncomm_ring
  rw [hcomb]
  exact q280.sub_mem (q280.sub_mem h3 h2) h1

private lemma q16 {i j : Fin 12} (h0 : q292 i * q292 j = 0)
    (hm : q288 i * q288 j ∈ q280) :
    q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
  rw [h0, map_zero, sub_zero]
  exact hm

private lemma q101 (i : Fin 12) : q273 (q292 i) = q288 i := by
  fin_cases i <;> simp [q273, q292, q288, q274, q173, fv, fe, q289, q272]

private lemma q4 {i j : Fin 12} (h : q292 i * q292 j = q292 j)
    (hi : q288 i = fv (q296 j)) :
    q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
  rw [h, q101 j, hi]
  exact q37 j

private lemma q6 {i j : Fin 12} (h : q292 i * q292 j = q292 i)
    (hj : q288 j = fv (q293 i)) :
    q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
  rw [h, q101 i, hj]
  exact q42 i

private lemma q244 : fe 0 * (fe 2 * fe 2) ∈ q280 := by
  rw [← mul_assoc]
  exact q280.mul_mem_right _ _ q277

private lemma q239 : fe 1 * (fe 0 * fe 1) ∈ q280 := by
  have h1 := q280.mul_mem_right _ (fe 1) q153
  have h2 := q280.mul_mem_left (fe 2) _ q281
  have heq : fe 1 * (fe 0 * fe 1) = (fe 1 * fe 0 - fe 2 * fe 2) * fe 1 + fe 2 * (fe 2 * fe 1) := by
    noncomm_ring
  rw [heq]
  exact q280.add_mem h1 h2

private lemma q269 : fe 2 * (fe 2 * fe 2) ∈ q280 := by
  have h1 := q280.mul_mem_left (fe 2) _ q153
  have h2 := q280.mul_mem_right _ (fe 0) q281
  have heq : fe 2 * (fe 2 * fe 2) = (fe 2 * fe 1) * fe 0 - fe 2 * (fe 1 * fe 0 - fe 2 * fe 2) := by
    noncomm_ring
  rw [heq]
  exact q280.sub_mem h2 h1

private lemma q265 : (fe 0 * fe 1) * fe 0 ∈ q280 := by
  have h1 := q280.mul_mem_left (fe 0) _ q153
  have heq : (fe 0 * fe 1) * fe 0 = fe 0 * (fe 1 * fe 0 - fe 2 * fe 2) + fe 0 * (fe 2 * fe 2) := by
    noncomm_ring
  rw [heq]
  exact q280.add_mem h1 q244

private lemma q245 : (fe 2 * fe 2) * fe 1 ∈ q280 := by
  rw [mul_assoc]
  exact q280.mul_mem_left _ _ q281

private lemma q232 : (fe 2 * fe 2) * fe 2 ∈ q280 := by
  rw [mul_assoc]
  exact q269

private lemma q188 : (fe 0 * fe 1) * (fe 0 * fe 1) ∈ q280 := by
  rw [← mul_assoc]
  exact q280.mul_mem_right _ _ q265

private lemma q278 : (fe 2 * fe 2) * (fe 2 * fe 2) ∈ q280 := by
  rw [← mul_assoc]
  exact q280.mul_mem_right _ _ q232

private def q237 : Fin 12 → Alg
  | 0 => (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  | 1 => (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  | 2 => (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  | 3 => (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  | 4 => (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  | 5 => (⟨0, 0, 0, 0, 0, 1, 0⟩, 0)
  | 6 => (⟨0, 0, 0, 0, 0, 0, 1⟩, 0)
  | 7 => (0, ⟨1, 0, 0, 0, 0⟩)
  | 8 => (0, ⟨0, 1, 0, 0, 0⟩)
  | 9 => (0, ⟨0, 0, 1, 0, 0⟩)
  | 10 => (0, ⟨0, 0, 0, 1, 0⟩)
  | 11 => (0, ⟨0, 0, 0, 0, 1⟩)

private lemma q108 (i : Fin 12) : q292 i = q237 i := by
  fin_cases i <;> (apply q227 <;> simp [q292, q237, q288, fv, fe, q289, q272])

private lemma q14 {i j : Fin 12} (hne : q293 i ≠ q296 j) :
    q292 i * q292 j = 0 := by
  rw [q108 i, q108 j]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hne | (apply q227 <;> simp [q237])

private lemma q40 (i j : Fin 12) :
    q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
  by_cases hne : q293 i ≠ q296 j
  · exact q16 (q14 hne) (q25 hne)
  · push Not at hne
    have hvL : ∀ (i j : Fin 12), i ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12)) → q293 i = q296 j →
        q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
      intro i j hi hij
      refine q4 ?_ ?_
      · rw [q108 i, q108 j]
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hi hij; decide) | (apply q227 <;> simp [q237])
      · fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hi hij; decide) | rfl
    have hvR : ∀ (i j : Fin 12), j ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12)) → q293 i = q296 j →
        q288 i * q288 j - q273 (q292 i * q292 j) ∈ q280 := by
      intro i j hj hij
      refine q6 ?_ ?_
      · rw [q108 i, q108 j]
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hj hij; decide) | (apply q227 <;> simp [q237])
      · fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hj hij; decide) | rfl
    by_cases hi : i ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12))
    · exact hvL i j hi hne
    · by_cases hj : j ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12))
      · exact hvR i j hj hne
      · have hcases : (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 6) ∨
            (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
            (i = 4 ∧ j = 6) ∨ (i = 5 ∧ j = 2) ∨ (i = 5 ∧ j = 5) ∨ (i = 6 ∧ j = 3) ∨
            (i = 6 ∧ j = 4) ∨ (i = 6 ∧ j = 6) ∨ (i = 10 ∧ j = 11) := by
          fin_cases i <;> fin_cases j <;> revert hne hi hj <;> decide
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : q292 2 * q292 3 = q292 5 := by
            rw [q108, q108, q108]; apply q227 <;> simp [q237]
          rw [h1, q101 5]; change fe 0 * fe 1 - fe 0 * fe 1 ∈ q280
          rw [sub_self]; exact q280.zero_mem
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q277
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q244
        · have h1 : q292 3 * q292 2 = q292 6 := by
            rw [q108, q108, q108]; apply q227 <;> simp [q237]
          rw [h1, q101 6]; exact q153
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q239
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q281
        · have h1 : q292 4 * q292 4 = q292 6 := by
            rw [q108 4, q108 6]; apply q227 <;> simp [q237]
          rw [h1, q101 6]; change fe 2 * fe 2 - fe 2 * fe 2 ∈ q280
          rw [sub_self]; exact q280.zero_mem
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q269
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q265
        · exact q16 (by rw [q108 5]; apply q227 <;> simp [q237]) q188
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q245
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q232
        · exact q16 (by rw [q108 6]; apply q227 <;> simp [q237]) q278
        · exact q16 (by rw [q108, q108]; apply q227 <;> simp [q237]) q275

private lemma q28 (x y : Alg) : q273 x * q273 y - q273 (x * y) ∈ q280 := by
  have hx : q273 x = ∑ i : Fin 12, q274 x i • q288 i := rfl
  have hy : q273 y = ∑ j : Fin 12, q274 y j • q288 j := rfl
  have hxy : q273 (x * y) = ∑ i : Fin 12, ∑ j : Fin 12,
      (q274 x i * q274 y j) • q273 (q292 i * q292 j) := by
    conv_lhs => rw [q27 x, q27 y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul]
    rw [Finset.sum_comm]
  rw [hx, hy, hxy, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine q32 Finset.univ fun i _ => q32 Finset.univ fun j _ => ?_
  exact q26 _ (q40 i j)

private lemma q9 (w : FA) : w - q273 (q289 w) ∈ q280 := by
  induction w using FreeAlgebra.induction ℚ (Fin 5 ⊕ Fin 5) with
  | grade0 r =>
    have h1 : q273 (q289 (algebraMap ℚ FA r)) = r • ∑ x : Fin 5, fv x := by
      simp only [AlgHom.commutes, q273, LinearMap.coe_mk, AddHom.coe_mk, q173,
        Fin.sum_univ_five, q274, q288]
      change r • fv 0 + r • fv 1 + (0 : ℚ) • fe 0 + (0 : ℚ) • fe 1 + (0 : ℚ) • fe 2 +
        (0 : ℚ) • (fe 0 * fe 1) + (0 : ℚ) • (fe 2 * fe 2) + r • fv 2 + r • fv 3 + r • fv 4 +
        (0 : ℚ) • fe 3 + (0 : ℚ) • fe 4 = _
      simp only [zero_smul, add_zero, smul_add]
    rw [h1, Algebra.algebraMap_eq_smul_one, ← smul_sub]
    have hneg := q280.neg_mem (q26 r q126)
    simpa [smul_sub] using hneg
  | grade1 g =>
    rcases g with v | e
    · have h : q273 (q289 (FreeAlgebra.ι ℚ (Sum.inl v))) = FreeAlgebra.ι ℚ (Sum.inl v) := by
        fin_cases v <;> simp [q273, q289, q272, q274, q288, q173, fv]
      rw [h, sub_self]
      exact q280.zero_mem
    · have h : q273 (q289 (FreeAlgebra.ι ℚ (Sum.inr e))) = FreeAlgebra.ι ℚ (Sum.inr e) := by
        fin_cases e <;> simp [q273, q289, q272, q274, q288, q173, fe]
      rw [h, sub_self]
      exact q280.zero_mem
  | add w1 w2 ih1 ih2 =>
    rw [map_add, map_add]
    have heq : w1 + w2 - (q273 (q289 w1) + q273 (q289 w2)) =
        (w1 - q273 (q289 w1)) + (w2 - q273 (q289 w2)) := by abel
    rw [heq]
    exact q280.add_mem ih1 ih2
  | mul w1 w2 ih1 ih2 =>
    rw [map_mul]
    have heq : w1 * w2 - q273 (q289 w1 * q289 w2) =
        (w1 - q273 (q289 w1)) * w2 +
        q273 (q289 w1) * (w2 - q273 (q289 w2)) +
        (q273 (q289 w1) * q273 (q289 w2) - q273 (q289 w1 * q289 w2)) := by
      noncomm_ring
    rw [heq]
    exact q280.add_mem
      (q280.add_mem (q280.mul_mem_right _ _ ih1) (q280.mul_mem_left _ _ ih2))
      (q28 (q289 w1) (q289 w2))

private lemma q23 : IsQuadraticQuiverAlg Alg q271 := by
  refine ⟨q211, q289, q223, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨q273 x, q46 x⟩
  · intro x
    fin_cases x <;> simp only [q289, FreeAlgebra.lift_ι_apply, q272] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a
    fin_cases a <;> simp only [q289, FreeAlgebra.lift_ι_apply, q272] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, 2, rfl, rfl⟩
    · exact Submodule.subset_span ⟨2, 1, rfl, rfl⟩
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨1, 0, rfl, rfl⟩)
        (Submodule.subset_span ⟨2, 2, rfl, rfl⟩)
    · exact Submodule.subset_span ⟨3, 4, rfl, rfl⟩
  · apply le_antisymm
    · intro w hw
      rw [TwoSidedIdeal.mem_ker] at hw
      have h := q9 w
      rw [hw, map_zero, sub_zero] at h
      exact h
    · rw [TwoSidedIdeal.span_le]
      intro r hr
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      rcases hr with hq | hquad
      · rcases hq with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
        · fin_cases x <;>
            (apply q227 <;> simp [q289, q272])
        · fin_cases x <;> fin_cases y
          all_goals
            first
            | exact absurd rfl hxy
            | (apply q227 <;> simp [q289, q272])
        · simp only [Fin.sum_univ_five, map_sub, map_add, map_one, q289, FreeAlgebra.lift_ι_apply]
          apply q227 <;> simp [q272]
        · fin_cases a <;>
            (apply q227 <;> simp [q289, q272])
        · fin_cases a <;>
            (apply q227 <;> simp [q289, q272])
      · rcases hquad with rfl | rfl | rfl | rfl <;>
          (apply q227 <;> simp [fe, q289, q272])

/-! ### Part 4: General injective-module toolkit and `HasGorensteinDimTwo Alg` -/

private structure q283 (R : Type) [Ring R] [Algebra ℚ R] where
  fn : R →ₗ[ℚ] ℚ

private lemma q156 {R : Type} [Ring R] [Algebra ℚ R] {f g : q283 R}
    (h : f.fn = g.fn) : f = g := by
  cases f; cases g; congr

private instance (R : Type) [Ring R] [Algebra ℚ R] : Zero (q283 R) := ⟨⟨0⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Add (q283 R) := ⟨fun f g => ⟨f.fn + g.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Neg (q283 R) := ⟨fun f => ⟨-f.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Sub (q283 R) := ⟨fun f g => ⟨f.fn - g.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : SMul R (q283 R) :=
  ⟨fun r f => ⟨f.fn.comp (LinearMap.mulRight ℚ r)⟩⟩

@[local simp] private lemma q38 {R : Type} [Ring R] [Algebra ℚ R] :
    (0 : q283 R).fn = 0 := rfl
@[local simp] private lemma q64 {R : Type} [Ring R] [Algebra ℚ R] (f g : q283 R) :
    (f + g).fn = f.fn + g.fn := rfl
@[local simp] private lemma q65 {R : Type} [Ring R] [Algebra ℚ R] (f : q283 R) :
    (-f).fn = -f.fn := rfl
@[local simp] private lemma q63 {R : Type} [Ring R] [Algebra ℚ R] (f g : q283 R) :
    (f - g).fn = f.fn - g.fn := rfl
@[local simp] private lemma q39 {R : Type} [Ring R] [Algebra ℚ R] (r : R) (f : q283 R) :
    (r • f).fn = f.fn.comp (LinearMap.mulRight ℚ r) := rfl

private instance (R : Type) [Ring R] [Algebra ℚ R] : AddCommGroup (q283 R) where
  add_assoc f g h := by apply q156; simp [add_assoc]
  zero_add f := by apply q156; simp
  add_zero f := by apply q156; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by apply q156; simp
  add_comm f g := by apply q156; simp [add_comm]
  sub_eq_add_neg f g := by apply q156; simp [sub_eq_add_neg]

private instance (R : Type) [Ring R] [Algebra ℚ R] : Module R (q283 R) where
  one_smul f := by apply q156; refine LinearMap.ext fun x => ?_; simp
  mul_smul r s f := by apply q156; refine LinearMap.ext fun x => ?_; simp [mul_assoc]
  smul_zero r := by apply q156; refine LinearMap.ext fun x => ?_; simp
  smul_add r f g := by apply q156; refine LinearMap.ext fun x => ?_; simp
  add_smul r s f := by apply q156; refine LinearMap.ext fun x => ?_; simp [mul_add]
  zero_smul f := by apply q156; refine LinearMap.ext fun x => ?_; simp

private lemma q24 (R : Type) [Ring R] [Algebra ℚ R] :
    Module.Injective R (q283 R) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  let : Module ℚ X := Module.compHom X (algebraMap ℚ R)
  let : Module ℚ Y := Module.compHom Y (algebraMap ℚ R)
  have : IsScalarTower ℚ R X :=
    ⟨fun q r x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : IsScalarTower ℚ R Y :=
    ⟨fun q r y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hker : (f.restrictScalars ℚ).ker = ⊥ := LinearMap.ker_eq_bot.mpr hf
  rcases LinearMap.exists_leftInverse_of_injective (f.restrictScalars ℚ) hker with ⟨ret, hret⟩
  have hret_apply : ∀ x : X, ret (f x) = x := fun x =>
    congrArg (fun φ : X →ₗ[ℚ] X => φ x) hret
  refine ⟨{
    toFun := fun y => ⟨{
      toFun := fun r => (g (ret (r • y))).fn 1
      map_add' := fun r s => by
        rw [add_smul, map_add, map_add]
        rfl
      map_smul' := fun q r => by
        rw [smul_assoc, map_smul, RingHom.id_apply]
        have hgq : g (q • ret (r • y)) = algebraMap ℚ R q • g (ret (r • y)) := by
          change g (algebraMap ℚ R q • ret (r • y)) = _
          exact g.map_smul _ _
        rw [hgq]
        change (g (ret (r • y))).fn (1 * algebraMap ℚ R q) = q * (g (ret (r • y))).fn 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }⟩
    map_add' := fun y1 y2 => by
      apply q156; refine LinearMap.ext fun r => ?_
      change (g (ret (r • (y1 + y2)))).fn 1 = (g (ret (r • y1))).fn 1 + (g (ret (r • y2))).fn 1
      rw [smul_add, map_add, map_add]; rfl
    map_smul' := fun s y => by
      apply q156; refine LinearMap.ext fun r => ?_
      change (g (ret (r • (s • y)))).fn 1 = (g (ret ((r * s) • y))).fn 1
      rw [mul_smul] }, fun x => ?_⟩
  apply q156
  refine LinearMap.ext fun r => ?_
  change (g (ret (r • f x))).fn 1 = (g x).fn r
  rw [← f.map_smul, hret_apply, g.map_smul]
  change (g x).fn (1 * r) = (g x).fn r
  rw [one_mul]

private lemma q10 {R Q Q' : Type} [Ring R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    [hQ : Module.Injective R Q] (i : Q' →ₗ[R] Q) (p : Q →ₗ[R] Q') (hpi : ∀ x, p (i x) = x) :
    Module.Injective R Q' := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  rcases hQ.out f hf (i.comp g) with ⟨h, hh⟩
  refine ⟨p.comp h, fun x => ?_⟩
  simp [hh x, hpi]

private lemma q29 {R Q1 Q2 : Type} [Ring R]
    [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q2] [Module R Q2]
    [h1 : Module.Injective R Q1] [h2 : Module.Injective R Q2] :
    Module.Injective R (Q1 × Q2) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  rcases h1.out f hf ((LinearMap.fst R Q1 Q2).comp g) with ⟨k1, hk1⟩
  rcases h2.out f hf ((LinearMap.snd R Q1 Q2).comp g) with ⟨k2, hk2⟩
  refine ⟨k1.prod k2, fun x => Prod.ext (hk1 x) (hk2 x)⟩

/-! Left `Alg`-modules `q291`, `Ce4`, `Ce5`, `S5`, `Ce3` -/

private structure q291 where
  val : B

private lemma q200 {x y : q291} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero q291 := ⟨⟨0⟩⟩
private instance : Add q291 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg q291 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub q291 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg q291 := ⟨fun r x => ⟨r.1 * x.val⟩⟩

@[local simp] private lemma q44 : (0 : q291).val = 0 := rfl
@[local simp] private lemma q45 (x y : q291) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma q62 (x : q291) : (-x).val = -x.val := rfl
@[local simp] private lemma q61 (x y : q291) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma q43 (r : Alg) (x : q291) : (r • x).val = r.1 * x.val := rfl

private instance : AddCommGroup q291 where
  add_assoc x y z := by apply q200; simp [add_assoc]
  zero_add x := by apply q200; simp
  add_zero x := by apply q200; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q200; simp
  add_comm x y := by apply q200; simp [add_comm]
  sub_eq_add_neg x y := by apply q200; simp [sub_eq_add_neg]

private instance : Module Alg q291 where
  one_smul x := by apply q200; simp
  mul_smul r s x := by apply q200; simp [mul_assoc]
  smul_zero r := by apply q200; simp
  smul_add r x y := by apply q200; simp [mul_add]
  add_smul r s x := by apply q200; simp [add_mul]
  zero_smul x := by apply q200; simp

private lemma q33 : Module.Injective Alg q291 := by
  have := q24 Alg
  let i : q291 →ₗ[Alg] q283 Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => (x.1 * y.val).ab + (x.1 * y.val).c2
        map_add' := fun x1 x2 => by
          simp; ring
        map_smul' := fun q x => by
          simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change (x.1 * (y1.val + y2.val)).ab + (x.1 * (y1.val + y2.val)).c2 =
          ((x.1 * y1.val).ab + (x.1 * y1.val).c2) + ((x.1 * y2.val).ab + (x.1 * y2.val).c2)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change (x.1 * (r.1 * y.val)).ab + (x.1 * (r.1 * y.val)).c2 =
          ((x.1 * r.1) * y.val).ab + ((x.1 * r.1) * y.val).c2
        rw [mul_assoc] }
  let e1B : Alg := (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  let e2B : Alg := (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  let aB : Alg := (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  let bB : Alg := (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  let cB : Alg := (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  let abB : Alg := (⟨0, 0, 0, 0, 0, 1, 0⟩, 0)
  let c2B : Alg := (⟨0, 0, 0, 0, 0, 0, 1⟩, 0)
  let p : q283 Alg →ₗ[Alg] q291 :=
    { toFun := fun φ =>
        ⟨⟨φ.fn abB, φ.fn c2B, φ.fn bB, φ.fn aB, φ.fn cB, φ.fn e1B, φ.fn e2B⟩⟩
      map_add' := fun φ ψ => by apply q200; apply q290 <;> rfl
      map_smul' := fun r φ => by
        have h1 : abB * r = r.1.e1 • abB := by
          apply q227 <;> simp [abB]
        have h2 : c2B * r = r.1.e2 • c2B := by
          apply q227 <;> simp [c2B]
        have h3 : bB * r = r.1.e1 • bB + r.1.a • c2B := by
          apply q227 <;> simp [bB, c2B]
        have h4 : aB * r = r.1.e2 • aB + r.1.b • abB := by
          apply q227 <;> simp [aB, abB]
        have h5 : cB * r = r.1.e2 • cB + r.1.c • c2B := by
          apply q227 <;> simp [cB, c2B]
        have h6 : e1B * r = r.1.e1 • e1B + r.1.a • aB + r.1.ab • abB := by
          apply q227 <;> simp [e1B, aB, abB]
        have h7 : e2B * r = r.1.e2 • e2B + r.1.b • bB + r.1.c • cB + r.1.c2 • c2B := by
          apply q227 <;> simp [e2B, bB, cB, c2B]
        apply q200
        apply q290
        · change φ.fn (abB * r) = r.1.e1 * φ.fn abB
          rw [h1, map_smul, smul_eq_mul]
        · change φ.fn (c2B * r) = r.1.e2 * φ.fn c2B
          rw [h2, map_smul, smul_eq_mul]
        · change φ.fn (bB * r) = r.1.e1 * φ.fn bB + r.1.a * φ.fn c2B
          rw [h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (aB * r) = r.1.e2 * φ.fn aB + r.1.b * φ.fn abB
          rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (cB * r) = r.1.e2 * φ.fn cB + r.1.c * φ.fn c2B
          rw [h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (e1B * r) = r.1.e1 * φ.fn e1B + r.1.ab * φ.fn abB + r.1.a * φ.fn aB
          rw [h6, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
          ring
        · change φ.fn (e2B * r) = r.1.e2 * φ.fn e2B + r.1.c2 * φ.fn c2B + r.1.b * φ.fn bB +
            r.1.c * φ.fn cB
          rw [h7, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring }
  refine q10 i p fun y => ?_
  cases y with | mk y =>
  apply q200
  apply q290 <;> dsimp [i, p, e1B, e2B, aB, bB, cB, abB, c2B] <;> simp

private structure Ce4 where
  c4 : ℚ
  cu : ℚ

private lemma q247 {x y : Ce4} (h1 : x.c4 = y.c4) (h2 : x.cu = y.cu) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce4 := ⟨⟨0, 0⟩⟩
private instance : Add Ce4 := ⟨fun x y => ⟨x.c4 + y.c4, x.cu + y.cu⟩⟩
private instance : Neg Ce4 := ⟨fun x => ⟨-x.c4, -x.cu⟩⟩
private instance : Sub Ce4 := ⟨fun x y => ⟨x.c4 - y.c4, x.cu - y.cu⟩⟩
private instance : SMul Alg Ce4 := ⟨fun r x => ⟨r.2.e4 * x.c4, r.2.e3 * x.cu + r.2.u * x.c4⟩⟩

@[local simp] private lemma q103 : (0 : Ce4).c4 = 0 := rfl
@[local simp] private lemma q107 : (0 : Ce4).cu = 0 := rfl
@[local simp] private lemma q117 (x y : Ce4) : (x + y).c4 = x.c4 + y.c4 := rfl
@[local simp] private lemma q112 (x y : Ce4) : (x + y).cu = x.cu + y.cu := rfl
@[local simp] private lemma q139 (x : Ce4) : (-x).c4 = -x.c4 := rfl
@[local simp] private lemma q113 (x : Ce4) : (-x).cu = -x.cu := rfl
@[local simp] private lemma q134 (x y : Ce4) : (x - y).c4 = x.c4 - y.c4 := rfl
@[local simp] private lemma q150 (x y : Ce4) : (x - y).cu = x.cu - y.cu := rfl
@[local simp] private lemma q102 (r : Alg) (x : Ce4) : (r • x).c4 = r.2.e4 * x.c4 := rfl
@[local simp] private lemma q72 (r : Alg) (x : Ce4) : (r • x).cu = r.2.e3 * x.cu + r.2.u * x.c4 := rfl

private instance : AddCommGroup Ce4 where
  add_assoc x y z := by apply q247 <;> simp [add_assoc]
  zero_add x := by apply q247 <;> simp
  add_zero x := by apply q247 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q247 <;> simp
  add_comm x y := by apply q247 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q247 <;> simp [sub_eq_add_neg]

private instance : Module Alg Ce4 where
  one_smul x := by apply q247 <;> simp
  mul_smul r s x := by apply q247 <;> simp <;> ring
  smul_zero r := by apply q247 <;> simp
  smul_add r x y := by apply q247 <;> simp <;> ring
  add_smul r s x := by apply q247 <;> simp <;> ring
  zero_smul x := by apply q247 <;> simp

private lemma q35 : Module.Injective Alg Ce4 := by
  have := q24 Alg
  let e3C : Alg := (0, ⟨1, 0, 0, 0, 0⟩)
  let uC : Alg := (0, ⟨0, 0, 0, 1, 0⟩)
  let i : Ce4 →ₗ[Alg] q283 Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e3 * y.cu + x.2.u * y.c4
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e3 * (y1 + y2).cu + x.2.u * (y1 + y2).c4 =
          (x.2.e3 * y1.cu + x.2.u * y1.c4) + (x.2.e3 * y2.cu + x.2.u * y2.c4)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e3 * (r • y).cu + x.2.u * (r • y).c4 =
          (x * r).2.e3 * y.cu + (x * r).2.u * y.c4
        simp; ring }
  let p : q283 Alg →ₗ[Alg] Ce4 :=
    { toFun := fun φ => ⟨φ.fn uC, φ.fn e3C⟩
      map_add' := fun φ ψ => by apply q247 <;> rfl
      map_smul' := fun r φ => by
        have hu : uC * r = r.2.e4 • uC := by
          apply q227 <;> simp [uC]
        have he3 : e3C * r = r.2.e3 • e3C + r.2.u • uC := by
          apply q227 <;> simp [e3C, uC]
        apply q247
        · change φ.fn (uC * r) = r.2.e4 * φ.fn uC
          rw [hu, map_smul, smul_eq_mul]
        · change φ.fn (e3C * r) = r.2.e3 * φ.fn e3C + r.2.u * φ.fn uC
          rw [he3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] }
  refine q10 i p fun y => ?_
  apply q247 <;> dsimp [i, p, e3C, uC] <;> ring

private structure Ce5 where
  c5 : ℚ
  cv : ℚ

private lemma q259 {x y : Ce5} (h1 : x.c5 = y.c5) (h2 : x.cv = y.cv) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce5 := ⟨⟨0, 0⟩⟩
private instance : Add Ce5 := ⟨fun x y => ⟨x.c5 + y.c5, x.cv + y.cv⟩⟩
private instance : Neg Ce5 := ⟨fun x => ⟨-x.c5, -x.cv⟩⟩
private instance : Sub Ce5 := ⟨fun x y => ⟨x.c5 - y.c5, x.cv - y.cv⟩⟩
private instance : SMul Alg Ce5 := ⟨fun r x => ⟨r.2.e5 * x.c5, r.2.e4 * x.cv + r.2.v * x.c5⟩⟩

@[local simp] private lemma q91 : (0 : Ce5).c5 = 0 := rfl
@[local simp] private lemma q78 : (0 : Ce5).cv = 0 := rfl
@[local simp] private lemma q109 (x y : Ce5) : (x + y).c5 = x.c5 + y.c5 := rfl
@[local simp] private lemma q137 (x y : Ce5) : (x + y).cv = x.cv + y.cv := rfl
@[local simp] private lemma q138 (x : Ce5) : (-x).c5 = -x.c5 := rfl
@[local simp] private lemma q119 (x : Ce5) : (-x).cv = -x.cv := rfl
@[local simp] private lemma q121 (x y : Ce5) : (x - y).c5 = x.c5 - y.c5 := rfl
@[local simp] private lemma q116 (x y : Ce5) : (x - y).cv = x.cv - y.cv := rfl
@[local simp] private lemma q88 (r : Alg) (x : Ce5) : (r • x).c5 = r.2.e5 * x.c5 := rfl
@[local simp] private lemma q104 (r : Alg) (x : Ce5) : (r • x).cv = r.2.e4 * x.cv + r.2.v * x.c5 := rfl

private instance : AddCommGroup Ce5 where
  add_assoc x y z := by apply q259 <;> simp [add_assoc]
  zero_add x := by apply q259 <;> simp
  add_zero x := by apply q259 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q259 <;> simp
  add_comm x y := by apply q259 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q259 <;> simp [sub_eq_add_neg]

private instance : Module Alg Ce5 where
  one_smul x := by apply q259 <;> simp
  mul_smul r s x := by apply q259 <;> simp <;> ring
  smul_zero r := by apply q259 <;> simp
  smul_add r x y := by apply q259 <;> simp <;> ring
  add_smul r s x := by apply q259 <;> simp <;> ring
  zero_smul x := by apply q259 <;> simp

private lemma q41 : Module.Injective Alg Ce5 := by
  have := q24 Alg
  let e4C : Alg := (0, ⟨0, 1, 0, 0, 0⟩)
  let vC : Alg := (0, ⟨0, 0, 0, 0, 1⟩)
  let i : Ce5 →ₗ[Alg] q283 Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e4 * y.cv + x.2.v * y.c5
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e4 * (y1 + y2).cv + x.2.v * (y1 + y2).c5 =
          (x.2.e4 * y1.cv + x.2.v * y1.c5) + (x.2.e4 * y2.cv + x.2.v * y2.c5)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e4 * (r • y).cv + x.2.v * (r • y).c5 =
          (x * r).2.e4 * y.cv + (x * r).2.v * y.c5
        simp; ring }
  let p : q283 Alg →ₗ[Alg] Ce5 :=
    { toFun := fun φ => ⟨φ.fn vC, φ.fn e4C⟩
      map_add' := fun φ ψ => by apply q259 <;> rfl
      map_smul' := fun r φ => by
        have hv : vC * r = r.2.e5 • vC := by
          apply q227 <;> simp [vC]
        have he4 : e4C * r = r.2.e4 • e4C + r.2.v • vC := by
          apply q227 <;> simp [e4C, vC]
        apply q259
        · change φ.fn (vC * r) = r.2.e5 * φ.fn vC
          rw [hv, map_smul, smul_eq_mul]
        · change φ.fn (e4C * r) = r.2.e4 * φ.fn e4C + r.2.v * φ.fn vC
          rw [he4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] }
  refine q10 i p fun y => ?_
  apply q259 <;> dsimp [i, p, e4C, vC] <;> ring

private structure S5 where
  val : ℚ

private lemma q268 {x y : S5} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero S5 := ⟨⟨0⟩⟩
private instance : Add S5 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg S5 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub S5 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg S5 := ⟨fun r x => ⟨r.2.e5 * x.val⟩⟩

@[local simp] private lemma q90 : (0 : S5).val = 0 := rfl
@[local simp] private lemma q124 (x y : S5) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma q144 (x : S5) : (-x).val = -x.val := rfl
@[local simp] private lemma q110 (x y : S5) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma q77 (r : Alg) (x : S5) : (r • x).val = r.2.e5 * x.val := rfl

private instance : AddCommGroup S5 where
  add_assoc x y z := by apply q268; simp [add_assoc]
  zero_add x := by apply q268; simp
  add_zero x := by apply q268; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q268; simp
  add_comm x y := by apply q268; simp [add_comm]
  sub_eq_add_neg x y := by apply q268; simp [sub_eq_add_neg]

private instance : Module Alg S5 where
  one_smul x := by apply q268; simp
  mul_smul r s x := by apply q268; simp; ring
  smul_zero r := by apply q268; simp
  smul_add r x y := by apply q268; simp; ring
  add_smul r s x := by apply q268; simp; ring
  zero_smul x := by apply q268; simp

private lemma q52 : Module.Injective Alg S5 := by
  have := q24 Alg
  let e5C : Alg := (0, ⟨0, 0, 1, 0, 0⟩)
  let i : S5 →ₗ[Alg] q283 Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e5 * y.val
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e5 * (y1 + y2).val = x.2.e5 * y1.val + x.2.e5 * y2.val
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e5 * (r • y).val = (x * r).2.e5 * y.val
        simp; ring }
  let p : q283 Alg →ₗ[Alg] S5 :=
    { toFun := fun φ => ⟨φ.fn e5C⟩
      map_add' := fun φ ψ => rfl
      map_smul' := fun r φ => by
        have he5 : e5C * r = r.2.e5 • e5C := by
          apply q227 <;> simp [e5C]
        apply q268
        change φ.fn (e5C * r) = r.2.e5 * φ.fn e5C
        rw [he5, map_smul, smul_eq_mul] }
  refine q10 i p fun y => ?_
  apply q268; dsimp [i, p, e5C]; ring

private structure Ce3 where
  val : ℚ

private lemma q233 {x y : Ce3} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce3 := ⟨⟨0⟩⟩
private instance : Add Ce3 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg Ce3 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub Ce3 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg Ce3 := ⟨fun r x => ⟨r.2.e3 * x.val⟩⟩

@[local simp] private lemma q60 : (0 : Ce3).val = 0 := rfl
@[local simp] private lemma q95 (x y : Ce3) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma q100 (x : Ce3) : (-x).val = -x.val := rfl
@[local simp] private lemma q66 (x y : Ce3) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma q50 (r : Alg) (x : Ce3) : (r • x).val = r.2.e3 * x.val := rfl

private instance : AddCommGroup Ce3 where
  add_assoc x y z := by apply q233; simp [add_assoc]
  zero_add x := by apply q233; simp
  add_zero x := by apply q233; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q233; simp
  add_comm x y := by apply q233; simp [add_comm]
  sub_eq_add_neg x y := by apply q233; simp [sub_eq_add_neg]

private instance : Module Alg Ce3 where
  one_smul x := by apply q233; simp
  mul_smul r s x := by apply q233; simp; ring
  smul_zero r := by apply q233; simp
  smul_add r x y := by apply q233; simp; ring
  add_smul r s x := by apply q233; simp; ring
  zero_smul x := by apply q233; simp

private lemma q19 : HasInjDimLeTwo Alg Alg := by
  let I0 := q291 × Ce4 × Ce5 × Ce4
  have : Module.Injective Alg q291 := q33
  have : Module.Injective Alg Ce4 := q35
  have : Module.Injective Alg Ce5 := q41
  have : Module.Injective Alg S5 := q52
  have : Module.Injective Alg (Ce5 × Ce4) := q29
  have : Module.Injective Alg (Ce4 × Ce5 × Ce4) := q29
  have : Module.Injective Alg I0 := q29
  let f : Alg →ₗ[Alg] I0 :=
    { toFun := fun x => (⟨x.1⟩, ⟨x.2.e4, x.2.u⟩, ⟨x.2.e5, x.2.v⟩, ⟨0, x.2.e3⟩)
      map_add' := fun x y => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply q247 <;> rfl
        · apply q259 <;> rfl
        · apply q247
          · change (0 : ℚ) = 0 + 0; ring
          · rfl
      map_smul' := fun r x => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply q247 <;> rfl
        · apply q259 <;> rfl
        · apply q247
          · change (0 : ℚ) = r.2.e4 * 0; ring
          · change r.2.e3 * x.2.e3 = r.2.e3 * x.2.e3 + r.2.u * 0; ring }
  let g : I0 →ₗ[Alg] Ce5 :=
    { toFun := fun z => ⟨0, z.2.2.2.c4⟩
      map_add' := fun z1 z2 => by
        apply q259
        · change (0 : ℚ) = 0 + 0; ring
        · rfl
      map_smul' := fun r z => by
        apply q259
        · change (0 : ℚ) = r.2.e5 * 0; ring
        · change r.2.e4 * z.2.2.2.c4 = r.2.e4 * z.2.2.2.c4 + r.2.v * 0; ring }
  let h : Ce5 →ₗ[Alg] S5 :=
    { toFun := fun w => ⟨w.c5⟩
      map_add' := fun w1 w2 => rfl
      map_smul' := fun r w => rfl }
  refine ⟨I0, Ce5, S5, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, h, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (fun z : I0 => z.1.val) hxy
    have h2 := congrArg (fun z : I0 => z.2.1.c4) hxy
    have h3 := congrArg (fun z : I0 => z.2.1.cu) hxy
    have h4 := congrArg (fun z : I0 => z.2.2.1.c5) hxy
    have h5 := congrArg (fun z : I0 => z.2.2.1.cv) hxy
    have h6 := congrArg (fun z : I0 => z.2.2.2.cu) hxy
    exact Prod.ext h1 (q286 h6 h2 h4 h3 h5)
  · intro s
    exact ⟨⟨s.val, 0⟩, rfl⟩
  · ext ⟨⟨b⟩, ⟨c4, cu⟩, ⟨c5, cv⟩, ⟨d4, d3⟩⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hz
      have hd4 : d4 = 0 := congrArg Ce5.cv hz
      subst hd4
      exact ⟨(b, ⟨d3, c4, c5, cu, cv⟩), rfl⟩
    · rintro ⟨x, hx⟩
      have hd4 : d4 = 0 := (congrArg (fun z : I0 => z.2.2.2.c4) hx).symm
      apply q259
      · rfl
      · exact hd4
  · ext ⟨c5, cv⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, g, h, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hw
      have hc5 : c5 = 0 := congrArg S5.val hw
      subst hc5
      exact ⟨(0, 0, 0, ⟨cv, 0⟩), rfl⟩
    · rintro ⟨z, hz⟩
      apply q268
      exact (congrArg Ce5.c5 hz).symm

private lemma q7 : ¬ HasInjDimLeOne Alg Alg := by
  rintro ⟨E0, E1, _, _, hE0, _, _, hE1, ι', δ', hι'_inj, hδ'_surj, hexact⟩
  let e3C : Alg := (0, ⟨1, 0, 0, 0, 0⟩)
  let uC : Alg := (0, ⟨0, 0, 0, 1, 0⟩)
  let vC : Alg := (0, ⟨0, 0, 0, 0, 1⟩)
  let ι : Ce3 →ₗ[Alg] Ce4 :=
    { toFun := fun x => ⟨0, x.val⟩
      map_add' := fun x y => by apply q247 <;> simp
      map_smul' := fun r x => by apply q247 <;> simp }
  have hι_inj : Function.Injective ι := fun x y hxy => q233 (congrArg Ce4.cu hxy)
  let j : Ce3 →ₗ[Alg] Alg :=
    { toFun := fun x => (0, ⟨x.val, 0, 0, 0, 0⟩)
      map_add' := fun x y => by apply q227 <;> simp
      map_smul' := fun r x => by
        apply q227 <;> simp }
  rcases hE0.out ι hι_inj (ι'.comp j) with ⟨f0, hf0⟩
  have hf0_u : f0 ⟨0, 1⟩ = ι' e3C := hf0 ⟨1⟩
  have hδ'f0_u : δ' (f0 ⟨0, 1⟩) = 0 := by
    rw [hf0_u]
    have : ι' e3C ∈ LinearMap.ker δ' := by rw [hexact]; exact ⟨e3C, rfl⟩
    exact this
  let S4 := Submodule.span Alg ({(⟨0, 1⟩ : Ce5)} : Set Ce5)
  have hS4_mem : ∀ m : Ce5, m ∈ S4 ↔ m.c5 = 0 := by
    intro m
    constructor
    · intro hm
      refine Submodule.span_induction (p := fun w _ => w.c5 = 0) ?_ rfl ?_ ?_ hm
      · rintro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        rfl
      · intro w1 w2 _ _ h1 h2
        change w1.c5 + w2.c5 = 0
        rw [h1, h2, add_zero]
      · intro r w _ hw
        change r.2.e5 * w.c5 = 0
        rw [hw, mul_zero]
    · intro hm
      have hsm : ((0, ⟨0, m.cv, 0, 0, 0⟩) : Alg) • (⟨0, 1⟩ : Ce5) = m := by
        apply q259
        · change (0 : ℚ) * 0 = m.c5; rw [hm]; ring
        · change m.cv * 1 + 0 * 0 = m.cv; ring
      rw [← hsm]
      exact Submodule.smul_mem S4 _ (Submodule.subset_span rfl)
  let gS4 : S4 →ₗ[Alg] E1 :=
    { toFun := fun m => algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩)
      map_add' := fun m1 m2 => by
        change algebraMap ℚ Alg (m1.1.cv + m2.1.cv) • _ = _
        rw [map_add, add_smul]
      map_smul' := fun r m => by
        have hmc5 : m.1.c5 = 0 := (hS4_mem m.1).mp m.2
        have hcv : (r • m.1).cv = r.2.e4 * m.1.cv := by
          change r.2.e4 * m.1.cv + r.2.v * m.1.c5 = _
          rw [hmc5, mul_zero, add_zero]
        have hr_e4 : r • (⟨1, 0⟩ : Ce4) =
            algebraMap ℚ Alg r.2.e4 • (⟨1, 0⟩ : Ce4) +
            algebraMap ℚ Alg r.2.u • (⟨0, 1⟩ : Ce4) := by
          apply q247 <;> simp
        have hcomm : r * algebraMap ℚ Alg m.1.cv = algebraMap ℚ Alg m.1.cv * r :=
          (Algebra.commutes _ _).symm
        change algebraMap ℚ Alg (r • m.1).cv • δ' (f0 ⟨1, 0⟩) =
          r • (algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩))
        rw [hcv, mul_comm, map_mul, mul_smul]
        calc algebraMap ℚ Alg m.1.cv • (algebraMap ℚ Alg r.2.e4 • δ' (f0 ⟨1, 0⟩))
            = algebraMap ℚ Alg m.1.cv • (r • δ' (f0 ⟨1, 0⟩)) := by
              congr 1
              symm
              rw [← δ'.map_smul, ← f0.map_smul, hr_e4, map_add, map_add, map_smul, map_smul,
                map_smul, map_smul, hδ'f0_u, smul_zero, add_zero]
          _ = r • (algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩)) := by
              rw [← mul_smul, ← mul_smul, hcomm] }
  rcases hE1.out S4.subtype Subtype.val_injective gS4 with ⟨f1, hf1⟩
  have hf1_v : f1 ⟨0, 1⟩ = δ' (f0 ⟨1, 0⟩) := by
    have hmem : (⟨0, 1⟩ : Ce5) ∈ S4 := Submodule.subset_span rfl
    have h : f1 ⟨0, 1⟩ = algebraMap ℚ Alg (1 : ℚ) • δ' (f0 ⟨1, 0⟩) := hf1 ⟨⟨0, 1⟩, hmem⟩
    rw [map_one, one_smul] at h
    exact h
  rcases hδ'_surj (f1 ⟨1, 0⟩) with ⟨y, hy⟩
  have hvy : δ' (f0 ⟨1, 0⟩ - vC • y) = 0 := by
    rw [map_sub, δ'.map_smul, hy, ← f1.map_smul]
    have hv1 : vC • (⟨1, 0⟩ : Ce5) = ⟨0, 1⟩ := by
      apply q259 <;> simp [vC]
    rw [hv1, hf1_v, sub_self]
  have hker : f0 ⟨1, 0⟩ - vC • y ∈ LinearMap.range ι' := by
    rw [← hexact]; exact hvy
  rcases hker with ⟨z, hz⟩
  have huv : uC * vC = 0 := by
    apply q227 <;> simp [uC, vC]
  have hu1 : uC • (⟨1, 0⟩ : Ce4) = ⟨0, 1⟩ := by
    apply q247 <;> simp [uC]
  have huz : ι' (uC * z) = ι' e3C := by
    rw [show uC * z = uC • z from rfl, ι'.map_smul, hz, smul_sub, ← f0.map_smul, hu1, hf0_u,
      smul_smul, huv, zero_smul, sub_zero]
  have heq : uC * z = e3C := hι'_inj huz
  have h := congrArg (fun w : Alg => w.2.e3) heq
  simp [uC, e3C] at h

/-! Transport `HasInjDimTwo` from `Alg` to `Algᵐᵒᵖ` via `q142 : Algᵐᵒᵖ ≃+* Alg` -/

private structure q87 {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) where
  val : M

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Zero M] :
    Zero (q87 φ M) := ⟨⟨0⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Add M] :
    Add (q87 φ M) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Neg M] :
    Neg (q87 φ M) := ⟨fun x => ⟨-x.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Sub M] :
    Sub (q87 φ M) := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type)
    [AddCommGroup M] [Module R2 M] : SMul R1 (q87 φ M) := ⟨fun r x => ⟨φ r • x.val⟩⟩

private lemma q22 {R1 R2 : Type} [Ring R1] [Ring R2] {φ : R1 ≃+* R2} {M : Type}
    {x y : q87 φ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[local simp] private lemma q12 {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Zero M] : (0 : q87 φ M).val = 0 := rfl
@[local simp] private lemma q15 {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Add M] (x y : q87 φ M) :
    (x + y).val = x.val + y.val := rfl
@[local simp] private lemma q13 {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Neg M] (x : q87 φ M) : (-x).val = -x.val := rfl
@[local simp] private lemma q18 {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Sub M] (x y : q87 φ M) :
    (x - y).val = x.val - y.val := rfl
@[local simp] private lemma q11 {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [AddCommGroup M] [Module R2 M] (r : R1) (x : q87 φ M) :
    (r • x).val = φ r • x.val := rfl

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [AddCommGroup M] :
    AddCommGroup (q87 φ M) where
  add_assoc x y z := q22 (add_assoc x.val y.val z.val)
  zero_add x := q22 (zero_add x.val)
  add_zero x := q22 (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := q22 (neg_add_cancel x.val)
  add_comm x y := q22 (add_comm x.val y.val)
  sub_eq_add_neg x y := q22 (sub_eq_add_neg x.val y.val)

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type)
    [AddCommGroup M] [Module R2 M] : Module R1 (q87 φ M) where
  one_smul x := q22 (by simp)
  mul_smul r s x := q22 (by simp [map_mul, mul_smul])
  smul_zero r := q22 (by simp)
  smul_add r x y := q22 (by simp [smul_add])
  add_smul r s x := q22 (by simp [map_add, add_smul])
  zero_smul x := q22 (by simp)

private def q252 {R1 R2 M N : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2)
    [AddCommGroup M] [Module R2 M] [AddCommGroup N] [Module R2 N]
    (f : M →ₗ[R2] N) : q87 φ M →ₗ[R1] q87 φ N where
  toFun x := ⟨f x.val⟩
  map_add' x y := q22 (f.map_add x.val y.val)
  map_smul' r x := q22 (f.map_smul (φ r) x.val)

private lemma q20 {R1 R2 Q : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2)
    [AddCommGroup Q] [Module R2 Q] [hQ : Module.Injective R2 Q] :
    Module.Injective R1 (q87 φ Q) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  let f' : q87 φ.symm X →ₗ[R2] q87 φ.symm Y := q252 φ.symm f
  have hf' : Function.Injective f' := fun x y hxy => by
    cases x; cases y; congr 1; exact hf (congrArg q87.val hxy)
  let g' : q87 φ.symm X →ₗ[R2] Q :=
    { toFun := fun x => (g x.val).val
      map_add' := fun x y => by cases x; cases y; exact congrArg q87.val (g.map_add _ _)
      map_smul' := fun r x => by
        cases x with | mk xv =>
        have h := congrArg q87.val (g.map_smul (φ.symm r) xv)
        change (g (φ.symm r • xv)).val = r • (g xv).val
        rw [h]
        change φ (φ.symm r) • (g xv).val = r • (g xv).val
        rw [φ.apply_symm_apply] }
  rcases hQ.out f' hf' g' with ⟨h, hh⟩
  refine ⟨{
    toFun := fun y => ⟨h ⟨y⟩⟩
    map_add' := fun y1 y2 => by
      have := h.map_add ⟨y1⟩ ⟨y2⟩
      exact congrArg q87.mk this
    map_smul' := fun r y => by
      have h1 : (⟨r • y⟩ : q87 φ.symm Y) = φ r • ⟨y⟩ := by
        change (⟨r • y⟩ : q87 φ.symm Y) = ⟨φ.symm (φ r) • y⟩
        simp
      rw [h1, h.map_smul]
      rfl }, fun x => ?_⟩
  exact congrArg q87.mk (hh ⟨x⟩)

private def q49 : Alg ≃ₗ[Algᵐᵒᵖ] q87 q142 Alg where
  toFun x := ⟨q142 (MulOpposite.op x)⟩
  invFun y := (q142.symm y.val).unop
  left_inv x := by
    change (q142.symm (q142 (MulOpposite.op x))).unop = x
    simp
  right_inv y := by
    cases y with | mk y =>
    change (⟨q142 (MulOpposite.op (q142.symm y).unop)⟩ : q87 q142 Alg) = _
    simp
  map_add' x y := by
    change (⟨q142 (MulOpposite.op (x + y))⟩ : q87 q142 Alg) =
      ⟨q142 (MulOpposite.op x) + q142 (MulOpposite.op y)⟩
    rw [MulOpposite.op_add, map_add]
  map_smul' r x := by
    change (⟨q142 (MulOpposite.op (x * r.unop))⟩ : q87 q142 Alg) =
      ⟨q142 r * q142 (MulOpposite.op x)⟩
    have h : MulOpposite.op (x * r.unop) = r * MulOpposite.op x := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    rw [h, map_mul]

private lemma q17 : HasInjDimTwo Algᵐᵒᵖ Alg := by
  constructor
  · rcases q19 with ⟨I0, I1, I2, _, _, hI0, _, _, hI1, _, _, hI2, f, g, h,
      hf, hh, hfg, hgh⟩
    have : Module.Injective Algᵐᵒᵖ (q87 q142 I0) := q20 q142
    have : Module.Injective Algᵐᵒᵖ (q87 q142 I1) := q20 q142
    have : Module.Injective Algᵐᵒᵖ (q87 q142 I2) := q20 q142
    let f' : Alg →ₗ[Algᵐᵒᵖ] q87 q142 I0 :=
      (q252 q142 f).comp q49.toLinearMap
    let g' : q87 q142 I0 →ₗ[Algᵐᵒᵖ] q87 q142 I1 :=
      q252 q142 g
    let h' : q87 q142 I1 →ₗ[Algᵐᵒᵖ] q87 q142 I2 :=
      q252 q142 h
    refine ⟨q87 q142 I0, q87 q142 I1, q87 q142 I2,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, f', g', h', ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact q49.injective (q87.mk.injEq _ _ |>.mpr
        (hf (congrArg q87.val hxy)))
    · intro z
      rcases hh z.val with ⟨w, hw⟩
      exact ⟨⟨w⟩, congrArg q87.mk hw⟩
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f', g', q252, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hz
        have hgz : z ∈ LinearMap.ker g := congrArg q87.val hz
        rw [hfg] at hgz
        rcases hgz with ⟨a, ha⟩
        refine ⟨q49.symm ⟨a⟩, ?_⟩
        rw [LinearEquiv.coe_coe, q49.apply_symm_apply]
        exact congrArg q87.mk ha
      · rintro ⟨x, hx⟩
        have hval : f (q49 x).val = z := congrArg q87.val hx
        have hker : z ∈ LinearMap.ker g := by rw [hfg]; exact ⟨_, hval⟩
        exact congrArg q87.mk hker
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, g', h', q252, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor
      · intro hz
        have hhz : z ∈ LinearMap.ker h := congrArg q87.val hz
        rw [hgh] at hhz
        rcases hhz with ⟨w, hw⟩
        exact ⟨⟨w⟩, congrArg q87.mk hw⟩
      · rintro ⟨⟨w⟩, hw⟩
        have hker : z ∈ LinearMap.ker h := by rw [hgh]; exact ⟨w, congrArg q87.val hw⟩
        exact congrArg q87.mk hker
  · rintro ⟨E0, E1, _, _, hE0, _, _, hE1, f, g, hf, hg, hfg⟩
    apply q7
    have : Module.Injective Alg (q87 q142.symm E0) :=
      q20 q142.symm
    have : Module.Injective Alg (q87 q142.symm E1) :=
      q20 q142.symm
    let eBack : Alg →ₗ[Alg] q87 q142.symm Alg :=
      { toFun := fun a => ⟨(q49.symm ⟨a⟩)⟩
        map_add' := fun a1 a2 => by
          have h := q49.symm.map_add ⟨a1⟩ ⟨a2⟩
          exact congrArg q87.mk h
        map_smul' := fun r a => by
          have h1 : (⟨r * a⟩ : q87 q142 Alg) =
              q142.symm r • ⟨a⟩ := by
            change (⟨r * a⟩ : q87 q142 Alg) = ⟨q142 (q142.symm r) * a⟩
            simp
          have h2 := q49.symm.map_smul (q142.symm r) ⟨a⟩
          rw [← h1] at h2
          exact congrArg q87.mk h2 }
    let f' : Alg →ₗ[Alg] q87 q142.symm E0 :=
      (q252 q142.symm f).comp eBack
    let g' : q87 q142.symm E0 →ₗ[Alg] q87 q142.symm E1 :=
      q252 q142.symm g
    refine ⟨q87 q142.symm E0, q87 q142.symm E1,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f', g', ?_, ?_, ?_⟩
    · intro a1 a2 ha
      have h1 : q49.symm ⟨a1⟩ = q49.symm ⟨a2⟩ :=
        hf (congrArg q87.val ha)
      exact congrArg q87.val (q49.symm.injective h1)
    · intro z
      rcases hg z.val with ⟨w, hw⟩
      exact ⟨⟨w⟩, congrArg q87.mk hw⟩
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f', g', q252, eBack,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hz
        have hgz : z ∈ LinearMap.ker g := congrArg q87.val hz
        rw [hfg] at hgz
        rcases hgz with ⟨x, hx⟩
        refine ⟨(q49 x).val, ?_⟩
        have hsym : q49.symm ⟨(q49 x).val⟩ = x := q49.symm_apply_apply x
        rw [hsym]
        exact congrArg q87.mk hx
      · rintro ⟨a, ha⟩
        have hker : z ∈ LinearMap.ker g := by rw [hfg]; exact ⟨_, congrArg q87.val ha⟩
        exact congrArg q87.mk hker

private lemma q5 : HasGorensteinDimTwo Alg :=
  ⟨⟨q19, q7⟩, q17⟩

/-! ### Part 5: Graded projectivity lemma and `¬ IsKoszul Alg q271` -/

private lemma q8
    {Q X Y : Type}
    [AddCommGroup Q] [Module Alg Q] [Module ℚ Q] [IsScalarTower ℚ Alg Q]
    [AddCommGroup X] [Module Alg X] [Module ℚ X] [IsScalarTower ℚ Alg X]
    [AddCommGroup Y] [Module Alg Y] [Module ℚ Y] [IsScalarTower ℚ Alg Y]
    {Qdeg : ℕ → Submodule ℚ Q} [DirectSum.Decomposition Qdeg]
    {Xdeg : ℕ → Submodule ℚ X} [DirectSum.Decomposition Xdeg]
    {Ydeg : ℕ → Submodule ℚ Y} [DirectSum.Decomposition Ydeg]
    (hQsmul : SetLike.GradedSMul q271 Qdeg)
    (hXsmul : SetLike.GradedSMul q271 Xdeg)
    [Module.Projective Alg Q]
    (p : X →ₗ[Alg] Y) (hp_deg : ∀ k x, x ∈ Xdeg k → p x ∈ Ydeg k)
    (g : Q →ₗ[Alg] Y) (hg_deg : ∀ k q, q ∈ Qdeg k → g q ∈ Ydeg k)
    (hrange : ∀ q, g q ∈ LinearMap.range p) :
    ∃ h : Q →ₗ[Alg] X, (∀ k q, q ∈ Qdeg k → h q ∈ Xdeg k) ∧ ∀ q, p (h q) = g q := by
  classical
  let pR : X →ₗ[Alg] LinearMap.range p := p.rangeRestrict
  let gR : Q →ₗ[Alg] LinearMap.range p := g.codRestrict (LinearMap.range p) hrange
  rcases Module.projective_lifting_property pR gR p.surjective_rangeRestrict with ⟨h0, hh0⟩
  have hph0 : ∀ q, p (h0 q) = g q := fun q =>
    congrArg Subtype.val (congrArg (fun φ : Q →ₗ[Alg] LinearMap.range p => φ q) hh0)
  let hLin : Q →ₗ[ℚ] X :=
    (DirectSum.toModule ℚ ℕ X fun i =>
      (Xdeg i).subtype.comp
        ((DirectSum.component ℚ ℕ (fun j => Xdeg j) i).comp
          ((DirectSum.decomposeLinearEquiv Xdeg).toLinearMap.comp
            ((h0.restrictScalars ℚ).comp (Qdeg i).subtype)))).comp
      (DirectSum.decomposeLinearEquiv Qdeg).toLinearMap
  have hLin_homog : ∀ {j : ℕ} {q : Q}, q ∈ Qdeg j →
      hLin q = (DirectSum.decompose Xdeg (h0 q) j : X) := by
    intro j q hq
    simp only [hLin, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Qdeg hq]
    rw [← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
    rfl
  have hLin_deg : ∀ k q, q ∈ Qdeg k → hLin q ∈ Xdeg k := by
    intro k q hq
    rw [hLin_homog hq]
    exact (DirectSum.decompose Xdeg (h0 q) k).2
  have hLin_smul_homog : ∀ {i j : ℕ} {a : Alg} {q : Q}, a ∈ q271 i → q ∈ Qdeg j →
      hLin (a • q) = a • hLin q := by
    intro i j a q ha hq
    have haq : a • q ∈ Qdeg (i + j) := hQsmul.smul_mem ha hq
    rw [hLin_homog haq, hLin_homog hq, h0.map_smul]
    let d := DirectSum.decompose Xdeg (h0 q)
    have hsum : h0 q = ∑ k ∈ d.support, (d k : X) := (DirectSum.sum_support_decompose Xdeg (h0 q)).symm
    have hmul : a • h0 q = ∑ k ∈ d.support, a • (d k : X) := by
      conv_lhs => rw [hsum]
      rw [Finset.smul_sum]
    have hdec : (DirectSum.decompose Xdeg (a • h0 q) (i + j) : X) =
        ∑ k ∈ d.support, (DirectSum.decompose Xdeg (a • (d k : X)) (i + j) : X) := by
      rw [hmul]
      let φ : X →ₗ[ℚ] X :=
        (Xdeg (i + j)).subtype.comp ((DirectSum.component ℚ ℕ (fun l => Xdeg l) (i + j)).comp
          (DirectSum.decomposeLinearEquiv Xdeg).toLinearMap)
      exact map_sum φ _ _
    rw [hdec]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · exact DirectSum.decompose_of_mem_same Xdeg (hXsmul.smul_mem ha (d j).2)
      · intro k _ hkj
        exact DirectSum.decompose_of_mem_ne Xdeg (hXsmul.smul_mem ha (d k).2)
          (show i +ᵥ k ≠ i + j from by change i + k ≠ i + j; omega)
      · intro hnot; exact (hnot hj).elim
    · have hdj : (d j : X) = 0 := by
        have h0' : d j = 0 := by simpa [DFinsupp.mem_support_toFun] using hj
        exact congrArg Subtype.val h0'
      rw [hdj, smul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      exact DirectSum.decompose_of_mem_ne Xdeg (hXsmul.smul_mem ha (d k).2)
        (show i +ᵥ k ≠ i + j from by change i + k ≠ i + j; omega)
  have hLin_smul : ∀ (a : Alg) (q : Q), hLin (a • q) = a • hLin q := by
    intro a q
    have hq_sum : q = ∑ j ∈ (DirectSum.decompose Qdeg q).support,
        (DirectSum.decompose Qdeg q j : Q) := (DirectSum.sum_support_decompose Qdeg q).symm
    conv_lhs => rw [← q189 a, hq_sum, Finset.smul_sum, map_sum]
    conv_rhs => rw [← q189 a, hq_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (DirectSum.decompose Qdeg q j).2
    rw [add_smul, add_smul, map_add, map_add, add_smul, add_smul,
      hLin_smul_homog (q154 a) hj, hLin_smul_homog (q162 a) hj,
      hLin_smul_homog (q170 a) hj]
  have hp_eq : ∀ q : Q, p (hLin q) = g q := by
    intro q
    have hq_sum : q = ∑ j ∈ (DirectSum.decompose Qdeg q).support,
        (DirectSum.decompose Qdeg q j : Q) := (DirectSum.sum_support_decompose Qdeg q).symm
    conv_lhs => rw [hq_sum, map_sum, map_sum]
    conv_rhs => rw [hq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let qj : Q := (DirectSum.decompose Qdeg q j : Q)
    have hqj : qj ∈ Qdeg j := (DirectSum.decompose Qdeg q j).2
    rw [hLin_homog hqj]
    let d := DirectSum.decompose Xdeg (h0 qj)
    have hsum : h0 qj = ∑ k ∈ d.support, (d k : X) :=
      (DirectSum.sum_support_decompose Xdeg (h0 qj)).symm
    have hgp : g qj = ∑ k ∈ d.support, p (d k : X) := by
      rw [← hph0 qj, hsum, map_sum]
    have hdec_lhs : (DirectSum.decompose Ydeg (g qj) j : Y) = g qj :=
      DirectSum.decompose_of_mem_same Ydeg (hg_deg j qj hqj)
    have hdec_rhs : (DirectSum.decompose Ydeg (g qj) j : Y) =
        ∑ k ∈ d.support, (DirectSum.decompose Ydeg (p (d k : X)) j : Y) := by
      rw [hgp]
      let φ : Y →ₗ[ℚ] Y :=
        (Ydeg j).subtype.comp ((DirectSum.component ℚ ℕ (fun l => Ydeg l) j).comp
          (DirectSum.decomposeLinearEquiv Ydeg).toLinearMap)
      exact map_sum φ _ _
    rw [← hdec_lhs, hdec_rhs]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · exact (DirectSum.decompose_of_mem_same Ydeg (hp_deg j _ (d j).2)).symm
      · intro k _ hkj
        exact DirectSum.decompose_of_mem_ne Ydeg (hp_deg k _ (d k).2) hkj
      · intro hnot; exact (hnot hj).elim
    · have hdj : (d j : X) = 0 := by
        have h0' : d j = 0 := by simpa [DFinsupp.mem_support_toFun] using hj
        exact congrArg Subtype.val h0'
      rw [hdj, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      exact DirectSum.decompose_of_mem_ne Ydeg (hp_deg k _ (d k).2) hkj
  refine ⟨{
    toFun := hLin
    map_add' := hLin.map_add
    map_smul' := hLin_smul }, hLin_deg, hp_eq⟩

/-! Explicit graded modules `BE1`, `BE2`, `S1` for the minimal resolution of `S₁` -/

private structure BE1 where
  x1 : ℚ
  xb : ℚ
  xab : ℚ

private lemma q234 {x y : BE1} (h1 : x.x1 = y.x1) (h2 : x.xb = y.xb)
    (h3 : x.xab = y.xab) : x = y := by
  cases x; cases y; congr

private instance : Zero BE1 := ⟨⟨0, 0, 0⟩⟩
private instance : Add BE1 := ⟨fun x y => ⟨x.x1 + y.x1, x.xb + y.xb, x.xab + y.xab⟩⟩
private instance : Neg BE1 := ⟨fun x => ⟨-x.x1, -x.xb, -x.xab⟩⟩
private instance : Sub BE1 := ⟨fun x y => ⟨x.x1 - y.x1, x.xb - y.xb, x.xab - y.xab⟩⟩
private instance : SMul ℚ BE1 := ⟨fun q x => ⟨q * x.x1, q * x.xb, q * x.xab⟩⟩
private instance : SMul Alg BE1 :=
  ⟨fun r x => ⟨r.1.e1 * x.x1, r.1.e2 * x.xb + r.1.b * x.x1,
    r.1.e1 * x.xab + r.1.ab * x.x1 + r.1.a * x.xb⟩⟩

@[local simp] private lemma q82 : (0 : BE1).x1 = 0 := rfl
@[local simp] private lemma q93 : (0 : BE1).xb = 0 := rfl
@[local simp] private lemma q55 : (0 : BE1).xab = 0 := rfl
@[local simp] private lemma q131 (x y : BE1) : (x + y).x1 = x.x1 + y.x1 := rfl
@[local simp] private lemma q114 (x y : BE1) : (x + y).xb = x.xb + y.xb := rfl
@[local simp] private lemma q89 (x y : BE1) : (x + y).xab = x.xab + y.xab := rfl
@[local simp] private lemma q128 (x : BE1) : (-x).x1 = -x.x1 := rfl
@[local simp] private lemma q145 (x : BE1) : (-x).xb = -x.xb := rfl
@[local simp] private lemma q75 (x : BE1) : (-x).xab = -x.xab := rfl
@[local simp] private lemma q135 (x y : BE1) : (x - y).x1 = x.x1 - y.x1 := rfl
@[local simp] private lemma q148 (x y : BE1) : (x - y).xb = x.xb - y.xb := rfl
@[local simp] private lemma q71 (x y : BE1) : (x - y).xab = x.xab - y.xab := rfl
@[local simp] private lemma q56 (q : ℚ) (x : BE1) : (q • x).x1 = q * x.x1 := rfl
@[local simp] private lemma q48 (q : ℚ) (x : BE1) : (q • x).xb = q * x.xb := rfl
@[local simp] private lemma q34 (q : ℚ) (x : BE1) : (q • x).xab = q * x.xab := rfl
@[local simp] private lemma q80 (r : Alg) (x : BE1) : (r • x).x1 = r.1.e1 * x.x1 := rfl
@[local simp] private lemma q105 (r : Alg) (x : BE1) : (r • x).xb = r.1.e2 * x.xb + r.1.b * x.x1 := rfl
@[local simp] private lemma q47 (r : Alg) (x : BE1) : (r • x).xab = r.1.e1 * x.xab + r.1.ab * x.x1 + r.1.a * x.xb := rfl

private instance : AddCommGroup BE1 where
  add_assoc x y z := by apply q234 <;> simp [add_assoc]
  zero_add x := by apply q234 <;> simp
  add_zero x := by apply q234 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q234 <;> simp
  add_comm x y := by apply q234 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q234 <;> simp [sub_eq_add_neg]

private instance : Module ℚ BE1 where
  one_smul x := by apply q234 <;> simp
  mul_smul r s x := by apply q234 <;> simp <;> ring
  smul_zero r := by apply q234 <;> simp
  smul_add r x y := by apply q234 <;> simp <;> ring
  add_smul r s x := by apply q234 <;> simp <;> ring
  zero_smul x := by apply q234 <;> simp

private instance : Module Alg BE1 where
  one_smul x := by apply q234 <;> simp
  mul_smul r s x := by apply q234 <;> simp <;> ring
  smul_zero r := by apply q234 <;> simp
  smul_add r x y := by apply q234 <;> simp <;> ring
  add_smul r s x := by apply q234 <;> simp <;> ring
  zero_smul x := by apply q234 <;> simp

private instance : IsScalarTower ℚ Alg BE1 where
  smul_assoc q r x := by apply q234 <;> simp [mul_add]

private def q279 (s k : ℕ) : Submodule ℚ BE1 :=
  if k = s then
    { carrier := { x | x.xb = 0 ∧ x.xab = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 1 then
    { carrier := { x | x.x1 = 0 ∧ x.xab = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 2 then
    { carrier := { x | x.x1 = 0 ∧ x.xb = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else ⊥

private abbrev q169 (s : ℕ) : DirectSum.Decomposition (q279 s) where
  decompose' x :=
    DirectSum.of (fun k => q279 s k) s ⟨⟨x.x1, 0, 0⟩, by simp [q279]⟩ +
    DirectSum.of (fun k => q279 s k) (s + 1) ⟨⟨0, x.xb, 0⟩, by simp [q279]⟩ +
    DirectSum.of (fun k => q279 s k) (s + 2) ⟨⟨0, 0, x.xab⟩, by simp [q279]⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    apply q234 <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s s) = 0 := rfl
      have h1 : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s (s + 1)) = 0 := rfl
      have h2 : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s (s + 2)) = 0 := rfl
      simp [h0, h1, h2]
    | of k x =>
      rcases x with ⟨x, hx⟩
      by_cases h0 : k = s
      · subst h0
        simp only [q279, ↓reduceIte] at hx
        rcases hx with ⟨hxb, hxab⟩
        have h1 : (⟨⟨0, x.xb, 0⟩, by simp [q279]⟩ : q279 k (k + 1)) = 0 := by
          apply Subtype.ext; apply q234 <;> simp [hxb]
        have h2 : (⟨⟨0, 0, x.xab⟩, by simp [q279]⟩ : q279 k (k + 2)) = 0 := by
          apply Subtype.ext; apply q234 <;> simp [hxab]
        have h0' : (⟨⟨x.x1, 0, 0⟩, by simp [q279]⟩ : q279 k k) = ⟨x, by simp [q279, hxb, hxab]⟩ := by
          apply Subtype.ext; apply q234 <;> simp [hxb, hxab]
        simp [h1, h2, h0']
      · by_cases h1 : k = s + 1
        · subst h1
          simp only [q279, Nat.add_eq_left, ↓reduceIte] at hx
          rcases hx with ⟨hx1, hxab⟩
          have h00 : (⟨⟨x.x1, 0, 0⟩, by simp [q279]⟩ : q279 s s) = 0 := by
            apply Subtype.ext; apply q234 <;> simp [hx1]
          have h20 : (⟨⟨0, 0, x.xab⟩, by simp [q279]⟩ : q279 s (s + 2)) = 0 := by
            apply Subtype.ext; apply q234 <;> simp [hxab]
          have h1' : (⟨⟨0, x.xb, 0⟩, by simp [q279]⟩ : q279 s (s + 1)) =
              ⟨x, by simp [q279, hx1, hxab]⟩ := by
            apply Subtype.ext; apply q234 <;> simp [hx1, hxab]
          simp [h00, h20, h1']
        · by_cases h2 : k = s + 2
          · subst h2
            simp only [q279, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
              ↓reduceIte] at hx
            rcases hx with ⟨hx1, hxb⟩
            have h00 : (⟨⟨x.x1, 0, 0⟩, by simp [q279]⟩ : q279 s s) = 0 := by
              apply Subtype.ext; apply q234 <;> simp [hx1]
            have h10 : (⟨⟨0, x.xb, 0⟩, by simp [q279]⟩ : q279 s (s + 1)) = 0 := by
              apply Subtype.ext; apply q234 <;> simp [hxb]
            have h2' : (⟨⟨0, 0, x.xab⟩, by simp [q279]⟩ : q279 s (s + 2)) =
                ⟨x, by simp [q279, hx1, hxb]⟩ := by
              apply Subtype.ext; apply q234 <;> simp [hx1, hxb]
            simp [h00, h10, h2']
          · simp only [q279, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hx
            subst hx
            have h0' : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s s) = 0 := rfl
            have h1' : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s (s + 1)) = 0 := rfl
            have h2' : (⟨⟨0, 0, 0⟩, by simp [q279]⟩ : q279 s (s + 2)) = 0 := rfl
            have hk0 : (⟨0, hx⟩ : q279 s k) = 0 := rfl
            simp [h0', h1', h2', hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have hadd : ∀ a b : BE1,
          (DirectSum.of (fun k => q279 s k) s ⟨⟨(a + b).x1, 0, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 1) ⟨⟨0, (a + b).xb, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 2) ⟨⟨0, 0, (a + b).xab⟩, by simp [q279]⟩) =
          (DirectSum.of (fun k => q279 s k) s ⟨⟨a.x1, 0, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 1) ⟨⟨0, a.xb, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 2) ⟨⟨0, 0, a.xab⟩, by simp [q279]⟩) +
          (DirectSum.of (fun k => q279 s k) s ⟨⟨b.x1, 0, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 1) ⟨⟨0, b.xb, 0⟩, by simp [q279]⟩ +
           DirectSum.of (fun k => q279 s k) (s + 2) ⟨⟨0, 0, b.xab⟩, by simp [q279]⟩) := by
        intro a b
        have hp0 : (⟨⟨(a + b).x1, 0, 0⟩, by simp [q279]⟩ : q279 s s) =
            ⟨⟨a.x1, 0, 0⟩, by simp [q279]⟩ + ⟨⟨b.x1, 0, 0⟩, by simp [q279]⟩ := by
          apply Subtype.ext; apply q234 <;> simp
        have hp1 : (⟨⟨0, (a + b).xb, 0⟩, by simp [q279]⟩ : q279 s (s + 1)) =
            ⟨⟨0, a.xb, 0⟩, by simp [q279]⟩ + ⟨⟨0, b.xb, 0⟩, by simp [q279]⟩ := by
          apply Subtype.ext; apply q234 <;> simp
        have hp2 : (⟨⟨0, 0, (a + b).xab⟩, by simp [q279]⟩ : q279 s (s + 2)) =
            ⟨⟨0, 0, a.xab⟩, by simp [q279]⟩ + ⟨⟨0, 0, b.xab⟩, by simp [q279]⟩ := by
          apply Subtype.ext; apply q234 <;> simp
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma q31 (s : ℕ) : SetLike.GradedSMul q271 (q279 s) := by
  refine ⟨fun {i j a x} ha hx => ?_⟩
  change a • x ∈ q279 s (i + j)
  by_cases hj0 : j = s
  · subst hj0
    simp only [q279, ↓reduceIte] at hx
    rcases hx with ⟨hxb, hxab⟩
    rcases i with _ | _ | _ | i
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
      simp only [zero_add, q279, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, hxab, ha1, ha2, ha4]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
      simp only [show 1 + j = j + 1 by omega, q279, show j + 1 ≠ j by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, hxab, ha1, ha3]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
      simp only [show 2 + j = j + 2 by omega, q279, show j + 2 ≠ j by omega,
        show j + 2 ≠ j + 1 by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, ha1, ha2, ha4]
    · have : a = 0 := ha; subst this; simp
  · by_cases hj1 : j = s + 1
    · subst hj1
      simp only [q279, show s + 1 ≠ s by omega, ↓reduceIte] at hx
      rcases hx with ⟨hx1, hxab⟩
      rcases i with _ | _ | _ | i
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
        simp only [zero_add, q279, show s + 1 ≠ s by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx1, hxab, ha1, ha4]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
        simp only [show 1 + (s + 1) = s + 2 by omega, q279, show s + 2 ≠ s by omega,
          show s + 2 ≠ s + 1 by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx1, ha1, ha2]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
        have h0 : a • x = 0 := by
          apply q234 <;> simp [hx1, hxab, ha1, ha2, ha3]
        rw [h0]; exact Submodule.zero_mem _
      · have : a = 0 := ha; subst this; simp
    · by_cases hj2 : j = s + 2
      · subst hj2
        simp only [q279, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte] at hx
        rcases hx with ⟨hx1, hxb⟩
        rcases i with _ | _ | _ | i
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
          simp only [zero_add, q279, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
            ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> simp [hx1, hxb]
        · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
          have h0 : a • x = 0 := by
            apply q234 <;> simp [hx1, hxb, ha1]
          rw [h0]; exact Submodule.zero_mem _
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
          have h0 : a • x = 0 := by
            apply q234 <;> simp [hx1, hxb, ha1]
          rw [h0]; exact Submodule.zero_mem _
        · have : a = 0 := ha; subst this; simp
      · simp only [q279, hj0, hj1, hj2, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp

private structure BE2 where
  x2 : ℚ
  xa : ℚ
  xc : ℚ
  xc2 : ℚ

private lemma q246 {x y : BE2} (h1 : x.x2 = y.x2) (h2 : x.xa = y.xa)
    (h3 : x.xc = y.xc) (h4 : x.xc2 = y.xc2) : x = y := by
  cases x; cases y; congr

private instance : Zero BE2 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Add BE2 := ⟨fun x y => ⟨x.x2 + y.x2, x.xa + y.xa, x.xc + y.xc, x.xc2 + y.xc2⟩⟩
private instance : Neg BE2 := ⟨fun x => ⟨-x.x2, -x.xa, -x.xc, -x.xc2⟩⟩
private instance : Sub BE2 := ⟨fun x y => ⟨x.x2 - y.x2, x.xa - y.xa, x.xc - y.xc, x.xc2 - y.xc2⟩⟩
private instance : SMul ℚ BE2 := ⟨fun q x => ⟨q * x.x2, q * x.xa, q * x.xc, q * x.xc2⟩⟩
private instance : SMul Alg BE2 :=
  ⟨fun r x => ⟨r.1.e2 * x.x2, r.1.e1 * x.xa + r.1.a * x.x2, r.1.e2 * x.xc + r.1.c * x.x2,
    r.1.e2 * x.xc2 + r.1.c2 * x.x2 + r.1.b * x.xa + r.1.c * x.xc⟩⟩

@[local simp] private lemma q74 : (0 : BE2).x2 = 0 := rfl
@[local simp] private lemma q86 : (0 : BE2).xa = 0 := rfl
@[local simp] private lemma q96 : (0 : BE2).xc = 0 := rfl
@[local simp] private lemma q58 : (0 : BE2).xc2 = 0 := rfl
@[local simp] private lemma q129 (x y : BE2) : (x + y).x2 = x.x2 + y.x2 := rfl
@[local simp] private lemma q143 (x y : BE2) : (x + y).xa = x.xa + y.xa := rfl
@[local simp] private lemma q125 (x y : BE2) : (x + y).xc = x.xc + y.xc := rfl
@[local simp] private lemma q70 (x y : BE2) : (x + y).xc2 = x.xc2 + y.xc2 := rfl
@[local simp] private lemma q136 (x : BE2) : (-x).x2 = -x.x2 := rfl
@[local simp] private lemma q141 (x : BE2) : (-x).xa = -x.xa := rfl
@[local simp] private lemma q132 (x : BE2) : (-x).xc = -x.xc := rfl
@[local simp] private lemma q68 (x : BE2) : (-x).xc2 = -x.xc2 := rfl
@[local simp] private lemma q115 (x y : BE2) : (x - y).x2 = x.x2 - y.x2 := rfl
@[local simp] private lemma q118 (x y : BE2) : (x - y).xa = x.xa - y.xa := rfl
@[local simp] private lemma q133 (x y : BE2) : (x - y).xc = x.xc - y.xc := rfl
@[local simp] private lemma q92 (x y : BE2) : (x - y).xc2 = x.xc2 - y.xc2 := rfl
@[local simp] private lemma q57 (q : ℚ) (x : BE2) : (q • x).x2 = q * x.x2 := rfl
@[local simp] private lemma q53 (q : ℚ) (x : BE2) : (q • x).xa = q * x.xa := rfl
@[local simp] private lemma q59 (q : ℚ) (x : BE2) : (q • x).xc = q * x.xc := rfl
@[local simp] private lemma q36 (q : ℚ) (x : BE2) : (q • x).xc2 = q * x.xc2 := rfl
@[local simp] private lemma q106 (r : Alg) (x : BE2) : (r • x).x2 = r.1.e2 * x.x2 := rfl
@[local simp] private lemma q69 (r : Alg) (x : BE2) : (r • x).xa = r.1.e1 * x.xa + r.1.a * x.x2 := rfl
@[local simp] private lemma q76 (r : Alg) (x : BE2) : (r • x).xc = r.1.e2 * x.xc + r.1.c * x.x2 := rfl
@[local simp] private lemma q51 (r : Alg) (x : BE2) : (r • x).xc2 = r.1.e2 * x.xc2 + r.1.c2 * x.x2 + r.1.b * x.xa + r.1.c * x.xc := rfl

private instance : AddCommGroup BE2 where
  add_assoc x y z := by apply q246 <;> simp [add_assoc]
  zero_add x := by apply q246 <;> simp
  add_zero x := by apply q246 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q246 <;> simp
  add_comm x y := by apply q246 <;> simp [add_comm]
  sub_eq_add_neg x y := by apply q246 <;> simp [sub_eq_add_neg]

private instance : Module ℚ BE2 where
  one_smul x := by apply q246 <;> simp
  mul_smul r s x := by apply q246 <;> simp <;> ring
  smul_zero r := by apply q246 <;> simp
  smul_add r x y := by apply q246 <;> simp <;> ring
  add_smul r s x := by apply q246 <;> simp <;> ring
  zero_smul x := by apply q246 <;> simp

private instance : Module Alg BE2 where
  one_smul x := by apply q246 <;> simp
  mul_smul r s x := by apply q246 <;> simp <;> ring
  smul_zero r := by apply q246 <;> simp
  smul_add r x y := by apply q246 <;> simp <;> ring
  add_smul r s x := by apply q246 <;> simp <;> ring
  zero_smul x := by apply q246 <;> simp

private instance : IsScalarTower ℚ Alg BE2 where
  smul_assoc q r x := by apply q246 <;> simp [mul_add]

private def q270 (s k : ℕ) : Submodule ℚ BE2 :=
  if k = s then
    { carrier := { x | x.xa = 0 ∧ x.xc = 0 ∧ x.xc2 = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2.1, hy.2.1], by change _ + _ = 0; simp [hx.2.2, hy.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2.1], by change q * _ = 0; simp [hx.2.2]⟩ }
  else if k = s + 1 then
    { carrier := { x | x.x2 = 0 ∧ x.xc2 = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 2 then
    { carrier := { x | x.x2 = 0 ∧ x.xa = 0 ∧ x.xc = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2.1, hy.2.1], by change _ + _ = 0; simp [hx.2.2, hy.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2.1], by change q * _ = 0; simp [hx.2.2]⟩ }
  else ⊥

private abbrev q161 (s : ℕ) : DirectSum.Decomposition (q270 s) where
  decompose' x :=
    DirectSum.of (fun k => q270 s k) s ⟨⟨x.x2, 0, 0, 0⟩, by simp [q270]⟩ +
    DirectSum.of (fun k => q270 s k) (s + 1) ⟨⟨0, x.xa, x.xc, 0⟩, by simp [q270]⟩ +
    DirectSum.of (fun k => q270 s k) (s + 2) ⟨⟨0, 0, 0, x.xc2⟩, by simp [q270]⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    apply q246 <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s s) = 0 := rfl
      have h1 : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s (s + 1)) = 0 := rfl
      have h2 : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s (s + 2)) = 0 := rfl
      simp [h0, h1, h2]
    | of k x =>
      rcases x with ⟨x, hx⟩
      by_cases h0 : k = s
      · subst h0
        simp only [q270, ↓reduceIte] at hx
        rcases hx with ⟨hxa, hxc, hxc2⟩
        have h1 : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [q270]⟩ : q270 k (k + 1)) = 0 := by
          apply Subtype.ext; apply q246 <;> simp [hxa, hxc]
        have h2 : (⟨⟨0, 0, 0, x.xc2⟩, by simp [q270]⟩ : q270 k (k + 2)) = 0 := by
          apply Subtype.ext; apply q246 <;> simp [hxc2]
        have h0' : (⟨⟨x.x2, 0, 0, 0⟩, by simp [q270]⟩ : q270 k k) =
            ⟨x, by simp [q270, hxa, hxc, hxc2]⟩ := by
          apply Subtype.ext; apply q246 <;> simp [hxa, hxc, hxc2]
        simp [h1, h2, h0']
      · by_cases h1 : k = s + 1
        · subst h1
          simp only [q270, show s + 1 ≠ s by omega, ↓reduceIte] at hx
          rcases hx with ⟨hx2, hxc2⟩
          have h00 : (⟨⟨x.x2, 0, 0, 0⟩, by simp [q270]⟩ : q270 s s) = 0 := by
            apply Subtype.ext; apply q246 <;> simp [hx2]
          have h20 : (⟨⟨0, 0, 0, x.xc2⟩, by simp [q270]⟩ : q270 s (s + 2)) = 0 := by
            apply Subtype.ext; apply q246 <;> simp [hxc2]
          have h1' : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [q270]⟩ : q270 s (s + 1)) =
              ⟨x, by simp [q270, hx2, hxc2]⟩ := by
            apply Subtype.ext; apply q246 <;> simp [hx2, hxc2]
          simp [h00, h20, h1']
        · by_cases h2 : k = s + 2
          · subst h2
            simp only [q270, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
              ↓reduceIte] at hx
            rcases hx with ⟨hx2, hxa, hxc⟩
            have h00 : (⟨⟨x.x2, 0, 0, 0⟩, by simp [q270]⟩ : q270 s s) = 0 := by
              apply Subtype.ext; apply q246 <;> simp [hx2]
            have h10 : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [q270]⟩ : q270 s (s + 1)) = 0 := by
              apply Subtype.ext; apply q246 <;> simp [hxa, hxc]
            have h2' : (⟨⟨0, 0, 0, x.xc2⟩, by simp [q270]⟩ : q270 s (s + 2)) =
                ⟨x, by simp [q270, hx2, hxa, hxc]⟩ := by
              apply Subtype.ext; apply q246 <;> simp [hx2, hxa, hxc]
            simp [h00, h10, h2']
          · simp only [q270, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hx
            subst hx
            have h0' : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s s) = 0 := rfl
            have h1' : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s (s + 1)) = 0 := rfl
            have h2' : (⟨⟨0, 0, 0, 0⟩, by simp [q270]⟩ : q270 s (s + 2)) = 0 := rfl
            have hk0 : (⟨0, hx⟩ : q270 s k) = 0 := rfl
            simp [h0', h1', h2', hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have hadd : ∀ a b : BE2,
          (DirectSum.of (fun k => q270 s k) s ⟨⟨(a + b).x2, 0, 0, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 1) ⟨⟨0, (a + b).xa, (a + b).xc, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 2) ⟨⟨0, 0, 0, (a + b).xc2⟩, by simp [q270]⟩) =
          (DirectSum.of (fun k => q270 s k) s ⟨⟨a.x2, 0, 0, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 1) ⟨⟨0, a.xa, a.xc, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 2) ⟨⟨0, 0, 0, a.xc2⟩, by simp [q270]⟩) +
          (DirectSum.of (fun k => q270 s k) s ⟨⟨b.x2, 0, 0, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 1) ⟨⟨0, b.xa, b.xc, 0⟩, by simp [q270]⟩ +
           DirectSum.of (fun k => q270 s k) (s + 2) ⟨⟨0, 0, 0, b.xc2⟩, by simp [q270]⟩) := by
        intro a b
        have hp0 : (⟨⟨(a + b).x2, 0, 0, 0⟩, by simp [q270]⟩ : q270 s s) =
            ⟨⟨a.x2, 0, 0, 0⟩, by simp [q270]⟩ + ⟨⟨b.x2, 0, 0, 0⟩, by simp [q270]⟩ := by
          apply Subtype.ext; apply q246 <;> simp
        have hp1 : (⟨⟨0, (a + b).xa, (a + b).xc, 0⟩, by simp [q270]⟩ : q270 s (s + 1)) =
            ⟨⟨0, a.xa, a.xc, 0⟩, by simp [q270]⟩ + ⟨⟨0, b.xa, b.xc, 0⟩, by simp [q270]⟩ := by
          apply Subtype.ext; apply q246 <;> simp
        have hp2 : (⟨⟨0, 0, 0, (a + b).xc2⟩, by simp [q270]⟩ : q270 s (s + 2)) =
            ⟨⟨0, 0, 0, a.xc2⟩, by simp [q270]⟩ + ⟨⟨0, 0, 0, b.xc2⟩, by simp [q270]⟩ := by
          apply Subtype.ext; apply q246 <;> simp
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma q30 (s : ℕ) : SetLike.GradedSMul q271 (q270 s) := by
  refine ⟨fun {i j a x} ha hx => ?_⟩
  change a • x ∈ q270 s (i + j)
  by_cases hj0 : j = s
  · subst hj0
    simp only [q270, ↓reduceIte] at hx
    rcases hx with ⟨hxa, hxc, hxc2⟩
    rcases i with _ | _ | _ | i
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
      simp only [zero_add, q270, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hxa, hxc, hxc2, ha1, ha3, ha5]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
      simp only [show 1 + j = j + 1 by omega, q270, show j + 1 ≠ j by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxa, hxc, hxc2, ha2, ha4]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
      simp only [show 2 + j = j + 2 by omega, q270, show j + 2 ≠ j by omega,
        show j + 2 ≠ j + 1 by omega, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hxa, hxc, ha2, ha3, ha5]
    · have : a = 0 := ha; subst this; simp
  · by_cases hj1 : j = s + 1
    · subst hj1
      simp only [q270, show s + 1 ≠ s by omega, ↓reduceIte] at hx
      rcases hx with ⟨hx2, hxc2⟩
      rcases i with _ | _ | _ | i
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
        simp only [zero_add, q270, show s + 1 ≠ s by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx2, hxc2, ha2, ha3]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
        simp only [show 1 + (s + 1) = s + 2 by omega, q270, show s + 2 ≠ s by omega,
          show s + 2 ≠ s + 1 by omega, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;> simp [hx2, ha1, ha2]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
        have h0 : a • x = 0 := by
          apply q246 <;> simp [hx2, hxc2, ha1, ha2, ha4, ha5]
        rw [h0]; exact Submodule.zero_mem _
      · have : a = 0 := ha; subst this; simp
    · by_cases hj2 : j = s + 2
      · subst hj2
        simp only [q270, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte] at hx
        rcases hx with ⟨hx2, hxa, hxc⟩
        rcases i with _ | _ | _ | i
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
          simp only [zero_add, q270, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
            ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩ <;> simp [hx2, hxa, hxc]
        · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
          have h0 : a • x = 0 := by
            apply q246 <;> simp [hx2, hxa, hxc, ha2]
          rw [h0]; exact Submodule.zero_mem _
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
          have h0 : a • x = 0 := by
            apply q246 <;> simp [hx2, hxa, hxc, ha2]
          rw [h0]; exact Submodule.zero_mem _
        · have : a = 0 := ha; subst this; simp
      · simp only [q270, hj0, hj1, hj2, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp

private structure S1 where
  val : ℚ

private lemma q276 {x y : S1} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero S1 := ⟨⟨0⟩⟩
private instance : Add S1 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg S1 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub S1 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℚ S1 := ⟨fun q x => ⟨q * x.val⟩⟩
private instance : SMul Alg S1 := ⟨fun r x => ⟨r.1.e1 * x.val⟩⟩

@[local simp] private lemma q84 : (0 : S1).val = 0 := rfl
@[local simp] private lemma q140 (x y : S1) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma q120 (x : S1) : (-x).val = -x.val := rfl
@[local simp] private lemma q146 (x y : S1) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma q54 (q : ℚ) (x : S1) : (q • x).val = q * x.val := rfl
@[local simp] private lemma q94 (r : Alg) (x : S1) : (r • x).val = r.1.e1 * x.val := rfl

private instance : AddCommGroup S1 where
  add_assoc x y z := by apply q276; simp [add_assoc]
  zero_add x := by apply q276; simp
  add_zero x := by apply q276; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply q276; simp
  add_comm x y := by apply q276; simp [add_comm]
  sub_eq_add_neg x y := by apply q276; simp [sub_eq_add_neg]

private instance : Module ℚ S1 where
  one_smul x := by apply q276; simp
  mul_smul r s x := by apply q276; simp; ring
  smul_zero r := by apply q276; simp
  smul_add r x y := by apply q276; simp; ring
  add_smul r s x := by apply q276; simp; ring
  zero_smul x := by apply q276; simp

private instance : Module Alg S1 where
  one_smul x := by apply q276; simp
  mul_smul r s x := by apply q276; simp; ring
  smul_zero r := by apply q276; simp
  smul_add r x y := by apply q276; simp; ring
  add_smul r s x := by apply q276; simp; ring
  zero_smul x := by apply q276; simp

private instance : IsScalarTower ℚ Alg S1 where
  smul_assoc q r x := by apply q276; simp

private abbrev q287 : ℕ → Submodule ℚ S1
  | 0 => ⊤
  | _ + 1 => ⊥

private abbrev q190 : DirectSum.Decomposition q287 where
  decompose' x := DirectSum.of (fun k => q287 k) 0 ⟨x, trivial⟩
  left_inv x := by simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => have h0 : (⟨0, trivial⟩ : q287 0) = 0 := rfl; simp [h0]
    | of k x =>
      rcases k with _ | k
      · simp
      · rcases x with ⟨x, hx⟩
        have : x = 0 := hx
        subst this
        have h0 : (⟨0, trivial⟩ : q287 0) = 0 := rfl; have hk0 : (⟨0, hx⟩ : q287 (k + 1)) = 0 := rfl; simp [h0, hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have h : ∀ a b : S1, DirectSum.of (fun k => q287 k) 0 ⟨a + b, trivial⟩ =
          DirectSum.of (fun k => q287 k) 0 ⟨a, trivial⟩ +
          DirectSum.of (fun k => q287 k) 0 ⟨b, trivial⟩ := fun a b => by
        rw [← map_add]; rfl
      exact (h _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma q21 : ¬ IsKoszul Alg q271 := by
  classical
  rintro ⟨Q, _, _, _, _, Qdeg, _, d, ε, hQsmul, hQproj, hQgen, hd_deg, hε_deg, hε_surj,
    hex0, hex⟩
  -- Explicit maps in `BE1(3) -(d3)→ BE2(2) -(d2)→ BE2(1) -(d1)→ BE1(0) -(piP)→ S1`
  let piP : BE1 →ₗ[Alg] S1 :=
    { toFun := fun x => ⟨x.x1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d1 : BE2 →ₗ[Alg] BE1 :=
    { toFun := fun x => ⟨0, x.x2, x.xa⟩
      map_add' := fun _ _ => by apply q234 <;> simp
      map_smul' := fun r x => by apply q234 <;> simp }
  let d2 : BE2 →ₗ[Alg] BE2 :=
    { toFun := fun x => ⟨0, 0, x.x2, x.xc⟩
      map_add' := fun _ _ => by apply q246 <;> simp
      map_smul' := fun r x => by apply q246 <;> simp }
  let d3 : BE1 →ₗ[Alg] BE2 :=
    { toFun := fun x => ⟨0, x.x1, 0, x.xb⟩
      map_add' := fun _ _ => by apply q246 <;> simp
      map_smul' := fun r x => by apply q246 <;> simp }
  -- Projection `p1 : Alg ⧸ posIdeal q271 →ₗ[Alg] S1`
  let p1Raw : Alg →ₗ[Alg] S1 :=
    { toFun := fun x => ⟨x.1.e1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp1_ker : posIdeal q271 ≤ LinearMap.ker p1Raw := by
    rw [posIdeal, Submodule.span_le]
    rintro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases n with _ | _ | n
    · apply q276; exact hn.1
    · apply q276; exact hn.1
    · have : x = 0 := hn; subst this; rfl
  let p1 : (Alg ⧸ posIdeal q271) →ₗ[Alg] S1 := (posIdeal q271).liftQ p1Raw hp1_ker
  let e1A : Alg := (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  let e2A : Alg := (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  -- Helper: if `d n q = y ∈ Qdeg n k`, then `d n (decompose q k) = y`
  have deg_part_d : ∀ (n k : ℕ) (q : Q (n + 1)) (y : Q n),
      y ∈ Qdeg n k → d n q = y → d n (DirectSum.decompose (Qdeg (n + 1)) q k : Q (n + 1)) = y := by
    intro n k q y hy hdy
    let dq := DirectSum.decompose (Qdeg (n + 1)) q
    have hsum : q = ∑ j ∈ dq.support, (dq j : Q (n + 1)) :=
      (DirectSum.sum_support_decompose (Qdeg (n + 1)) q).symm
    have hy_sum : y = ∑ j ∈ dq.support, d n (dq j : Q (n + 1)) := by
      rw [← hdy, hsum, map_sum]
    have hlhs : (DirectSum.decompose (Qdeg n) y k : Q n) = y :=
      DirectSum.decompose_of_mem_same (Qdeg n) hy
    have hrhs : (DirectSum.decompose (Qdeg n) y k : Q n) =
        ∑ j ∈ dq.support, (DirectSum.decompose (Qdeg n) (d n (dq j : Q (n + 1))) k : Q n) := by
      rw [hy_sum]
      let φ : Q n →ₗ[ℚ] Q n :=
        (Qdeg n k).subtype.comp ((DirectSum.component ℚ ℕ (fun i => Qdeg n i) k).comp
          (DirectSum.decomposeLinearEquiv (Qdeg n)).toLinearMap)
      exact map_sum φ _ _
    rw [← hlhs, hrhs]
    by_cases hk : k ∈ dq.support
    · rw [Finset.sum_eq_single k]
      · exact (DirectSum.decompose_of_mem_same (Qdeg n) (hd_deg n k _ (dq k).2)).symm
      · intro j _ hjk
        exact DirectSum.decompose_of_mem_ne (Qdeg n) (hd_deg n j _ (dq j).2) hjk
      · intro hnot; exact (hnot hk).elim
    · have hdk : (dq k : Q (n + 1)) = 0 := by
        have h0' : dq k = 0 := by simpa [DFinsupp.mem_support_toFun] using hk
        exact congrArg Subtype.val h0'
      rw [hdk, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      exact DirectSum.decompose_of_mem_ne (Qdeg n) (hd_deg n j _ (dq j).2) hjk
  -- Construct `f0 : BE1 →ₗ[Alg] Q 0` (shift 0)
  rcases hε_surj (Submodule.Quotient.mk e1A) with ⟨q0', hq0'⟩
  have hq0_ε : ε (DirectSum.decompose (Qdeg 0) q0' 0 : Q 0) = Submodule.Quotient.mk e1A := by
    let dq := DirectSum.decompose (Qdeg 0) q0'
    have hsum : q0' = ∑ j ∈ dq.support, (dq j : Q 0) :=
      (DirectSum.sum_support_decompose (Qdeg 0) q0').symm
    have h1 : ε q0' = ∑ j ∈ dq.support, ε (dq j : Q 0) := by
      conv_lhs => rw [hsum]
      exact map_sum ε _ _
    rw [← hq0', h1]
    by_cases h0 : (0 : ℕ) ∈ dq.support
    · rw [Finset.sum_eq_single 0]
      · intro j _ hj0
        rcases j with _ | j
        · exact (hj0 rfl).elim
        · exact hε_deg j _ (dq (j + 1)).2
      · intro hnot; exact (hnot h0).elim
    · have hd0 : (dq 0 : Q 0) = 0 := by
        have h0' : dq 0 = 0 := by simpa [DFinsupp.mem_support_toFun] using h0
        exact congrArg Subtype.val h0'
      rw [hd0, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rcases j with _ | j
      · exact (h0 hj).elim
      · exact hε_deg j _ (dq (j + 1)).2
  let q0 : Q 0 := e1A • (DirectSum.decompose (Qdeg 0) q0' 0 : Q 0)
  have hq0_deg : q0 ∈ Qdeg 0 0 :=
    (hQsmul 0).smul_mem (show e1A ∈ q271 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 0) q0' 0).2
  have hq0_eq : ε q0 = Submodule.Quotient.mk e1A := by
    dsimp only [q0]
    rw [ε.map_smul, hq0_ε]
    change Submodule.Quotient.mk (e1A * e1A) = Submodule.Quotient.mk e1A
    congr 1
    apply q227 <;> simp [e1A]
  let toAlg1 (x : BE1) : Alg := (⟨x.x1, 0, 0, x.xb, 0, x.xab, 0⟩, 0)
  let f0 : BE1 →ₗ[Alg] Q 0 :=
    { toFun := fun x => toAlg1 x • q0
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply q227 <;> simp [toAlg1]
      map_smul' := fun r x => by
        have h : toAlg1 (r • x) = r * toAlg1 x := by apply q227 <;> simp [toAlg1]
        change toAlg1 (r • x) • q0 = r • (toAlg1 x • q0)
        rw [h, mul_smul] }
  have hf0_deg : ∀ k x, x ∈ q279 0 k → f0 x ∈ Qdeg 0 k := by
    intro k x hx
    rcases k with _ | _ | _ | k
    · simp only [q279, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ q271 0 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [q279, Nat.add_eq_left, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ q271 1 := ⟨hx.1, rfl, hx.2, rfl, rfl, rfl, rfl⟩
      change toAlg1 x • q0 ∈ Qdeg 0 (1 +ᵥ 0)
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [q279, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ q271 2 := ⟨hx.1, rfl, rfl, hx.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change toAlg1 x • q0 ∈ Qdeg 0 (2 +ᵥ 0)
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [q279, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
        show k + 3 ≠ 2 by omega, ↓reduceIte, Submodule.mem_bot] at hx
      subst hx; simp
  have hf0_ε : ∀ x : BE1, p1 (ε (f0 x)) = piP x := by
    intro x
    change p1 (ε (toAlg1 x • q0)) = ⟨x.x1⟩
    rw [ε.map_smul, hq0_eq, p1.map_smul]
    have h1 : p1 (Submodule.Quotient.mk e1A) = ⟨1⟩ := rfl
    rw [h1]
    apply q276; simp [toAlg1]
  -- Construct `f1 : BE2 →ₗ[Alg] Q 1` (shift 1)
  have hf0_b_ker : f0 ⟨0, 1, 0⟩ ∈ LinearMap.range (d 0) := by
    rw [← hex0, LinearMap.mem_ker]
    exact hε_deg 0 _ (hf0_deg 1 ⟨0, 1, 0⟩ (by simp [q279]))
  rcases hf0_b_ker with ⟨q1', hq1'⟩
  let q1 : Q 1 := e2A • (DirectSum.decompose (Qdeg 1) q1' 1 : Q 1)
  have hq1_deg : q1 ∈ Qdeg 1 1 :=
    (hQsmul 1).smul_mem (show e2A ∈ q271 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 1) q1' 1).2
  have hq1_d0 : d 0 q1 = f0 ⟨0, 1, 0⟩ := by
    dsimp only [q1]
    rw [(d 0).map_smul, deg_part_d 0 1 q1' (f0 ⟨0, 1, 0⟩)
      (hf0_deg 1 _ (by simp [q279])) hq1', ← f0.map_smul]
    congr 1; apply q234 <;> simp [e2A]
  let toAlg2 (x : BE2) : Alg := (⟨0, x.x2, x.xa, 0, x.xc, 0, x.xc2⟩, 0)
  let f1 : BE2 →ₗ[Alg] Q 1 :=
    { toFun := fun x => toAlg2 x • q1
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply q227 <;> simp [toAlg2]
      map_smul' := fun r x => by
        have h : toAlg2 (r • x) = r * toAlg2 x := by apply q227 <;> simp [toAlg2]
        change toAlg2 (r • x) • q1 = r • (toAlg2 x • q1)
        rw [h, mul_smul] }
  have hf1_deg : ∀ k x, x ∈ q270 1 k → f1 x ∈ Qdeg 1 k := by
    intro k x hx
    by_cases h1 : k = 1
    · subst h1
      simp only [q270, ↓reduceIte] at hx
      have h0 : toAlg2 x ∈ q271 0 := ⟨hx.1, rfl, hx.2.1, rfl, hx.2.2, rfl, rfl⟩
      change toAlg2 x • q1 ∈ Qdeg 1 (0 +ᵥ 1)
      exact (hQsmul 1).smul_mem h0 hq1_deg
    · by_cases h2 : k = 2
      · subst h2
        simp only [q270, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        have h0 : toAlg2 x ∈ q271 1 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
        change toAlg2 x • q1 ∈ Qdeg 1 (1 +ᵥ 1)
        exact (hQsmul 1).smul_mem h0 hq1_deg
      · by_cases h3 : k = 3
        · subst h3
          simp only [q270, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
          have h0 : toAlg2 x ∈ q271 2 := ⟨rfl, hx.1, hx.2.1, rfl, hx.2.2, rfl, rfl, rfl, rfl, rfl⟩
          change toAlg2 x • q1 ∈ Qdeg 1 (2 +ᵥ 1)
          exact (hQsmul 1).smul_mem h0 hq1_deg
        · simp only [q270, h1, h2, h3, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hf1_comm : ∀ x : BE2, d 0 (f1 x) = f0 (d1 x) := by
    intro x
    change d 0 (toAlg2 x • q1) = f0 (d1 x)
    rw [(d 0).map_smul, hq1_d0, ← f0.map_smul]
    congr 1; apply q234 <;> simp [toAlg2, d1]
  -- Construct `f2 : BE2 →ₗ[Alg] Q 2` (shift 2)
  have hf1_c_ker : f1 ⟨0, 0, 1, 0⟩ ∈ LinearMap.range (d 1) := by
    rw [← hex 0, LinearMap.mem_ker, hf1_comm]
    change f0 ⟨0, 0, 0⟩ = 0
    exact map_zero f0
  rcases hf1_c_ker with ⟨q2', hq2'⟩
  let q2 : Q 2 := e2A • (DirectSum.decompose (Qdeg 2) q2' 2 : Q 2)
  have hq2_deg : q2 ∈ Qdeg 2 2 :=
    (hQsmul 2).smul_mem (show e2A ∈ q271 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 2) q2' 2).2
  have hq2_d1 : d 1 q2 = f1 ⟨0, 0, 1, 0⟩ := by
    dsimp only [q2]
    rw [(d 1).map_smul, deg_part_d 1 2 q2' (f1 ⟨0, 0, 1, 0⟩)
      (hf1_deg 2 _ (by simp [q270])) hq2', ← f1.map_smul]
    congr 1; apply q246 <;> simp [e2A]
  let f2 : BE2 →ₗ[Alg] Q 2 :=
    { toFun := fun x => toAlg2 x • q2
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply q227 <;> simp [toAlg2]
      map_smul' := fun r x => by
        have h : toAlg2 (r • x) = r * toAlg2 x := by apply q227 <;> simp [toAlg2]
        change toAlg2 (r • x) • q2 = r • (toAlg2 x • q2)
        rw [h, mul_smul] }
  have hf2_deg : ∀ k x, x ∈ q270 2 k → f2 x ∈ Qdeg 2 k := by
    intro k x hx
    by_cases h2 : k = 2
    · subst h2
      simp only [q270, ↓reduceIte] at hx
      have h0 : toAlg2 x ∈ q271 0 := ⟨hx.1, rfl, hx.2.1, rfl, hx.2.2, rfl, rfl⟩
      change toAlg2 x • q2 ∈ Qdeg 2 (0 +ᵥ 2)
      exact (hQsmul 2).smul_mem h0 hq2_deg
    · by_cases h3 : k = 3
      · subst h3
        simp only [q270, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
        have h0 : toAlg2 x ∈ q271 1 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
        change toAlg2 x • q2 ∈ Qdeg 2 (1 +ᵥ 2)
        exact (hQsmul 2).smul_mem h0 hq2_deg
      · by_cases h4 : k = 4
        · subst h4
          simp only [q270, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hx
          have h0 : toAlg2 x ∈ q271 2 := ⟨rfl, hx.1, hx.2.1, rfl, hx.2.2, rfl, rfl, rfl, rfl, rfl⟩
          change toAlg2 x • q2 ∈ Qdeg 2 (2 +ᵥ 2)
          exact (hQsmul 2).smul_mem h0 hq2_deg
        · simp only [q270, h2, h3, h4, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hf2_comm : ∀ x : BE2, d 1 (f2 x) = f1 (d2 x) := by
    intro x
    change d 1 (toAlg2 x • q2) = f1 (d2 x)
    rw [(d 1).map_smul, hq2_d1, ← f1.map_smul]
    congr 1; apply q246 <;> simp [toAlg2, d2]
  -- Construct `f3 : BE1 →ₗ[Alg] Q 3` (shift 3)
  have hf2_a_ker : f2 ⟨0, 1, 0, 0⟩ ∈ LinearMap.range (d 2) := by
    rw [← hex 1, LinearMap.mem_ker, hf2_comm]
    change f1 ⟨0, 0, 0, 0⟩ = 0
    exact map_zero f1
  rcases hf2_a_ker with ⟨q3', hq3'⟩
  let q3 : Q 3 := e1A • (DirectSum.decompose (Qdeg 3) q3' 3 : Q 3)
  have hq3_deg : q3 ∈ Qdeg 3 3 :=
    (hQsmul 3).smul_mem (show e1A ∈ q271 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 3) q3' 3).2
  have hq3_d2 : d 2 q3 = f2 ⟨0, 1, 0, 0⟩ := by
    dsimp only [q3]
    rw [(d 2).map_smul, deg_part_d 2 3 q3' (f2 ⟨0, 1, 0, 0⟩)
      (hf2_deg 3 _ (by simp [q270])) hq3', ← f2.map_smul]
    congr 1; apply q246 <;> simp [e1A]
  let f3 : BE1 →ₗ[Alg] Q 3 :=
    { toFun := fun x => toAlg1 x • q3
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply q227 <;> simp [toAlg1]
      map_smul' := fun r x => by
        have h : toAlg1 (r • x) = r * toAlg1 x := by apply q227 <;> simp [toAlg1]
        change toAlg1 (r • x) • q3 = r • (toAlg1 x • q3)
        rw [h, mul_smul] }
  have hf3_comm : ∀ x : BE1, d 2 (f3 x) = f2 (d3 x) := by
    intro x
    change d 2 (toAlg1 x • q3) = f2 (d3 x)
    rw [(d 2).map_smul, hq3_d2, ← f2.map_smul]
    congr 1; apply q246 <;> simp [toAlg1, d3]
  -- Construct reverse degree-0 lifts `g0, g1, g2, g3` via `q8`
  have : DirectSum.Decomposition q287 := q190
  have : DirectSum.Decomposition (q279 0) := q169 0
  have : DirectSum.Decomposition (q270 1) := q161 1
  have : DirectSum.Decomposition (q270 2) := q161 2
  have : DirectSum.Decomposition (q279 3) := q169 3
  have := hQproj 0
  have := hQproj 1
  have := hQproj 2
  have := hQproj 3
  have hpiP_deg : ∀ k x, x ∈ q279 0 k → piP x ∈ q287 k := by
    intro k x hx
    rcases k with _ | k
    · trivial
    · rcases k with _ | _ | k
      · simp only [q279, Nat.add_eq_left, ↓reduceIte] at hx
        change piP x = 0; apply q276; exact hx.1
      · simp only [q279, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        change piP x = 0; apply q276; exact hx.1
      · simp only [q279, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
          show k + 3 ≠ 2 by omega, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp
  have hp1ε_deg : ∀ k q, q ∈ Qdeg 0 k → p1 (ε q) ∈ q287 k := by
    intro k q hq
    rcases k with _ | k
    · trivial
    · change p1 (ε q) = 0; rw [hε_deg k q hq, map_zero]
  rcases q8 (Qdeg := Qdeg 0) (Xdeg := q279 0) (Ydeg := q287)
    (hQsmul 0) (q31 0) piP hpiP_deg (p1.comp ε) hp1ε_deg
    (fun q => ⟨⟨(p1 (ε q)).val, 0, 0⟩, rfl⟩) with ⟨g0, hg0_deg, hg0_eq⟩
  have hd1_deg : ∀ k x, x ∈ q270 1 k → d1 x ∈ q279 0 k := by
    intro k x hx
    by_cases h1 : k = 1
    · subst h1; simp only [q270, ↓reduceIte] at hx
      simp only [q279, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      exact ⟨rfl, hx.1⟩
    · by_cases h2 : k = 2
      · subst h2; simp only [q270, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        simp only [q279, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        exact ⟨rfl, hx.1⟩
      · by_cases h3 : k = 3
        · subst h3; simp only [q270, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
            ↓reduceIte] at hx
          have h0 : d1 x = 0 := by apply q234 <;> simp [d1, hx.1, hx.2.1]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [q270, h1, h2, h3, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg0d0_range : ∀ q : Q 1, g0 (d 0 q) ∈ LinearMap.range d1 := by
    intro q
    have hker : piP (g0 (d 0 q)) = 0 := by
      rw [hg0_eq]
      change p1 (ε (d 0 q)) = 0
      have : d 0 q ∈ LinearMap.ker ε := by rw [hex0]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx1 : (g0 (d 0 q)).x1 = 0 := congrArg S1.val hker
    refine ⟨⟨(g0 (d 0 q)).xb, (g0 (d 0 q)).xab, 0, 0⟩, ?_⟩
    apply q234 <;> simp [d1, hx1]
  rcases q8 (Qdeg := Qdeg 1) (Xdeg := q270 1) (Ydeg := q279 0)
    (hQsmul 1) (q30 1) d1 hd1_deg (g0.comp (d 0))
    (fun k q hq => hg0_deg k _ (hd_deg 0 k q hq)) hg0d0_range with ⟨g1, hg1_deg, hg1_eq⟩
  have hd2_deg : ∀ k x, x ∈ q270 2 k → d2 x ∈ q270 1 k := by
    intro k x hx
    by_cases h2 : k = 2
    · subst h2; simp only [q270, ↓reduceIte] at hx
      simp only [q270, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      exact ⟨rfl, hx.2.1⟩
    · by_cases h3 : k = 3
      · subst h3; simp only [q270, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
        simp only [q270, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        exact ⟨rfl, rfl, hx.1⟩
      · by_cases h4 : k = 4
        · subst h4; simp only [q270, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
            ↓reduceIte] at hx
          have h0 : d2 x = 0 := by apply q246 <;> simp [d2, hx.1, hx.2.2]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [q270, h2, h3, h4, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg1d1_range : ∀ q : Q 2, g1 (d 1 q) ∈ LinearMap.range d2 := by
    intro q
    have hker : d1 (g1 (d 1 q)) = 0 := by
      rw [hg1_eq]
      change g0 (d 0 (d 1 q)) = 0
      have : d 1 q ∈ LinearMap.ker (d 0) := by rw [hex 0]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx2 : (g1 (d 1 q)).x2 = 0 := congrArg BE1.xb hker
    have hxa : (g1 (d 1 q)).xa = 0 := congrArg BE1.xab hker
    refine ⟨⟨(g1 (d 1 q)).xc, 0, (g1 (d 1 q)).xc2, 0⟩, ?_⟩
    apply q246 <;> simp [d2, hx2, hxa]
  rcases q8 (Qdeg := Qdeg 2) (Xdeg := q270 2) (Ydeg := q270 1)
    (hQsmul 2) (q30 2) d2 hd2_deg (g1.comp (d 1))
    (fun k q hq => hg1_deg k _ (hd_deg 1 k q hq)) hg1d1_range with ⟨g2, hg2_deg, hg2_eq⟩
  have hd3_deg : ∀ k x, x ∈ q279 3 k → d3 x ∈ q270 2 k := by
    intro k x hx
    by_cases h3 : k = 3
    · subst h3; simp only [q279, ↓reduceIte] at hx
      simp only [q270, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact ⟨rfl, hx.1⟩
    · by_cases h4 : k = 4
      · subst h4; simp only [q279, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hx
        simp only [q270, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        exact ⟨rfl, hx.1, rfl⟩
      · by_cases h5 : k = 5
        · subst h5; simp only [q279, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
            ↓reduceIte] at hx
          have h0 : d3 x = 0 := by apply q246 <;> simp [d3, hx.1, hx.2]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [q279, h3, h4, h5, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg2d2_range : ∀ q : Q 3, g2 (d 2 q) ∈ LinearMap.range d3 := by
    intro q
    have hker : d2 (g2 (d 2 q)) = 0 := by
      rw [hg2_eq]
      change g1 (d 1 (d 2 q)) = 0
      have : d 2 q ∈ LinearMap.ker (d 1) := by rw [hex 1]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx2 : (g2 (d 2 q)).x2 = 0 := congrArg BE2.xc hker
    have hxc : (g2 (d 2 q)).xc = 0 := congrArg BE2.xc2 hker
    refine ⟨⟨(g2 (d 2 q)).xa, (g2 (d 2 q)).xc2, 0⟩, ?_⟩
    apply q246 <;> simp [d3, hx2, hxc]
  rcases q8 (Qdeg := Qdeg 3) (Xdeg := q279 3) (Ydeg := q270 2)
    (hQsmul 3) (q31 3) d3 hd3_deg (g2.comp (d 2))
    (fun k q hq => hg2_deg k _ (hd_deg 2 k q hq)) hg2d2_range with ⟨g3, hg3_deg, hg3_eq⟩
  -- Prove `g0 ∘ f0 = id`, `g1 ∘ f1 = id`, `g2 ∘ f2 = id`, `g3 ∘ f3 = id` (zero chain homotopies!)
  have hgf0_gen : g0 (f0 ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
    have hdeg := hg0_deg 0 _ (hf0_deg 0 ⟨1, 0, 0⟩ (by simp [q279]))
    simp only [q279, ↓reduceIte] at hdeg
    have hpi : piP (g0 (f0 ⟨1, 0, 0⟩)) = ⟨1⟩ := by
      rw [hg0_eq]; exact hf0_ε ⟨1, 0, 0⟩
    apply q234
    · exact congrArg S1.val hpi
    · exact hdeg.1
    · exact hdeg.2
  have hgf0 : ∀ x : BE1, g0 (f0 x) = x := by
    intro x
    have hx : toAlg1 x • (⟨1, 0, 0⟩ : BE1) = x := by
      apply q234 <;> simp [toAlg1]
    rw [← hx, f0.map_smul, g0.map_smul, hgf0_gen]
  have hgf1_gen : g1 (f1 ⟨1, 0, 0, 0⟩) = ⟨1, 0, 0, 0⟩ := by
    have hdeg := hg1_deg 1 _ (hf1_deg 1 ⟨1, 0, 0, 0⟩ (by simp [q270]))
    simp only [q270, ↓reduceIte] at hdeg
    have hd : d1 (g1 (f1 ⟨1, 0, 0, 0⟩)) = ⟨0, 1, 0⟩ := by
      rw [hg1_eq]; change g0 (d 0 (f1 ⟨1, 0, 0, 0⟩)) = _
      rw [hf1_comm, hgf0]; rfl
    apply q246
    · exact congrArg BE1.xb hd
    · exact hdeg.1
    · exact hdeg.2.1
    · exact hdeg.2.2
  have hgf1 : ∀ x : BE2, g1 (f1 x) = x := by
    intro x
    have hx : toAlg2 x • (⟨1, 0, 0, 0⟩ : BE2) = x := by
      apply q246 <;> simp [toAlg2]
    rw [← hx, f1.map_smul, g1.map_smul, hgf1_gen]
  have hgf2_gen : g2 (f2 ⟨1, 0, 0, 0⟩) = ⟨1, 0, 0, 0⟩ := by
    have hdeg := hg2_deg 2 _ (hf2_deg 2 ⟨1, 0, 0, 0⟩ (by simp [q270]))
    simp only [q270, ↓reduceIte] at hdeg
    have hd : d2 (g2 (f2 ⟨1, 0, 0, 0⟩)) = ⟨0, 0, 1, 0⟩ := by
      rw [hg2_eq]; change g1 (d 1 (f2 ⟨1, 0, 0, 0⟩)) = _
      rw [hf2_comm, hgf1]; rfl
    apply q246
    · exact congrArg BE2.xc hd
    · exact hdeg.1
    · exact hdeg.2.1
    · exact hdeg.2.2
  have hgf2 : ∀ x : BE2, g2 (f2 x) = x := by
    intro x
    have hx : toAlg2 x • (⟨1, 0, 0, 0⟩ : BE2) = x := by
      apply q246 <;> simp [toAlg2]
    rw [← hx, f2.map_smul, g2.map_smul, hgf2_gen]
  have hgf3_gen : g3 (f3 ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
    have hf3_gen_deg : f3 ⟨1, 0, 0⟩ ∈ Qdeg 3 3 := by
      have h0 : toAlg1 ⟨1, 0, 0⟩ ∈ q271 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change toAlg1 ⟨1, 0, 0⟩ • q3 ∈ Qdeg 3 (0 +ᵥ 3)
      exact (hQsmul 3).smul_mem h0 hq3_deg
    have hdeg := hg3_deg 3 _ hf3_gen_deg
    simp only [q279, ↓reduceIte] at hdeg
    have hd : d3 (g3 (f3 ⟨1, 0, 0⟩)) = ⟨0, 1, 0, 0⟩ := by
      rw [hg3_eq]; change g2 (d 2 (f3 ⟨1, 0, 0⟩)) = _
      rw [hf3_comm, hgf2]; rfl
    apply q234
    · exact congrArg BE2.xa hd
    · exact hdeg.1
    · exact hdeg.2
  have hgf3 : ∀ x : BE1, g3 (f3 x) = x := by
    intro x
    have hx : toAlg1 x • (⟨1, 0, 0⟩ : BE1) = x := by
      apply q234 <;> simp [toAlg1]
    rw [← hx, f3.map_smul, g3.map_smul, hgf3_gen]
  -- Show `g3 ∘ d 3 = 0` on ALL of `Q 4` because `Q 4` is generated in degree `4` and `ker d3 ∩ (P3)_4 = 0`!
  have hg3d3_zero : ∀ q : Q 4, g3 (d 3 q) = 0 := by
    intro q
    have hmem : q ∈ Submodule.span Alg (Qdeg 4 4 : Set (Q 4)) := by rw [hQgen 4]; trivial
    refine Submodule.span_induction (p := fun w _ => g3 (d 3 w) = 0) ?_ (by simp)
      (fun w1 w2 _ _ h1 h2 => by rw [map_add, map_add, h1, h2, add_zero])
      (fun r w _ hw => by rw [(d 3).map_smul, g3.map_smul, hw, smul_zero]) hmem
    intro r hr
    have hdeg := hg3_deg 4 _ (hd_deg 3 4 r hr)
    simp only [q279, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hdeg
    have hker : d3 (g3 (d 3 r)) = 0 := by
      rw [hg3_eq]
      change g2 (d 2 (d 3 r)) = 0
      have : d 3 r ∈ LinearMap.ker (d 2) := by rw [hex 2]; exact ⟨r, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hxb : (g3 (d 3 r)).xb = 0 := congrArg BE2.xc2 hker
    apply q234
    · exact hdeg.1
    · exact hxb
    · exact hdeg.2
  -- Yet `f3 ⟨0, 0, 1⟩ ∈ ker (d 2) = range (d 3)` and `g3 (f3 ⟨0, 0, 1⟩) = ⟨0, 0, 1⟩ ≠ 0`!
  have hab_ker : f3 ⟨0, 0, 1⟩ ∈ LinearMap.range (d 3) := by
    rw [← hex 2, LinearMap.mem_ker, hf3_comm]
    change f2 ⟨0, 0, 0, 0⟩ = 0
    exact map_zero f2
  rcases hab_ker with ⟨q, hq⟩
  have hcontr : (⟨0, 0, 1⟩ : BE1) = 0 := by
    rw [← hgf3 ⟨0, 0, 1⟩, ← hq, hg3d3_zero q]
  have h10 : (1 : ℚ) = 0 := congrArg BE1.xab hcontr
  norm_num at h10

end MO330033

theorem OMA.solution : type_of% @OMA.S_mo_330033.main :=
  ⟨Alg, inferInstance, inferInstance, q271, inferInstance, ⟨inferInstance⟩,
    q23, q5, q21⟩
