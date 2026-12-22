import OMAStatements.S_mo_310471

open OMA.S_mo_310471

namespace OMA.P_mo_310471

open CategoryTheory CategoryTheory.Abelian

structure Alg7 where
  a11 : ℚ
  a22 : ℚ
  a33 : ℚ
  a12 : ℚ
  a23 : ℚ
  a13 : ℚ
  eps : ℚ

lemma Alg7.ext {x y : Alg7}
    (h11 : x.a11 = y.a11) (h22 : x.a22 = y.a22) (h33 : x.a33 = y.a33)
    (h12 : x.a12 = y.a12) (h23 : x.a23 = y.a23) (h13 : x.a13 = y.a13)
    (heps : x.eps = y.eps) : x = y := by
  cases x
  cases y
  simp_all

instance : Zero Alg7 := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Alg7 := ⟨⟨1, 1, 1, 0, 0, 0, 0⟩⟩
instance : Add Alg7 := ⟨fun x y =>
  ⟨x.a11 + y.a11, x.a22 + y.a22, x.a33 + y.a33,
   x.a12 + y.a12, x.a23 + y.a23, x.a13 + y.a13, x.eps + y.eps⟩⟩
instance : Neg Alg7 := ⟨fun x =>
  ⟨-x.a11, -x.a22, -x.a33, -x.a12, -x.a23, -x.a13, -x.eps⟩⟩
instance : Sub Alg7 := ⟨fun x y =>
  ⟨x.a11 - y.a11, x.a22 - y.a22, x.a33 - y.a33,
   x.a12 - y.a12, x.a23 - y.a23, x.a13 - y.a13, x.eps - y.eps⟩⟩
instance : Mul Alg7 := ⟨fun x y =>
  ⟨x.a11 * y.a11,
   x.a22 * y.a22,
   x.a33 * y.a33,
   x.a11 * y.a12 + x.a12 * y.a22,
   x.a22 * y.a23 + x.a23 * y.a33,
   x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33,
   x.a33 * y.eps + x.eps * y.a33⟩⟩
instance : SMul ℚ Alg7 := ⟨fun q x =>
  ⟨q * x.a11, q * x.a22, q * x.a33, q * x.a12, q * x.a23, q * x.a13, q * x.eps⟩⟩

@[simp] lemma Alg7.zero_a11 : (0 : Alg7).a11 = 0 := rfl
@[simp] lemma Alg7.zero_a22 : (0 : Alg7).a22 = 0 := rfl
@[simp] lemma Alg7.zero_a33 : (0 : Alg7).a33 = 0 := rfl
@[simp] lemma Alg7.zero_a12 : (0 : Alg7).a12 = 0 := rfl
@[simp] lemma Alg7.zero_a23 : (0 : Alg7).a23 = 0 := rfl
@[simp] lemma Alg7.zero_a13 : (0 : Alg7).a13 = 0 := rfl
@[simp] lemma Alg7.zero_eps : (0 : Alg7).eps = 0 := rfl

@[simp] lemma Alg7.one_a11 : (1 : Alg7).a11 = 1 := rfl
@[simp] lemma Alg7.one_a22 : (1 : Alg7).a22 = 1 := rfl
@[simp] lemma Alg7.one_a33 : (1 : Alg7).a33 = 1 := rfl
@[simp] lemma Alg7.one_a12 : (1 : Alg7).a12 = 0 := rfl
@[simp] lemma Alg7.one_a23 : (1 : Alg7).a23 = 0 := rfl
@[simp] lemma Alg7.one_a13 : (1 : Alg7).a13 = 0 := rfl
@[simp] lemma Alg7.one_eps : (1 : Alg7).eps = 0 := rfl

@[simp] lemma Alg7.add_a11 (x y : Alg7) : (x + y).a11 = x.a11 + y.a11 := rfl
@[simp] lemma Alg7.add_a22 (x y : Alg7) : (x + y).a22 = x.a22 + y.a22 := rfl
@[simp] lemma Alg7.add_a33 (x y : Alg7) : (x + y).a33 = x.a33 + y.a33 := rfl
@[simp] lemma Alg7.add_a12 (x y : Alg7) : (x + y).a12 = x.a12 + y.a12 := rfl
@[simp] lemma Alg7.add_a23 (x y : Alg7) : (x + y).a23 = x.a23 + y.a23 := rfl
@[simp] lemma Alg7.add_a13 (x y : Alg7) : (x + y).a13 = x.a13 + y.a13 := rfl
@[simp] lemma Alg7.add_eps (x y : Alg7) : (x + y).eps = x.eps + y.eps := rfl

@[simp] lemma Alg7.neg_a11 (x : Alg7) : (-x).a11 = -x.a11 := rfl
@[simp] lemma Alg7.neg_a22 (x : Alg7) : (-x).a22 = -x.a22 := rfl
@[simp] lemma Alg7.neg_a33 (x : Alg7) : (-x).a33 = -x.a33 := rfl
@[simp] lemma Alg7.neg_a12 (x : Alg7) : (-x).a12 = -x.a12 := rfl
@[simp] lemma Alg7.neg_a23 (x : Alg7) : (-x).a23 = -x.a23 := rfl
@[simp] lemma Alg7.neg_a13 (x : Alg7) : (-x).a13 = -x.a13 := rfl
@[simp] lemma Alg7.neg_eps (x : Alg7) : (-x).eps = -x.eps := rfl

@[simp] lemma Alg7.sub_a11 (x y : Alg7) : (x - y).a11 = x.a11 - y.a11 := rfl
@[simp] lemma Alg7.sub_a22 (x y : Alg7) : (x - y).a22 = x.a22 - y.a22 := rfl
@[simp] lemma Alg7.sub_a33 (x y : Alg7) : (x - y).a33 = x.a33 - y.a33 := rfl
@[simp] lemma Alg7.sub_a12 (x y : Alg7) : (x - y).a12 = x.a12 - y.a12 := rfl
@[simp] lemma Alg7.sub_a23 (x y : Alg7) : (x - y).a23 = x.a23 - y.a23 := rfl
@[simp] lemma Alg7.sub_a13 (x y : Alg7) : (x - y).a13 = x.a13 - y.a13 := rfl
@[simp] lemma Alg7.sub_eps (x y : Alg7) : (x - y).eps = x.eps - y.eps := rfl

@[simp] lemma Alg7.mul_a11 (x y : Alg7) : (x * y).a11 = x.a11 * y.a11 := rfl
@[simp] lemma Alg7.mul_a22 (x y : Alg7) : (x * y).a22 = x.a22 * y.a22 := rfl
@[simp] lemma Alg7.mul_a33 (x y : Alg7) : (x * y).a33 = x.a33 * y.a33 := rfl
@[simp] lemma Alg7.mul_a12 (x y : Alg7) : (x * y).a12 = x.a11 * y.a12 + x.a12 * y.a22 := rfl
@[simp] lemma Alg7.mul_a23 (x y : Alg7) : (x * y).a23 = x.a22 * y.a23 + x.a23 * y.a33 := rfl
@[simp] lemma Alg7.mul_a13 (x y : Alg7) : (x * y).a13 = x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33 := rfl
@[simp] lemma Alg7.mul_eps (x y : Alg7) : (x * y).eps = x.a33 * y.eps + x.eps * y.a33 := rfl

@[simp] lemma Alg7.smul_a11 (q : ℚ) (x : Alg7) : (q • x).a11 = q * x.a11 := rfl
@[simp] lemma Alg7.smul_a22 (q : ℚ) (x : Alg7) : (q • x).a22 = q * x.a22 := rfl
@[simp] lemma Alg7.smul_a33 (q : ℚ) (x : Alg7) : (q • x).a33 = q * x.a33 := rfl
@[simp] lemma Alg7.smul_a12 (q : ℚ) (x : Alg7) : (q • x).a12 = q * x.a12 := rfl
@[simp] lemma Alg7.smul_a23 (q : ℚ) (x : Alg7) : (q • x).a23 = q * x.a23 := rfl
@[simp] lemma Alg7.smul_a13 (q : ℚ) (x : Alg7) : (q • x).a13 = q * x.a13 := rfl
@[simp] lemma Alg7.smul_eps (q : ℚ) (x : Alg7) : (q • x).eps = q * x.eps := rfl

instance : Ring Alg7 where
  add_assoc a b c := by apply Alg7.ext <;> simp <;> ring
  zero_add a := by apply Alg7.ext <;> simp
  add_zero a := by apply Alg7.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply Alg7.ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Alg7.ext <;> simp
  sub_eq_add_neg a b := by apply Alg7.ext <;> simp <;> ring
  mul_assoc a b c := by apply Alg7.ext <;> simp <;> ring
  zero_mul a := by apply Alg7.ext <;> simp
  mul_zero a := by apply Alg7.ext <;> simp
  one_mul a := by apply Alg7.ext <;> simp
  mul_one a := by apply Alg7.ext <;> simp
  left_distrib a b c := by apply Alg7.ext <;> simp <;> ring
  right_distrib a b c := by apply Alg7.ext <;> simp <;> ring

instance : Algebra ℚ Alg7 where
  algebraMap :=
    { toFun := fun q => ⟨q, q, q, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply Alg7.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply Alg7.ext <;> simp }
  smul_def' q x := by apply Alg7.ext <;> simp
  commutes' q x := by apply Alg7.ext <;> simp <;> ring

@[simp] lemma Alg7.algMap_a11 (q : ℚ) : (algebraMap ℚ Alg7 q).a11 = q := rfl
@[simp] lemma Alg7.algMap_a22 (q : ℚ) : (algebraMap ℚ Alg7 q).a22 = q := rfl
@[simp] lemma Alg7.algMap_a33 (q : ℚ) : (algebraMap ℚ Alg7 q).a33 = q := rfl
@[simp] lemma Alg7.algMap_a12 (q : ℚ) : (algebraMap ℚ Alg7 q).a12 = 0 := rfl
@[simp] lemma Alg7.algMap_a23 (q : ℚ) : (algebraMap ℚ Alg7 q).a23 = 0 := rfl
@[simp] lemma Alg7.algMap_a13 (q : ℚ) : (algebraMap ℚ Alg7 q).a13 = 0 := rfl
@[simp] lemma Alg7.algMap_eps (q : ℚ) : (algebraMap ℚ Alg7 q).eps = 0 := rfl

def alg7Equiv : Alg7 ≃ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x.a11, x.a22, x.a33, x.a12, x.a23, x.a13, x.eps]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩
  left_inv x := by cases x; rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' q x := by
    funext i
    fin_cases i <;> rfl

instance : FiniteDimensional ℚ Alg7 :=
  alg7Equiv.symm.finiteDimensional

def E11 : Alg7 := ⟨1, 0, 0, 0, 0, 0, 0⟩
def E22 : Alg7 := ⟨0, 1, 0, 0, 0, 0, 0⟩
def E33 : Alg7 := ⟨0, 0, 1, 0, 0, 0, 0⟩
def E12 : Alg7 := ⟨0, 0, 0, 1, 0, 0, 0⟩
def E23 : Alg7 := ⟨0, 0, 0, 0, 1, 0, 0⟩
def E13 : Alg7 := ⟨0, 0, 0, 0, 0, 1, 0⟩
def Eeps : Alg7 := ⟨0, 0, 0, 0, 0, 0, 1⟩

lemma alg7_connected : IsConnectedAlgebra Alg7 := by
  refine ⟨⟨⟨0, 1, fun h => by
    have h1 := congrArg Alg7.a11 h
    norm_num at h1⟩⟩, ?_⟩
  intro e hcomm hidem
  have h12 := congrArg Alg7.a12 (hcomm E12)
  have h23 := congrArg Alg7.a23 (hcomm E23)
  have h11_12 := congrArg Alg7.a12 (hcomm E11)
  have h11_13 := congrArg Alg7.a13 (hcomm E11)
  have h22_23 := congrArg Alg7.a23 (hcomm E22)
  have hi11 := congrArg Alg7.a11 hidem
  have hieps := congrArg Alg7.eps hidem
  simp [E11, E22, E12, E23] at h12 h23 h11_12 h11_13 h22_23 hi11 hieps
  have hq : e.a11 = 0 ∨ e.a11 = 1 := by
    have : e.a11 * (e.a11 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  rcases hq with h0 | h1
  · left
    have h33 : e.a33 = 0 := by linarith
    have heps : e.eps = 0 := by rw [h33] at hieps; linarith
    apply Alg7.ext <;> simp_all
  · right
    have h33 : e.a33 = 1 := by linarith
    have heps : e.eps = 0 := by rw [h33] at hieps; linarith
    apply Alg7.ext <;> simp_all

abbrev AMod : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ Alg7ᵐᵒᵖ

-- Projective modules P1, P2, P3
structure P1T where
  x11 : ℚ
  x12 : ℚ
  x13 : ℚ

lemma P1T.ext {p q : P1T} (h1 : p.x11 = q.x11) (h2 : p.x12 = q.x12) (h3 : p.x13 = q.x13) :
    p = q := by
  cases p; cases q; simp_all

instance : Zero P1T := ⟨⟨0, 0, 0⟩⟩
instance : Add P1T := ⟨fun p q => ⟨p.x11 + q.x11, p.x12 + q.x12, p.x13 + q.x13⟩⟩
instance : Neg P1T := ⟨fun p => ⟨-p.x11, -p.x12, -p.x13⟩⟩
instance : Sub P1T := ⟨fun p q => ⟨p.x11 - q.x11, p.x12 - q.x12, p.x13 - q.x13⟩⟩
instance : SMul Alg7ᵐᵒᵖ P1T := ⟨fun a p =>
  let b := MulOpposite.unop a
  ⟨p.x11 * b.a11,
   p.x11 * b.a12 + p.x12 * b.a22,
   p.x11 * b.a13 + p.x12 * b.a23 + p.x13 * b.a33⟩⟩

@[simp] lemma P1T.zero_x11 : (0 : P1T).x11 = 0 := rfl
@[simp] lemma P1T.zero_x12 : (0 : P1T).x12 = 0 := rfl
@[simp] lemma P1T.zero_x13 : (0 : P1T).x13 = 0 := rfl
@[simp] lemma P1T.add_x11 (p q : P1T) : (p + q).x11 = p.x11 + q.x11 := rfl
@[simp] lemma P1T.add_x12 (p q : P1T) : (p + q).x12 = p.x12 + q.x12 := rfl
@[simp] lemma P1T.add_x13 (p q : P1T) : (p + q).x13 = p.x13 + q.x13 := rfl
@[simp] lemma P1T.neg_x11 (p : P1T) : (-p).x11 = -p.x11 := rfl
@[simp] lemma P1T.neg_x12 (p : P1T) : (-p).x12 = -p.x12 := rfl
@[simp] lemma P1T.neg_x13 (p : P1T) : (-p).x13 = -p.x13 := rfl
@[simp] lemma P1T.sub_x11 (p q : P1T) : (p - q).x11 = p.x11 - q.x11 := rfl
@[simp] lemma P1T.sub_x12 (p q : P1T) : (p - q).x12 = p.x12 - q.x12 := rfl
@[simp] lemma P1T.sub_x13 (p q : P1T) : (p - q).x13 = p.x13 - q.x13 := rfl
@[simp] lemma P1T.smul_x11 (a : Alg7ᵐᵒᵖ) (p : P1T) :
    (a • p).x11 = p.x11 * (MulOpposite.unop a).a11 := rfl
@[simp] lemma P1T.smul_x12 (a : Alg7ᵐᵒᵖ) (p : P1T) :
    (a • p).x12 = p.x11 * (MulOpposite.unop a).a12 + p.x12 * (MulOpposite.unop a).a22 := rfl
@[simp] lemma P1T.smul_x13 (a : Alg7ᵐᵒᵖ) (p : P1T) :
    (a • p).x13 = p.x11 * (MulOpposite.unop a).a13 + p.x12 * (MulOpposite.unop a).a23 +
      p.x13 * (MulOpposite.unop a).a33 := rfl

instance : AddCommGroup P1T where
  add_assoc a b c := by apply P1T.ext <;> simp <;> ring
  zero_add a := by apply P1T.ext <;> simp
  add_zero a := by apply P1T.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply P1T.ext <;> simp
  sub_eq_add_neg a b := by apply P1T.ext <;> simp <;> ring
  add_comm a b := by apply P1T.ext <;> simp <;> ring

instance : Module Alg7ᵐᵒᵖ P1T where
  one_smul p := by apply P1T.ext <;> simp
  mul_smul a b p := by apply P1T.ext <;> simp <;> ring
  smul_zero a := by apply P1T.ext <;> simp
  smul_add a p q := by apply P1T.ext <;> simp <;> ring
  add_smul a b p := by apply P1T.ext <;> simp <;> ring
  zero_smul p := by apply P1T.ext <;> simp

structure P2T where
  x22 : ℚ
  x23 : ℚ

lemma P2T.ext {p q : P2T} (h1 : p.x22 = q.x22) (h2 : p.x23 = q.x23) : p = q := by
  cases p; cases q; simp_all

instance : Zero P2T := ⟨⟨0, 0⟩⟩
instance : Add P2T := ⟨fun p q => ⟨p.x22 + q.x22, p.x23 + q.x23⟩⟩
instance : Neg P2T := ⟨fun p => ⟨-p.x22, -p.x23⟩⟩
instance : Sub P2T := ⟨fun p q => ⟨p.x22 - q.x22, p.x23 - q.x23⟩⟩
instance : SMul Alg7ᵐᵒᵖ P2T := ⟨fun a p =>
  let b := MulOpposite.unop a
  ⟨p.x22 * b.a22, p.x22 * b.a23 + p.x23 * b.a33⟩⟩

@[simp] lemma P2T.zero_x22 : (0 : P2T).x22 = 0 := rfl
@[simp] lemma P2T.zero_x23 : (0 : P2T).x23 = 0 := rfl
@[simp] lemma P2T.add_x22 (p q : P2T) : (p + q).x22 = p.x22 + q.x22 := rfl
@[simp] lemma P2T.add_x23 (p q : P2T) : (p + q).x23 = p.x23 + q.x23 := rfl
@[simp] lemma P2T.neg_x22 (p : P2T) : (-p).x22 = -p.x22 := rfl
@[simp] lemma P2T.neg_x23 (p : P2T) : (-p).x23 = -p.x23 := rfl
@[simp] lemma P2T.sub_x22 (p q : P2T) : (p - q).x22 = p.x22 - q.x22 := rfl
@[simp] lemma P2T.sub_x23 (p q : P2T) : (p - q).x23 = p.x23 - q.x23 := rfl
@[simp] lemma P2T.smul_x22 (a : Alg7ᵐᵒᵖ) (p : P2T) :
    (a • p).x22 = p.x22 * (MulOpposite.unop a).a22 := rfl
@[simp] lemma P2T.smul_x23 (a : Alg7ᵐᵒᵖ) (p : P2T) :
    (a • p).x23 = p.x22 * (MulOpposite.unop a).a23 + p.x23 * (MulOpposite.unop a).a33 := rfl

instance : AddCommGroup P2T where
  add_assoc a b c := by apply P2T.ext <;> simp <;> ring
  zero_add a := by apply P2T.ext <;> simp
  add_zero a := by apply P2T.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply P2T.ext <;> simp
  sub_eq_add_neg a b := by apply P2T.ext <;> simp <;> ring
  add_comm a b := by apply P2T.ext <;> simp <;> ring

instance : Module Alg7ᵐᵒᵖ P2T where
  one_smul p := by apply P2T.ext <;> simp
  mul_smul a b p := by apply P2T.ext <;> simp <;> ring
  smul_zero a := by apply P2T.ext <;> simp
  smul_add a p q := by apply P2T.ext <;> simp <;> ring
  add_smul a b p := by apply P2T.ext <;> simp <;> ring
  zero_smul p := by apply P2T.ext <;> simp

structure P3T where
  x33 : ℚ
  xeps : ℚ

lemma P3T.ext {p q : P3T} (h1 : p.x33 = q.x33) (h2 : p.xeps = q.xeps) : p = q := by
  cases p; cases q; simp_all

instance : Zero P3T := ⟨⟨0, 0⟩⟩
instance : Add P3T := ⟨fun p q => ⟨p.x33 + q.x33, p.xeps + q.xeps⟩⟩
instance : Neg P3T := ⟨fun p => ⟨-p.x33, -p.xeps⟩⟩
instance : Sub P3T := ⟨fun p q => ⟨p.x33 - q.x33, p.xeps - q.xeps⟩⟩
instance : SMul Alg7ᵐᵒᵖ P3T := ⟨fun a p =>
  let b := MulOpposite.unop a
  ⟨p.x33 * b.a33, p.x33 * b.eps + p.xeps * b.a33⟩⟩

@[simp] lemma P3T.zero_x33 : (0 : P3T).x33 = 0 := rfl
@[simp] lemma P3T.zero_xeps : (0 : P3T).xeps = 0 := rfl
@[simp] lemma P3T.add_x33 (p q : P3T) : (p + q).x33 = p.x33 + q.x33 := rfl
@[simp] lemma P3T.add_xeps (p q : P3T) : (p + q).xeps = p.xeps + q.xeps := rfl
@[simp] lemma P3T.neg_x33 (p : P3T) : (-p).x33 = -p.x33 := rfl
@[simp] lemma P3T.neg_xeps (p : P3T) : (-p).xeps = -p.xeps := rfl
@[simp] lemma P3T.sub_x33 (p q : P3T) : (p - q).x33 = p.x33 - q.x33 := rfl
@[simp] lemma P3T.sub_xeps (p q : P3T) : (p - q).xeps = p.xeps - q.xeps := rfl
@[simp] lemma P3T.smul_x33 (a : Alg7ᵐᵒᵖ) (p : P3T) :
    (a • p).x33 = p.x33 * (MulOpposite.unop a).a33 := rfl
@[simp] lemma P3T.smul_xeps (a : Alg7ᵐᵒᵖ) (p : P3T) :
    (a • p).xeps = p.x33 * (MulOpposite.unop a).eps + p.xeps * (MulOpposite.unop a).a33 := rfl

instance : AddCommGroup P3T where
  add_assoc a b c := by apply P3T.ext <;> simp <;> ring
  zero_add a := by apply P3T.ext <;> simp
  add_zero a := by apply P3T.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply P3T.ext <;> simp
  sub_eq_add_neg a b := by apply P3T.ext <;> simp <;> ring
  add_comm a b := by apply P3T.ext <;> simp <;> ring

instance : Module Alg7ᵐᵒᵖ P3T where
  one_smul p := by apply P3T.ext <;> simp
  mul_smul a b p := by apply P3T.ext <;> simp <;> ring
  smul_zero a := by apply P3T.ext <;> simp
  smul_add a p q := by apply P3T.ext <;> simp <;> ring
  add_smul a b p := by apply P3T.ext <;> simp <;> ring
  zero_smul p := by apply P3T.ext <;> simp

abbrev P1M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P1T
abbrev P2M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P2T
abbrev P3M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P3T

-- Simple modules S1, S2, S3
structure S1T where
  val : ℚ

structure S2T where
  val : ℚ

structure S3T where
  val : ℚ

lemma S1T.ext {p q : S1T} (h : p.val = q.val) : p = q := by cases p; cases q; simp_all
lemma S2T.ext {p q : S2T} (h : p.val = q.val) : p = q := by cases p; cases q; simp_all
lemma S3T.ext {p q : S3T} (h : p.val = q.val) : p = q := by cases p; cases q; simp_all

instance : Zero S1T := ⟨⟨0⟩⟩
instance : Add S1T := ⟨fun p q => ⟨p.val + q.val⟩⟩
instance : Neg S1T := ⟨fun p => ⟨-p.val⟩⟩
instance : Sub S1T := ⟨fun p q => ⟨p.val - q.val⟩⟩
instance : SMul Alg7ᵐᵒᵖ S1T := ⟨fun a s => ⟨s.val * (MulOpposite.unop a).a11⟩⟩

@[simp] lemma S1T.zero_val : (0 : S1T).val = 0 := rfl
@[simp] lemma S1T.add_val (p q : S1T) : (p + q).val = p.val + q.val := rfl
@[simp] lemma S1T.neg_val (p : S1T) : (-p).val = -p.val := rfl
@[simp] lemma S1T.sub_val (p q : S1T) : (p - q).val = p.val - q.val := rfl
@[simp] lemma S1T.smul_val (a : Alg7ᵐᵒᵖ) (s : S1T) :
    (a • s).val = s.val * (MulOpposite.unop a).a11 := rfl

instance : AddCommGroup S1T where
  add_assoc a b c := by apply S1T.ext; simp; ring
  zero_add a := by apply S1T.ext; simp
  add_zero a := by apply S1T.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply S1T.ext; simp
  sub_eq_add_neg a b := by apply S1T.ext; simp; ring
  add_comm a b := by apply S1T.ext; simp; ring

instance : Module Alg7ᵐᵒᵖ S1T where
  one_smul s := by apply S1T.ext; simp
  mul_smul a b s := by apply S1T.ext; simp; ring
  smul_zero a := by apply S1T.ext; simp
  smul_add a s t := by apply S1T.ext; simp; ring
  add_smul a b s := by apply S1T.ext; simp; ring
  zero_smul s := by apply S1T.ext; simp

instance : Zero S2T := ⟨⟨0⟩⟩
instance : Add S2T := ⟨fun p q => ⟨p.val + q.val⟩⟩
instance : Neg S2T := ⟨fun p => ⟨-p.val⟩⟩
instance : Sub S2T := ⟨fun p q => ⟨p.val - q.val⟩⟩
instance : SMul Alg7ᵐᵒᵖ S2T := ⟨fun a s => ⟨s.val * (MulOpposite.unop a).a22⟩⟩

@[simp] lemma S2T.zero_val : (0 : S2T).val = 0 := rfl
@[simp] lemma S2T.add_val (p q : S2T) : (p + q).val = p.val + q.val := rfl
@[simp] lemma S2T.neg_val (p : S2T) : (-p).val = -p.val := rfl
@[simp] lemma S2T.sub_val (p q : S2T) : (p - q).val = p.val - q.val := rfl
@[simp] lemma S2T.smul_val (a : Alg7ᵐᵒᵖ) (s : S2T) :
    (a • s).val = s.val * (MulOpposite.unop a).a22 := rfl

instance : AddCommGroup S2T where
  add_assoc a b c := by apply S2T.ext; simp; ring
  zero_add a := by apply S2T.ext; simp
  add_zero a := by apply S2T.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply S2T.ext; simp
  sub_eq_add_neg a b := by apply S2T.ext; simp; ring
  add_comm a b := by apply S2T.ext; simp; ring

instance : Module Alg7ᵐᵒᵖ S2T where
  one_smul s := by apply S2T.ext; simp
  mul_smul a b s := by apply S2T.ext; simp; ring
  smul_zero a := by apply S2T.ext; simp
  smul_add a s t := by apply S2T.ext; simp; ring
  add_smul a b s := by apply S2T.ext; simp; ring
  zero_smul s := by apply S2T.ext; simp

instance : Zero S3T := ⟨⟨0⟩⟩
instance : Add S3T := ⟨fun p q => ⟨p.val + q.val⟩⟩
instance : Neg S3T := ⟨fun p => ⟨-p.val⟩⟩
instance : Sub S3T := ⟨fun p q => ⟨p.val - q.val⟩⟩
instance : SMul Alg7ᵐᵒᵖ S3T := ⟨fun a s => ⟨s.val * (MulOpposite.unop a).a33⟩⟩

@[simp] lemma S3T.zero_val : (0 : S3T).val = 0 := rfl
@[simp] lemma S3T.add_val (p q : S3T) : (p + q).val = p.val + q.val := rfl
@[simp] lemma S3T.neg_val (p : S3T) : (-p).val = -p.val := rfl
@[simp] lemma S3T.sub_val (p q : S3T) : (p - q).val = p.val - q.val := rfl
@[simp] lemma S3T.smul_val (a : Alg7ᵐᵒᵖ) (s : S3T) :
    (a • s).val = s.val * (MulOpposite.unop a).a33 := rfl

instance : AddCommGroup S3T where
  add_assoc a b c := by apply S3T.ext; simp; ring
  zero_add a := by apply S3T.ext; simp
  add_zero a := by apply S3T.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply S3T.ext; simp
  sub_eq_add_neg a b := by apply S3T.ext; simp; ring
  add_comm a b := by apply S3T.ext; simp; ring

instance : Module Alg7ᵐᵒᵖ S3T where
  one_smul s := by apply S3T.ext; simp
  mul_smul a b s := by apply S3T.ext; simp; ring
  smul_zero a := by apply S3T.ext; simp
  smul_add a s t := by apply S3T.ext; simp; ring
  add_smul a b s := by apply S3T.ext; simp; ring
  zero_smul s := by apply S3T.ext; simp

abbrev S1M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S1T
abbrev S2M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S2T
abbrev S3M : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S3T

instance : IsSimpleModule Alg7ᵐᵒᵖ S1M := by
  have : Nontrivial (Submodule Alg7ᵐᵒᵖ S1M) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h1 : (⟨1⟩ : S1T) ∈ (⊥ : Submodule Alg7ᵐᵒᵖ S1M) := by rw [h]; trivial
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg S1T.val h1
    norm_num at h2
  have hord : IsSimpleOrder (Submodule Alg7ᵐᵒᵖ S1M) := ⟨fun N => by
    by_cases hbot : N = ⊥
    · left; exact hbot
    · right
      have hne : ∃ x ∈ N, x ≠ (0 : S1T) := by
        by_contra hall
        push Not at hall
        apply hbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨hall x, fun hx => hx ▸ N.zero_mem⟩
      obtain ⟨⟨q⟩, hqN, hq0⟩ := hne
      have hq : q ≠ 0 := fun h => hq0 (S1T.ext h)
      rw [eq_top_iff]
      intro ⟨r⟩ _
      have hsmul : MulOpposite.op (algebraMap ℚ Alg7 (q⁻¹ * r)) • (⟨q⟩ : S1T) = ⟨r⟩ := by
        apply S1T.ext
        change q * (q⁻¹ * r) = r
        field_simp
      rw [← hsmul]
      exact N.smul_mem _ hqN⟩
  exact @IsSimpleModule.mk _ _ _ _ _ hord

-- Projectivity of AMod, P1M, P2M, P3M
instance : Projective AMod :=
  AMod.projective_of_categoryTheory_projective

def i1 : P1M ⟶ AMod := ModuleCat.ofHom
  { toFun := fun p => MulOpposite.op ⟨p.x11, 0, 0, p.x12, 0, p.x13, 0⟩
    map_add' := fun p q => by apply congrArg MulOpposite.op; apply Alg7.ext <;> simp
    map_smul' := fun a p => by
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
      apply congrArg MulOpposite.op
      apply Alg7.ext <;> simp }

def r1 : AMod ⟶ P1M := ModuleCat.ofHom
  { toFun := fun x => ⟨(MulOpposite.unop x).a11, (MulOpposite.unop x).a12, (MulOpposite.unop x).a13⟩
    map_add' := fun _ _ => by apply P1T.ext <;> rfl
    map_smul' := fun _ _ => by apply P1T.ext <;> rfl }

def retractP1 : Retract P1M AMod where
  i := i1
  r := r1
  retract := by ext p; apply P1T.ext <;> rfl

instance : Projective P1M :=
  projective_iff_hasProjectiveDimensionLT_one.mpr (retractP1.hasProjectiveDimensionLT 1)

def i2 : P2M ⟶ AMod := ModuleCat.ofHom
  { toFun := fun p => MulOpposite.op ⟨0, p.x22, 0, 0, p.x23, 0, 0⟩
    map_add' := fun p q => by apply congrArg MulOpposite.op; apply Alg7.ext <;> simp
    map_smul' := fun a p => by
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
      apply congrArg MulOpposite.op
      apply Alg7.ext <;> simp }

def r2 : AMod ⟶ P2M := ModuleCat.ofHom
  { toFun := fun x => ⟨(MulOpposite.unop x).a22, (MulOpposite.unop x).a23⟩
    map_add' := fun _ _ => by apply P2T.ext <;> rfl
    map_smul' := fun _ _ => by apply P2T.ext <;> rfl }

def retractP2 : Retract P2M AMod where
  i := i2
  r := r2
  retract := by ext p; apply P2T.ext <;> rfl

instance : Projective P2M :=
  projective_iff_hasProjectiveDimensionLT_one.mpr (retractP2.hasProjectiveDimensionLT 1)

def i3 : P3M ⟶ AMod := ModuleCat.ofHom
  { toFun := fun p => MulOpposite.op ⟨0, 0, p.x33, 0, 0, 0, p.xeps⟩
    map_add' := fun p q => by apply congrArg MulOpposite.op; apply Alg7.ext <;> simp
    map_smul' := fun a p => by
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
      apply congrArg MulOpposite.op
      apply Alg7.ext <;> simp }

def r3 : AMod ⟶ P3M := ModuleCat.ofHom
  { toFun := fun x => ⟨(MulOpposite.unop x).a33, (MulOpposite.unop x).eps⟩
    map_add' := fun _ _ => by apply P3T.ext <;> rfl
    map_smul' := fun _ _ => by apply P3T.ext <;> rfl }

def retractP3 : Retract P3M AMod where
  i := i3
  r := r3
  retract := by ext p; apply P3T.ext <;> rfl

instance : Projective P3M :=
  projective_iff_hasProjectiveDimensionLT_one.mpr (retractP3.hasProjectiveDimensionLT 1)

-- Short exact sequences
def f1 : P2M ⟶ P1M := ModuleCat.ofHom
  { toFun := fun p => ⟨0, p.x22, p.x23⟩
    map_add' := fun p q => by apply P1T.ext <;> simp
    map_smul' := fun a p => by apply P1T.ext <;> simp }

def g1 : P1M ⟶ S1M := ModuleCat.ofHom
  { toFun := fun p => ⟨p.x11⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev ses1 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f1 g1 (by ext p; rfl)

lemma ses1_shortExact : ses1.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    have h11 : p.x11 = 0 := congrArg S1T.val hp
    exact ⟨⟨p.x12, p.x13⟩, P1T.ext h11.symm rfl rfl⟩
  mono_f := (ModuleCat.mono_iff_injective f1).mpr fun p q h =>
    P2T.ext (congrArg P1T.x12 h) (congrArg P1T.x13 h)
  epi_g := (ModuleCat.epi_iff_surjective g1).mpr fun s => ⟨⟨s.val, 0, 0⟩, rfl⟩

def f2 : S3M ⟶ P2M := ModuleCat.ofHom
  { toFun := fun s => ⟨0, s.val⟩
    map_add' := fun p q => by apply P2T.ext <;> simp
    map_smul' := fun a p => by apply P2T.ext <;> simp }

def g2 : P2M ⟶ S2M := ModuleCat.ofHom
  { toFun := fun p => ⟨p.x22⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev ses2 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f2 g2 (by ext s; rfl)

lemma ses2_shortExact : ses2.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    have h22 : p.x22 = 0 := congrArg S2T.val hp
    exact ⟨⟨p.x23⟩, P2T.ext h22.symm rfl⟩
  mono_f := (ModuleCat.mono_iff_injective f2).mpr fun p q h =>
    S3T.ext (congrArg P2T.x23 h)
  epi_g := (ModuleCat.epi_iff_surjective g2).mpr fun s => ⟨⟨s.val, 0⟩, rfl⟩

def f3 : S3M ⟶ P3M := ModuleCat.ofHom
  { toFun := fun s => ⟨0, s.val⟩
    map_add' := fun p q => by apply P3T.ext <;> simp
    map_smul' := fun a p => by apply P3T.ext <;> simp }

def g3 : P3M ⟶ S3M := ModuleCat.ofHom
  { toFun := fun p => ⟨p.x33⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev ses3 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f3 g3 (by ext s; rfl)

lemma ses3_shortExact : ses3.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    have h33 : p.x33 = 0 := congrArg S3T.val hp
    exact ⟨⟨p.xeps⟩, P3T.ext h33.symm rfl⟩
  mono_f := (ModuleCat.mono_iff_injective f3).mpr fun p q h =>
    S3T.ext (congrArg P3T.xeps h)
  epi_g := (ModuleCat.epi_iff_surjective g3).mpr fun s => ⟨⟨s.val, 0⟩, rfl⟩

-- Non-projectivity of S1M and S3M
lemma not_projective_S1M : ¬ Projective S1M := by
  intro hP
  have : Epi g1 := ses1_shortExact.epi_g
  let h : S1M ⟶ P1M := Projective.factorThru (𝟙 S1M) g1
  have hh : h ≫ g1 = 𝟙 S1M := Projective.factorThru_comp (𝟙 S1M) g1
  have h1 : (h ⟨1⟩).x11 = 1 := by
    have := congrArg (fun φ : S1M ⟶ S1M => (φ ⟨1⟩).val) hh
    exact this
  have h0 : MulOpposite.op E12 • (⟨1⟩ : S1T) = 0 := by
    apply S1T.ext
    change (1 : ℚ) * 0 = 0
    ring
  have hmap : h (MulOpposite.op E12 • (⟨1⟩ : S1T)) = 0 := by
    rw [h0, map_zero]
  rw [map_smul] at hmap
  have h12 := congrArg P1T.x12 hmap
  change (h ⟨1⟩).x11 * 1 + (h ⟨1⟩).x12 * 0 = 0 at h12
  linarith

lemma not_projective_S3M : ¬ Projective S3M := by
  intro hP
  have : Epi g3 := ses3_shortExact.epi_g
  let h : S3M ⟶ P3M := Projective.factorThru (𝟙 S3M) g3
  have hh : h ≫ g3 = 𝟙 S3M := Projective.factorThru_comp (𝟙 S3M) g3
  have h1 : (h ⟨1⟩).x33 = 1 := by
    have := congrArg (fun φ : S3M ⟶ S3M => (φ ⟨1⟩).val) hh
    exact this
  have h0 : MulOpposite.op Eeps • (⟨1⟩ : S3T) = 0 := by
    apply S3T.ext
    change (1 : ℚ) * 0 = 0
    ring
  have hmap : h (MulOpposite.op Eeps • (⟨1⟩ : S3T)) = 0 := by
    rw [h0, map_zero]
  rw [map_smul] at hmap
  have heps := congrArg P3T.xeps hmap
  change (h ⟨1⟩).x33 * 1 + (h ⟨1⟩).xeps * 0 = 0 at heps
  linarith

-- Projective dimensions
lemma pd_S1M : projectiveDimension S1M = ((1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (projectiveDimension_le_iff S1M 1).mpr
      ((ses1_shortExact.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mp inferInstance))
  · exact (projectiveDimension_ge_iff S1M 1).mpr fun h =>
      not_projective_S1M (projective_iff_hasProjectiveDimensionLT_one.mpr h)

lemma not_pd_le_one_S3M : ¬ projectiveDimension S3M ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  intro h
  have hle : HasProjectiveDimensionLE S3M 1 := (projectiveDimension_le_iff S3M 1).mp h
  have h1 : HasProjectiveDimensionLT S3M 1 :=
    (ses3_shortExact.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).mp hle
  exact not_projective_S3M (projective_iff_hasProjectiveDimensionLT_one.mpr h1)

lemma not_pd_le_one_S2M : ¬ projectiveDimension S2M ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  intro h
  have hle : HasProjectiveDimensionLE S2M 1 := (projectiveDimension_le_iff S2M 1).mp h
  have h1 : HasProjectiveDimensionLT S3M 1 :=
    (ses2_shortExact.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).mp hle
  exact not_projective_S3M (projective_iff_hasProjectiveDimensionLT_one.mpr h1)

-- Classification of simple right Alg7-modules
def IsRad (a : Alg7) : Prop := a.a11 = 0 ∧ a.a22 = 0 ∧ a.a33 = 0

lemma isRad_mul_left (a b : Alg7) (hb : IsRad b) : IsRad (a * b) := by
  rcases hb with ⟨h1, h2, h3⟩
  exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩

lemma isRad_mul_three (a b c : Alg7) (ha : IsRad a) (hb : IsRad b) (hc : IsRad c) :
    a * b * c = 0 := by
  rcases ha with ⟨ha1, ha2, ha3⟩
  rcases hb with ⟨hb1, hb2, hb3⟩
  rcases hc with ⟨hc1, hc2, hc3⟩
  apply Alg7.ext <;> simp [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3]

lemma rad_annihilates_simple (S : ModuleCat.{0} Alg7ᵐᵒᵖ) [hS : IsSimpleModule Alg7ᵐᵒᵖ S]
    (a : Alg7) (ha : IsRad a) (s : S) : MulOpposite.op a • s = 0 := by
  let K : Submodule Alg7ᵐᵒᵖ S :=
    { carrier := {s : S | ∀ j : Alg7, IsRad j → MulOpposite.op j • s = 0}
      zero_mem' := fun j _ => smul_zero _
      add_mem' := fun hx hy j hj => by rw [smul_add, hx j hj, hy j hj, add_zero]
      smul_mem' := fun r s hs j hj => by
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective r
        change MulOpposite.op j • (MulOpposite.op b • s) = 0
        rw [← mul_smul, ← MulOpposite.op_mul]
        exact hs (b * j) (isRad_mul_left b j hj) }
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have : Nontrivial S := hS.nontrivial
    obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
    have hnot0 : s0 ∉ K := by rw [hbot, Submodule.mem_bot]; exact hs0
    simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, not_forall] at hnot0
    obtain ⟨j1, hj1, hs1⟩ := hnot0
    have hnot1 : MulOpposite.op j1 • s0 ∉ K := by rw [hbot, Submodule.mem_bot]; exact hs1
    simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, not_forall] at hnot1
    obtain ⟨j2, hj2, hs2⟩ := hnot1
    have hnot2 : MulOpposite.op j2 • (MulOpposite.op j1 • s0) ∉ K := by
      rw [hbot, Submodule.mem_bot]; exact hs2
    apply hnot2
    intro j3 hj3
    rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← mul_assoc, isRad_mul_three j1 j2 j3 hj1 hj2 hj3, MulOpposite.op_zero, zero_smul]
  have hK_top : K = ⊤ := (eq_bot_or_eq_top K).resolve_left hK_ne_bot
  have hsK : s ∈ K := by rw [hK_top]; trivial
  exact hsK a ha

lemma alg7_decomp (a : Alg7) :
    ∃ j : Alg7, IsRad j ∧
      a = a.a11 • E11 + a.a22 • E22 + a.a33 • E33 + j := by
  refine ⟨⟨0, 0, 0, a.a12, a.a23, a.a13, a.eps⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  apply Alg7.ext <;> simp [E11, E22, E33]

lemma alg7_smul_eq (q : ℚ) (x : Alg7) : q • x = algebraMap ℚ Alg7 q * x := by
  apply Alg7.ext <;> simp [Algebra.smul_def]

lemma simple_iso (S : ModuleCat.{0} Alg7ᵐᵒᵖ) [hS : IsSimpleModule Alg7ᵐᵒᵖ S] :
    Nonempty (S ≅ S1M) ∨ Nonempty (S ≅ S2M) ∨ Nonempty (S ≅ S3M) := by
  have : Nontrivial S := hS.nontrivial
  have hrad := rad_annihilates_simple S
  have hact : ∀ (a : Alg7) (s : S),
      MulOpposite.op a • s =
        MulOpposite.op (algebraMap ℚ Alg7 a.a11 * E11) • s +
        MulOpposite.op (algebraMap ℚ Alg7 a.a22 * E22) • s +
        MulOpposite.op (algebraMap ℚ Alg7 a.a33 * E33) • s := by
    intro a s
    obtain ⟨j, hj, ha⟩ := alg7_decomp a
    conv_lhs => rw [ha]
    rw [alg7_smul_eq, alg7_smul_eq, alg7_smul_eq]
    simp only [MulOpposite.op_add, add_smul, hrad j hj s, add_zero]
  have h11 : E11 * E11 = E11 := by apply Alg7.ext <;> simp [E11]
  have h22 : E22 * E22 = E22 := by apply Alg7.ext <;> simp [E22]
  have h33 : E33 * E33 = E33 := by apply Alg7.ext <;> simp [E33]
  have h12 : E11 * E22 = 0 := by apply Alg7.ext <;> simp [E11, E22]
  have h13 : E11 * E33 = 0 := by apply Alg7.ext <;> simp [E11, E33]
  have h21 : E22 * E11 = 0 := by apply Alg7.ext <;> simp [E11, E22]
  have h23 : E22 * E33 = 0 := by apply Alg7.ext <;> simp [E22, E33]
  have h31 : E33 * E11 = 0 := by apply Alg7.ext <;> simp [E11, E33]
  have h32 : E33 * E22 = 0 := by apply Alg7.ext <;> simp [E22, E33]
  have hsum : E11 + E22 + E33 = 1 := by apply Alg7.ext <;> simp [E11, E22, E33]
  let mkSub : Alg7 → (∀ a : Alg7, IsRad (a * E11 - E11 * a) → True) → True := fun _ _ => trivial
  have hcomm_rad : ∀ (e : Alg7) (a : Alg7),
      (e = E11 ∨ e = E22 ∨ e = E33) → IsRad (a * e - e * a) := by
    intro e a he
    rcases he with rfl | rfl | rfl <;> exact ⟨by simp [E11, E22, E33], by simp [E11, E22, E33], by simp [E11, E22, E33]⟩
  let V : (e : Alg7) → (e = E11 ∨ e = E22 ∨ e = E33) → Submodule Alg7ᵐᵒᵖ S := fun e he =>
    { carrier := {s : S | MulOpposite.op e • s = s}
      zero_mem' := smul_zero _
      add_mem' := fun hx hy => by
        change MulOpposite.op e • _ = _
        rw [smul_add, hx, hy]
      smul_mem' := fun r s hs => by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change MulOpposite.op e • (MulOpposite.op a • s) = MulOpposite.op a • s
        have hdiff : MulOpposite.op (a * e - e * a) • s = 0 := hrad _ (hcomm_rad e a he) s
        rw [MulOpposite.op_sub, sub_smul, sub_eq_zero, MulOpposite.op_mul, MulOpposite.op_mul,
          mul_smul, mul_smul] at hdiff
        rw [hdiff, hs] }
  let V1 := V E11 (Or.inl rfl)
  let V2 := V E22 (Or.inr (Or.inl rfl))
  let V3 := V E33 (Or.inr (Or.inr rfl))
  have htrich : V1 = ⊤ ∨ V2 = ⊤ ∨ V3 = ⊤ := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hV1, hV2, hV3⟩
    have hb1 : V1 = ⊥ := (eq_bot_or_eq_top V1).resolve_right hV1
    have hb2 : V2 = ⊥ := (eq_bot_or_eq_top V2).resolve_right hV2
    have hb3 : V3 = ⊥ := (eq_bot_or_eq_top V3).resolve_right hV3
    obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
    have hs1 : MulOpposite.op E11 • s0 = 0 := by
      have hmem : MulOpposite.op E11 • s0 ∈ V1 := by
        change MulOpposite.op E11 • (MulOpposite.op E11 • s0) = MulOpposite.op E11 • s0
        rw [← mul_smul, ← MulOpposite.op_mul, h11]
      rw [hb1, Submodule.mem_bot] at hmem
      exact hmem
    have hs2 : MulOpposite.op E22 • s0 = 0 := by
      have hmem : MulOpposite.op E22 • s0 ∈ V2 := by
        change MulOpposite.op E22 • (MulOpposite.op E22 • s0) = MulOpposite.op E22 • s0
        rw [← mul_smul, ← MulOpposite.op_mul, h22]
      rw [hb2, Submodule.mem_bot] at hmem
      exact hmem
    have hs3 : MulOpposite.op E33 • s0 = 0 := by
      have hmem : MulOpposite.op E33 • s0 ∈ V3 := by
        change MulOpposite.op E33 • (MulOpposite.op E33 • s0) = MulOpposite.op E33 • s0
        rw [← mul_smul, ← MulOpposite.op_mul, h33]
      rw [hb3, Submodule.mem_bot] at hmem
      exact hmem
    apply hs0
    calc s0 = (1 : Alg7ᵐᵒᵖ) • s0 := (one_smul _ _).symm
      _ = MulOpposite.op (E11 + E22 + E33) • s0 := by rw [hsum]; rfl
      _ = MulOpposite.op E11 • s0 + MulOpposite.op E22 • s0 + MulOpposite.op E33 • s0 := by
          simp [MulOpposite.op_add, add_smul]
      _ = 0 := by rw [hs1, hs2, hs3, add_zero, add_zero]
  obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
  rcases htrich with hV1 | hV2 | hV3
  · left
    have he1 : ∀ s : S, MulOpposite.op E11 • s = s := fun s => by
      have : s ∈ V1 := by rw [hV1]; trivial
      exact this
    have hact1 : ∀ (a : Alg7) (s : S),
        MulOpposite.op a • s = MulOpposite.op (algebraMap ℚ Alg7 a.a11) • s := by
      intro a s
      rw [hact a s]
      have hz2 : MulOpposite.op (algebraMap ℚ Alg7 a.a22 * E22) • s = 0 := by
        rw [← he1 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E11 * (algebraMap ℚ Alg7 a.a22 * E22) = 0 := by
          apply Alg7.ext <;> simp [E11, E22]
        rw [this, MulOpposite.op_zero, zero_smul]
      have hz3 : MulOpposite.op (algebraMap ℚ Alg7 a.a33 * E33) • s = 0 := by
        rw [← he1 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E11 * (algebraMap ℚ Alg7 a.a33 * E33) = 0 := by
          apply Alg7.ext <;> simp [E11, E33]
        rw [this, MulOpposite.op_zero, zero_smul]
      rw [hz2, hz3, add_zero, add_zero]
      rw [← he1 s, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
      congr 2
      apply Alg7.ext <;> simp [E11]
    let φ : S1T →ₗ[Alg7ᵐᵒᵖ] S :=
      { toFun := fun x => MulOpposite.op (algebraMap ℚ Alg7 x.val) • s0
        map_add' := fun x y => by
          change MulOpposite.op (algebraMap ℚ Alg7 (x.val + y.val)) • s0 = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          dsimp
          rw [hact1 a _, ← mul_smul, ← MulOpposite.op_mul, ← map_mul] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        by_contra hne
        have hd : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (S1T.ext h))
        have h0 : MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)) • s0 = 0 := by
          rw [map_sub, MulOpposite.op_sub, sub_smul, sub_eq_zero]
          exact hxy
        apply hs0
        have := congrArg (fun z : S => MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)⁻¹) • z) h0
        simp only [smul_zero, ← mul_smul, ← MulOpposite.op_mul, ← map_mul,
          mul_inv_cancel₀ hd, map_one, MulOpposite.op_one, one_smul] at this
        exact this
      · have hrange_ne : LinearMap.range φ ≠ ⊥ := by
          intro hbot
          have hmem : s0 ∈ LinearMap.range φ := ⟨⟨1⟩, by simp [φ]⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hs0 hmem
        have htop : LinearMap.range φ = ⊤ := (eq_bot_or_eq_top _).resolve_left hrange_ne
        intro s
        have : s ∈ LinearMap.range φ := by rw [htop]; trivial
        exact this
    exact ⟨(LinearEquiv.ofBijective φ hbij).toModuleIso.symm⟩
  · right; left
    have he2 : ∀ s : S, MulOpposite.op E22 • s = s := fun s => by
      have : s ∈ V2 := by rw [hV2]; trivial
      exact this
    have hact2 : ∀ (a : Alg7) (s : S),
        MulOpposite.op a • s = MulOpposite.op (algebraMap ℚ Alg7 a.a22) • s := by
      intro a s
      rw [hact a s]
      have hz1 : MulOpposite.op (algebraMap ℚ Alg7 a.a11 * E11) • s = 0 := by
        rw [← he2 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E22 * (algebraMap ℚ Alg7 a.a11 * E11) = 0 := by
          apply Alg7.ext <;> simp [E11, E22]
        rw [this, MulOpposite.op_zero, zero_smul]
      have hz3 : MulOpposite.op (algebraMap ℚ Alg7 a.a33 * E33) • s = 0 := by
        rw [← he2 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E22 * (algebraMap ℚ Alg7 a.a33 * E33) = 0 := by
          apply Alg7.ext <;> simp [E22, E33]
        rw [this, MulOpposite.op_zero, zero_smul]
      rw [hz1, hz3, zero_add, add_zero]
      rw [← he2 s, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
      congr 2
      apply Alg7.ext <;> simp [E22]
    let φ : S2T →ₗ[Alg7ᵐᵒᵖ] S :=
      { toFun := fun x => MulOpposite.op (algebraMap ℚ Alg7 x.val) • s0
        map_add' := fun x y => by
          change MulOpposite.op (algebraMap ℚ Alg7 (x.val + y.val)) • s0 = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          dsimp
          rw [hact2 a _, ← mul_smul, ← MulOpposite.op_mul, ← map_mul] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        by_contra hne
        have hd : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (S2T.ext h))
        have h0 : MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)) • s0 = 0 := by
          rw [map_sub, MulOpposite.op_sub, sub_smul, sub_eq_zero]
          exact hxy
        apply hs0
        have := congrArg (fun z : S => MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)⁻¹) • z) h0
        simp only [smul_zero, ← mul_smul, ← MulOpposite.op_mul, ← map_mul,
          mul_inv_cancel₀ hd, map_one, MulOpposite.op_one, one_smul] at this
        exact this
      · have hrange_ne : LinearMap.range φ ≠ ⊥ := by
          intro hbot
          have hmem : s0 ∈ LinearMap.range φ := ⟨⟨1⟩, by simp [φ]⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hs0 hmem
        have htop : LinearMap.range φ = ⊤ := (eq_bot_or_eq_top _).resolve_left hrange_ne
        intro s
        have : s ∈ LinearMap.range φ := by rw [htop]; trivial
        exact this
    exact ⟨(LinearEquiv.ofBijective φ hbij).toModuleIso.symm⟩
  · right; right
    have he3 : ∀ s : S, MulOpposite.op E33 • s = s := fun s => by
      have : s ∈ V3 := by rw [hV3]; trivial
      exact this
    have hact3 : ∀ (a : Alg7) (s : S),
        MulOpposite.op a • s = MulOpposite.op (algebraMap ℚ Alg7 a.a33) • s := by
      intro a s
      rw [hact a s]
      have hz1 : MulOpposite.op (algebraMap ℚ Alg7 a.a11 * E11) • s = 0 := by
        rw [← he3 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E33 * (algebraMap ℚ Alg7 a.a11 * E11) = 0 := by
          apply Alg7.ext <;> simp [E11, E33]
        rw [this, MulOpposite.op_zero, zero_smul]
      have hz2 : MulOpposite.op (algebraMap ℚ Alg7 a.a22 * E22) • s = 0 := by
        rw [← he3 s, ← mul_smul, ← MulOpposite.op_mul]
        have : E33 * (algebraMap ℚ Alg7 a.a22 * E22) = 0 := by
          apply Alg7.ext <;> simp [E22, E33]
        rw [this, MulOpposite.op_zero, zero_smul]
      rw [hz1, hz2, zero_add, zero_add]
      rw [← he3 s, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
      congr 2
      apply Alg7.ext <;> simp [E33]
    let φ : S3T →ₗ[Alg7ᵐᵒᵖ] S :=
      { toFun := fun x => MulOpposite.op (algebraMap ℚ Alg7 x.val) • s0
        map_add' := fun x y => by
          change MulOpposite.op (algebraMap ℚ Alg7 (x.val + y.val)) • s0 = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          dsimp
          rw [hact3 a _, ← mul_smul, ← MulOpposite.op_mul, ← map_mul] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        by_contra hne
        have hd : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (S3T.ext h))
        have h0 : MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)) • s0 = 0 := by
          rw [map_sub, MulOpposite.op_sub, sub_smul, sub_eq_zero]
          exact hxy
        apply hs0
        have := congrArg (fun z : S => MulOpposite.op (algebraMap ℚ Alg7 (x.val - y.val)⁻¹) • z) h0
        simp only [smul_zero, ← mul_smul, ← MulOpposite.op_mul, ← map_mul,
          mul_inv_cancel₀ hd, map_one, MulOpposite.op_one, one_smul] at this
        exact this
      · have hrange_ne : LinearMap.range φ ≠ ⊥ := by
          intro hbot
          have hmem : s0 ∈ LinearMap.range φ := ⟨⟨1⟩, by simp [φ]⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hs0 hmem
        have htop : LinearMap.range φ = ⊤ := (eq_bot_or_eq_top _).resolve_left hrange_ne
        intro s
        have : s ∈ LinearMap.range φ := by rw [htop]; trivial
        exact this
    exact ⟨(LinearEquiv.ofBijective φ hbij).toModuleIso.symm⟩

-- Ext^0(S1M, AMod) = 0
lemma ext0_S1M_subsingleton : Subsingleton (Ext.{0} S1M AMod 0) := by
  refine ⟨fun x y => ?_⟩
  apply Ext.homEquiv₀.injective
  have hzero : ∀ φ : S1M ⟶ AMod, φ = 0 := by
    intro φ
    let a := MulOpposite.unop (φ ⟨1⟩)
    have h11 : a * E11 = a := by
      have h1 : MulOpposite.op E11 • (⟨1⟩ : S1T) = ⟨1⟩ := by
        apply S1T.ext; change (1 : ℚ) * 1 = 1; ring
      have h2 := congrArg φ h1
      rw [map_smul] at h2
      exact congrArg MulOpposite.unop h2
    have h12 : a * E12 = 0 := by
      have h1 : MulOpposite.op E12 • (⟨1⟩ : S1T) = 0 := by
        apply S1T.ext; change (1 : ℚ) * 0 = 0; ring
      have h2 := congrArg φ h1
      rw [map_smul, map_zero] at h2
      exact congrArg MulOpposite.unop h2
    have ha0 : a = 0 := by
      have ha11 : a.a11 = 0 := by
        have := congrArg Alg7.a12 h12
        simp [E12] at this
        exact this
      have ha22 : a.a22 = 0 := by have := congrArg Alg7.a22 h11; simp [E11] at this; exact this.symm
      have ha33 : a.a33 = 0 := by have := congrArg Alg7.a33 h11; simp [E11] at this; exact this.symm
      have ha12 : a.a12 = 0 := by have := congrArg Alg7.a12 h11; simp [E11] at this; exact this.symm
      have ha23 : a.a23 = 0 := by have := congrArg Alg7.a23 h11; simp [E11] at this; exact this.symm
      have ha13 : a.a13 = 0 := by have := congrArg Alg7.a13 h11; simp [E11] at this; exact this.symm
      have haeps : a.eps = 0 := by have := congrArg Alg7.eps h11; simp [E11] at this; exact this.symm
      exact Alg7.ext ha11 ha22 ha33 ha12 ha23 ha13 haeps
    ext ⟨q⟩
    have hq : (⟨q⟩ : S1T) = MulOpposite.op (algebraMap ℚ Alg7 q) • ⟨1⟩ := by
      apply S1T.ext; change q = 1 * q; ring
    rw [hq, map_smul]
    change MulOpposite.op (algebraMap ℚ Alg7 q) • MulOpposite.op a = 0
    rw [ha0, MulOpposite.op_zero, smul_zero]
  rw [hzero (Ext.homEquiv₀ x), hzero (Ext.homEquiv₀ y)]

-- Ext^1(S1M, AMod) is a simple left Alg7-module
lemma ext1_S1M_simple :
    @IsSimpleModule Alg7 _ (Ext.{0} S1M AMod 1) _ (extLeftModule S1M 1) := by
  let : Module Alg7 (Ext.{0} S1M AMod 1) := extLeftModule S1M 1
  let v0 : Ext.{0} S1M AMod 1 := ses1_shortExact.extClass.comp (Ext.mk₀ i2) (add_zero 1)
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    obtain ⟨x2, hx2⟩ := Ext.contravariant_sequence_exact₁ ses1_shortExact AMod (Ext.mk₀ i2) (add_zero 1) hv0
    let ψ : P1M ⟶ AMod := Ext.homEquiv₀ x2
    have hψ : f1 ≫ ψ = i2 := by
      apply Ext.homEquiv₀.symm.injective
      simp only [Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]
      simpa [ψ, ses1] using hx2
    have heval := congrArg (fun φ : P2M ⟶ AMod => (MulOpposite.unop (φ ⟨1, 0⟩)).a22) hψ
    have hrel : f1 ⟨1, 0⟩ = MulOpposite.op E12 • (⟨1, 0, 0⟩ : P1T) := by
      apply P1T.ext <;> simp [f1, E12]
    change (MulOpposite.unop (ψ (f1 ⟨1, 0⟩))).a22 = 1 at heval
    rw [hrel, map_smul] at heval
    simp [E12] at heval
  have hspan : ∀ x : Ext.{0} S1M AMod 1, ∃ q : ℚ, x = (algebraMap ℚ Alg7 q) • v0 := by
    intro x
    obtain ⟨x1, hx1⟩ := Ext.contravariant_sequence_exact₃ ses1_shortExact AMod x
      (Ext.eq_zero_of_projective _) (add_zero 1)
    let φ : P2M ⟶ AMod := Ext.homEquiv₀ x1
    have hxφ : ses1_shortExact.extClass.comp (Ext.mk₀ φ) (add_zero 1) = x := by
      simpa [φ] using hx1
    let b : Alg7 := MulOpposite.unop (φ ⟨1, 0⟩)
    have hbE22 : b * E22 = b := by
      have h1 : MulOpposite.op E22 • (⟨1, 0⟩ : P2T) = ⟨1, 0⟩ := by
        apply P2T.ext <;> simp [E22]
      have h2 := congrArg φ h1
      rw [map_smul] at h2
      exact congrArg MulOpposite.unop h2
    have hb11 : b.a11 = 0 := by have := congrArg Alg7.a11 hbE22; simp [E22] at this; exact this.symm
    have hb33 : b.a33 = 0 := by have := congrArg Alg7.a33 hbE22; simp [E22] at this; exact this.symm
    have hb23 : b.a23 = 0 := by have := congrArg Alg7.a23 hbE22; simp [E22] at this; exact this.symm
    have hb13 : b.a13 = 0 := by have := congrArg Alg7.a13 hbE22; simp [E22] at this; exact this.symm
    have hbeps : b.eps = 0 := by have := congrArg Alg7.eps hbE22; simp [E22] at this; exact this.symm
    let q : ℚ := b.a22
    let r : ℚ := b.a12
    let ψ : P1M ⟶ AMod := i1 ≫ leftMulEnd (algebraMap ℚ Alg7 r)
    have hφ_eq : φ = f1 ≫ ψ + i2 ≫ leftMulEnd (algebraMap ℚ Alg7 q) := by
      ext ⟨x22, x23⟩
      have hp : (⟨x22, x23⟩ : P2T) =
          MulOpposite.op (⟨0, x22, 0, 0, x23, 0, 0⟩ : Alg7) • (⟨1, 0⟩ : P2T) := by
        apply P2T.ext <;> simp
      rw [hp, map_smul]
      change MulOpposite.op (b * (⟨0, x22, 0, 0, x23, 0, 0⟩ : Alg7)) = _
      apply congrArg MulOpposite.op
      apply Alg7.ext <;> simp [f1, ψ, i1, i2, leftMulEnd, hb11, hb33, hb23, hb13, hbeps, q, r]
    refine ⟨q, ?_⟩
    rw [← hxφ, hφ_eq, Ext.mk₀_add, Ext.comp_add, ← Ext.mk₀_comp_mk₀ f1 ψ]
    have hterm1 : ses1_shortExact.extClass.comp ((Ext.mk₀ f1).comp (Ext.mk₀ ψ) (zero_add 0)) (add_zero 1) = 0 := by
      exact ses1_shortExact.extClass_comp_assoc (Ext.mk₀ ψ)
    rw [hterm1, zero_add, ← Ext.mk₀_comp_mk₀ i2 (leftMulEnd (algebraMap ℚ Alg7 q))]
    change ses1_shortExact.extClass.comp ((Ext.mk₀ i2).comp (Ext.mk₀ (leftMulEnd (algebraMap ℚ Alg7 q))) (add_zero 0)) (add_zero 1) =
      (ses1_shortExact.extClass.comp (Ext.mk₀ i2) (add_zero 1)).comp (Ext.mk₀ (leftMulEnd (algebraMap ℚ Alg7 q))) (add_zero 1)
    rw [Ext.comp_assoc_of_third_deg_zero]
  have : Nontrivial (Submodule Alg7 (Ext.{0} S1M AMod 1)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h1 : v0 ∈ (⊥ : Submodule Alg7 (Ext.{0} S1M AMod 1)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at h1
    exact hv0_ne h1
  have hord : IsSimpleOrder (Submodule Alg7 (Ext.{0} S1M AMod 1)) := ⟨fun N => by
    by_cases hbot : N = ⊥
    · left; exact hbot
    · right
      have hne : ∃ x ∈ N, x ≠ (0 : Ext.{0} S1M AMod 1) := by
        by_contra hall
        push Not at hall
        apply hbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨hall x, fun hx => hx ▸ N.zero_mem⟩
      obtain ⟨x, hxN, hx0⟩ := hne
      obtain ⟨q, rfl⟩ := hspan x
      have hq : q ≠ 0 := by
        intro hq0
        apply hx0
        rw [hq0, map_zero, zero_smul]
      have hv0N : v0 ∈ N := by
        have := N.smul_mem (algebraMap ℚ Alg7 q⁻¹) hxN
        rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul] at this
        exact this
      rw [eq_top_iff]
      intro y _
      obtain ⟨r, rfl⟩ := hspan y
      exact N.smul_mem _ hv0N⟩
  exact @IsSimpleModule.mk _ _ _ _ _ hord

lemma isNRegular_S1M : IsNRegular Alg7 1 S1M := by
  refine ⟨pd_S1M, ?_, ext1_S1M_simple⟩
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact ext0_S1M_subsingleton

lemma isNRegular_of_iso {S T : ModuleCat.{0} Alg7ᵐᵒᵖ} (e : S ≅ T)
    (hT : IsNRegular Alg7 1 T) : IsNRegular Alg7 1 S := by
  rcases hT with ⟨hpd, hext0, hsimple⟩
  refine ⟨by rw [projectiveDimension_eq_of_iso e, hpd], ?_, ?_⟩
  · intro i hi
    have : Subsingleton (Ext.{0} T AMod i) := hext0 i hi
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ z : Ext.{0} S AMod i, z = 0 := by
      intro z
      have h1 : (Ext.mk₀ e.inv).comp z (zero_add i) = 0 := Subsingleton.elim _ _
      have h2 := congrArg (fun w => (Ext.mk₀ e.hom).comp w (zero_add i)) h1
      simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at h2
      exact h2
    rw [h0 x, h0 y]
  · let : Module Alg7 (Ext.{0} S AMod 1) := extLeftModule S 1
    let : Module Alg7 (Ext.{0} T AMod 1) := extLeftModule T 1
    let : IsSimpleModule Alg7 (Ext.{0} T AMod 1) := hsimple
    let φ : Ext.{0} S AMod 1 ≃ₗ[Alg7] Ext.{0} T AMod 1 :=
      { toFun := fun x => (Ext.mk₀ e.inv).comp x (zero_add 1)
        invFun := fun y => (Ext.mk₀ e.hom).comp y (zero_add 1)
        left_inv := fun x => by
          simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
        right_inv := fun y => by
          simp only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
        map_add' := fun x y => Ext.comp_add _ _ _ _
        map_smul' := fun r x => by
          change (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ (leftMulEnd r)) (add_zero 1)) (zero_add 1) =
            ((Ext.mk₀ e.inv).comp x (zero_add 1)).comp (Ext.mk₀ (leftMulEnd r)) (add_zero 1)
          rw [Ext.comp_assoc_of_third_deg_zero] }
    exact @IsSimpleModule.mk _ _ _ _ _
      ((Submodule.orderIsoMapComap φ).isSimpleOrder_iff.mpr hsimple.toIsSimpleOrder)

end OMA.P_mo_310471

theorem OMA.solution : type_of% @OMA.S_mo_310471.main := by
  intro h
  have h_all := h ℚ OMA.P_mo_310471.Alg7 1 Nat.zero_lt_one
    OMA.P_mo_310471.alg7_connected
    ⟨OMA.P_mo_310471.S1M, inferInstance, OMA.P_mo_310471.pd_S1M⟩
    (fun S hS hpd => by
      let : IsSimpleModule OMA.P_mo_310471.Alg7ᵐᵒᵖ S := hS
      rcases OMA.P_mo_310471.simple_iso S with h1 | h2 | h3
      · obtain ⟨e⟩ := h1
        exact OMA.P_mo_310471.isNRegular_of_iso e OMA.P_mo_310471.isNRegular_S1M
      · obtain ⟨e⟩ := h2
        exfalso
        apply OMA.P_mo_310471.not_pd_le_one_S2M
        rw [← CategoryTheory.projectiveDimension_eq_of_iso e, hpd]
      · obtain ⟨e⟩ := h3
        exfalso
        apply OMA.P_mo_310471.not_pd_le_one_S3M
        rw [← CategoryTheory.projectiveDimension_eq_of_iso e, hpd])
    OMA.P_mo_310471.S3M
  exact OMA.P_mo_310471.not_pd_le_one_S3M h_all
