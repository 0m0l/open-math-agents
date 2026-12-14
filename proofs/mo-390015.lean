import OMAStatements.S_mo_390015

open OMA.S_mo_390015

namespace OMA.P_mo_390015

abbrev Q0 : FiniteQuiver where
  vertexCount := 1
  arrowCount := 6
  source := fun _ => 0
  target := fun _ => 0

abbrev arrA : Q0.Arrow := 0
abbrev arrB : Q0.Arrow := 1
abbrev arrC : Q0.Arrow := 2
abbrev arrP : Q0.Arrow := 3
abbrev arrQ : Q0.Arrow := 4
abbrev arrR : Q0.Arrow := 5

def R0 (t : ℚ) : Relations Q0 where
  pairs :=
    (Finset.univ : Finset (Q0.Arrow × Q0.Arrow)).filter fun p =>
      p ≠ (arrP, arrQ) ∧ p ≠ (arrQ, arrR) ∧ p ≠ (arrA, arrC)
  composable := fun _ _ => rfl
  tails := fun p =>
    if p = (arrA, arrB) then [(1, [arrP, arrQ, arrR])]
    else if p = (arrB, arrA) then [(t, [arrP, arrQ, arrR])]
    else []
  valid := by
    intro p _ x hx
    by_cases h1 : p = (arrA, arrB)
    · simp [h1] at hx
      rcases hx with rfl
      refine ⟨by decide, ?_⟩
      simp [follows, Q0]
    · by_cases h2 : p = (arrB, arrA)
      · simp [h1, h2] at hx
        rcases hx with rfl
        refine ⟨by simp, ?_⟩
        simp [follows, Q0]
      · simp [h1, h2] at hx

structure M (t : ℚ) where
  c1 : ℚ
  ca : ℚ
  cb : ℚ
  cc : ℚ
  cp : ℚ
  cq : ℚ
  cr : ℚ
  cpq : ℚ
  cqr : ℚ
  cac : ℚ
  cz : ℚ

lemma M.ext {t : ℚ} {x y : M t}
    (h1 : x.c1 = y.c1) (ha : x.ca = y.ca) (hb : x.cb = y.cb) (hc : x.cc = y.cc)
    (hp : x.cp = y.cp) (hq : x.cq = y.cq) (hr : x.cr = y.cr)
    (hpq : x.cpq = y.cpq) (hqr : x.cqr = y.cqr) (hac : x.cac = y.cac)
    (hz : x.cz = y.cz) : x = y := by
  cases x
  cases y
  simp_all

instance (t : ℚ) : Zero (M t) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance (t : ℚ) : One (M t) :=
  ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance (t : ℚ) : Add (M t) :=
  ⟨fun x y =>
    ⟨x.c1 + y.c1, x.ca + y.ca, x.cb + y.cb, x.cc + y.cc, x.cp + y.cp, x.cq + y.cq, x.cr + y.cr,
     x.cpq + y.cpq, x.cqr + y.cqr, x.cac + y.cac, x.cz + y.cz⟩⟩

instance (t : ℚ) : Neg (M t) :=
  ⟨fun x =>
    ⟨-x.c1, -x.ca, -x.cb, -x.cc, -x.cp, -x.cq, -x.cr, -x.cpq, -x.cqr, -x.cac, -x.cz⟩⟩

instance (t : ℚ) : Sub (M t) :=
  ⟨fun x y =>
    ⟨x.c1 - y.c1, x.ca - y.ca, x.cb - y.cb, x.cc - y.cc, x.cp - y.cp, x.cq - y.cq, x.cr - y.cr,
     x.cpq - y.cpq, x.cqr - y.cqr, x.cac - y.cac, x.cz - y.cz⟩⟩

instance (t : ℚ) : SMul ℚ (M t) :=
  ⟨fun q x =>
    ⟨q * x.c1, q * x.ca, q * x.cb, q * x.cc, q * x.cp, q * x.cq, q * x.cr,
     q * x.cpq, q * x.cqr, q * x.cac, q * x.cz⟩⟩

instance (t : ℚ) : Mul (M t) :=
  ⟨fun x y =>
    { c1 := x.c1 * y.c1
      ca := x.c1 * y.ca + x.ca * y.c1
      cb := x.c1 * y.cb + x.cb * y.c1
      cc := x.c1 * y.cc + x.cc * y.c1
      cp := x.c1 * y.cp + x.cp * y.c1
      cq := x.c1 * y.cq + x.cq * y.c1
      cr := x.c1 * y.cr + x.cr * y.c1
      cpq := x.c1 * y.cpq + x.cpq * y.c1 + x.cp * y.cq
      cqr := x.c1 * y.cqr + x.cqr * y.c1 + x.cq * y.cr
      cac := x.c1 * y.cac + x.cac * y.c1 + x.ca * y.cc
      cz := x.c1 * y.cz + x.cz * y.c1 + x.ca * y.cb + t * x.cb * y.ca +
        x.cp * y.cqr + x.cpq * y.cr }⟩

@[local simp] lemma M.zero_c1 {t : ℚ} : (0 : M t).c1 = 0 := rfl
@[local simp] lemma M.zero_ca {t : ℚ} : (0 : M t).ca = 0 := rfl
@[local simp] lemma M.zero_cb {t : ℚ} : (0 : M t).cb = 0 := rfl
@[local simp] lemma M.zero_cc {t : ℚ} : (0 : M t).cc = 0 := rfl
@[local simp] lemma M.zero_cp {t : ℚ} : (0 : M t).cp = 0 := rfl
@[local simp] lemma M.zero_cq {t : ℚ} : (0 : M t).cq = 0 := rfl
@[local simp] lemma M.zero_cr {t : ℚ} : (0 : M t).cr = 0 := rfl
@[local simp] lemma M.zero_cpq {t : ℚ} : (0 : M t).cpq = 0 := rfl
@[local simp] lemma M.zero_cqr {t : ℚ} : (0 : M t).cqr = 0 := rfl
@[local simp] lemma M.zero_cac {t : ℚ} : (0 : M t).cac = 0 := rfl
@[local simp] lemma M.zero_cz {t : ℚ} : (0 : M t).cz = 0 := rfl

@[local simp] lemma M.one_c1 {t : ℚ} : (1 : M t).c1 = 1 := rfl
@[local simp] lemma M.one_ca {t : ℚ} : (1 : M t).ca = 0 := rfl
@[local simp] lemma M.one_cb {t : ℚ} : (1 : M t).cb = 0 := rfl
@[local simp] lemma M.one_cc {t : ℚ} : (1 : M t).cc = 0 := rfl
@[local simp] lemma M.one_cp {t : ℚ} : (1 : M t).cp = 0 := rfl
@[local simp] lemma M.one_cq {t : ℚ} : (1 : M t).cq = 0 := rfl
@[local simp] lemma M.one_cr {t : ℚ} : (1 : M t).cr = 0 := rfl
@[local simp] lemma M.one_cpq {t : ℚ} : (1 : M t).cpq = 0 := rfl
@[local simp] lemma M.one_cqr {t : ℚ} : (1 : M t).cqr = 0 := rfl
@[local simp] lemma M.one_cac {t : ℚ} : (1 : M t).cac = 0 := rfl
@[local simp] lemma M.one_cz {t : ℚ} : (1 : M t).cz = 0 := rfl

@[local simp] lemma M.add_c1 {t : ℚ} (x y : M t) : (x + y).c1 = x.c1 + y.c1 := rfl
@[local simp] lemma M.add_ca {t : ℚ} (x y : M t) : (x + y).ca = x.ca + y.ca := rfl
@[local simp] lemma M.add_cb {t : ℚ} (x y : M t) : (x + y).cb = x.cb + y.cb := rfl
@[local simp] lemma M.add_cc {t : ℚ} (x y : M t) : (x + y).cc = x.cc + y.cc := rfl
@[local simp] lemma M.add_cp {t : ℚ} (x y : M t) : (x + y).cp = x.cp + y.cp := rfl
@[local simp] lemma M.add_cq {t : ℚ} (x y : M t) : (x + y).cq = x.cq + y.cq := rfl
@[local simp] lemma M.add_cr {t : ℚ} (x y : M t) : (x + y).cr = x.cr + y.cr := rfl
@[local simp] lemma M.add_cpq {t : ℚ} (x y : M t) : (x + y).cpq = x.cpq + y.cpq := rfl
@[local simp] lemma M.add_cqr {t : ℚ} (x y : M t) : (x + y).cqr = x.cqr + y.cqr := rfl
@[local simp] lemma M.add_cac {t : ℚ} (x y : M t) : (x + y).cac = x.cac + y.cac := rfl
@[local simp] lemma M.add_cz {t : ℚ} (x y : M t) : (x + y).cz = x.cz + y.cz := rfl

@[local simp] lemma M.neg_c1 {t : ℚ} (x : M t) : (-x).c1 = -x.c1 := rfl
@[local simp] lemma M.neg_ca {t : ℚ} (x : M t) : (-x).ca = -x.ca := rfl
@[local simp] lemma M.neg_cb {t : ℚ} (x : M t) : (-x).cb = -x.cb := rfl
@[local simp] lemma M.neg_cc {t : ℚ} (x : M t) : (-x).cc = -x.cc := rfl
@[local simp] lemma M.neg_cp {t : ℚ} (x : M t) : (-x).cp = -x.cp := rfl
@[local simp] lemma M.neg_cq {t : ℚ} (x : M t) : (-x).cq = -x.cq := rfl
@[local simp] lemma M.neg_cr {t : ℚ} (x : M t) : (-x).cr = -x.cr := rfl
@[local simp] lemma M.neg_cpq {t : ℚ} (x : M t) : (-x).cpq = -x.cpq := rfl
@[local simp] lemma M.neg_cqr {t : ℚ} (x : M t) : (-x).cqr = -x.cqr := rfl
@[local simp] lemma M.neg_cac {t : ℚ} (x : M t) : (-x).cac = -x.cac := rfl
@[local simp] lemma M.neg_cz {t : ℚ} (x : M t) : (-x).cz = -x.cz := rfl

@[local simp] lemma M.sub_c1 {t : ℚ} (x y : M t) : (x - y).c1 = x.c1 - y.c1 := rfl
@[local simp] lemma M.sub_ca {t : ℚ} (x y : M t) : (x - y).ca = x.ca - y.ca := rfl
@[local simp] lemma M.sub_cb {t : ℚ} (x y : M t) : (x - y).cb = x.cb - y.cb := rfl
@[local simp] lemma M.sub_cc {t : ℚ} (x y : M t) : (x - y).cc = x.cc - y.cc := rfl
@[local simp] lemma M.sub_cp {t : ℚ} (x y : M t) : (x - y).cp = x.cp - y.cp := rfl
@[local simp] lemma M.sub_cq {t : ℚ} (x y : M t) : (x - y).cq = x.cq - y.cq := rfl
@[local simp] lemma M.sub_cr {t : ℚ} (x y : M t) : (x - y).cr = x.cr - y.cr := rfl
@[local simp] lemma M.sub_cpq {t : ℚ} (x y : M t) : (x - y).cpq = x.cpq - y.cpq := rfl
@[local simp] lemma M.sub_cqr {t : ℚ} (x y : M t) : (x - y).cqr = x.cqr - y.cqr := rfl
@[local simp] lemma M.sub_cac {t : ℚ} (x y : M t) : (x - y).cac = x.cac - y.cac := rfl
@[local simp] lemma M.sub_cz {t : ℚ} (x y : M t) : (x - y).cz = x.cz - y.cz := rfl

@[local simp] lemma M.smul_c1 {t : ℚ} (q : ℚ) (x : M t) : (q • x).c1 = q * x.c1 := rfl
@[local simp] lemma M.smul_ca {t : ℚ} (q : ℚ) (x : M t) : (q • x).ca = q * x.ca := rfl
@[local simp] lemma M.smul_cb {t : ℚ} (q : ℚ) (x : M t) : (q • x).cb = q * x.cb := rfl
@[local simp] lemma M.smul_cc {t : ℚ} (q : ℚ) (x : M t) : (q • x).cc = q * x.cc := rfl
@[local simp] lemma M.smul_cp {t : ℚ} (q : ℚ) (x : M t) : (q • x).cp = q * x.cp := rfl
@[local simp] lemma M.smul_cq {t : ℚ} (q : ℚ) (x : M t) : (q • x).cq = q * x.cq := rfl
@[local simp] lemma M.smul_cr {t : ℚ} (q : ℚ) (x : M t) : (q • x).cr = q * x.cr := rfl
@[local simp] lemma M.smul_cpq {t : ℚ} (q : ℚ) (x : M t) : (q • x).cpq = q * x.cpq := rfl
@[local simp] lemma M.smul_cqr {t : ℚ} (q : ℚ) (x : M t) : (q • x).cqr = q * x.cqr := rfl
@[local simp] lemma M.smul_cac {t : ℚ} (q : ℚ) (x : M t) : (q • x).cac = q * x.cac := rfl
@[local simp] lemma M.smul_cz {t : ℚ} (q : ℚ) (x : M t) : (q • x).cz = q * x.cz := rfl

@[local simp] lemma M.mul_c1 {t : ℚ} (x y : M t) : (x * y).c1 = x.c1 * y.c1 := rfl
@[local simp] lemma M.mul_ca {t : ℚ} (x y : M t) : (x * y).ca = x.c1 * y.ca + x.ca * y.c1 := rfl
@[local simp] lemma M.mul_cb {t : ℚ} (x y : M t) : (x * y).cb = x.c1 * y.cb + x.cb * y.c1 := rfl
@[local simp] lemma M.mul_cc {t : ℚ} (x y : M t) : (x * y).cc = x.c1 * y.cc + x.cc * y.c1 := rfl
@[local simp] lemma M.mul_cp {t : ℚ} (x y : M t) : (x * y).cp = x.c1 * y.cp + x.cp * y.c1 := rfl
@[local simp] lemma M.mul_cq {t : ℚ} (x y : M t) : (x * y).cq = x.c1 * y.cq + x.cq * y.c1 := rfl
@[local simp] lemma M.mul_cr {t : ℚ} (x y : M t) : (x * y).cr = x.c1 * y.cr + x.cr * y.c1 := rfl
@[local simp] lemma M.mul_cpq {t : ℚ} (x y : M t) :
    (x * y).cpq = x.c1 * y.cpq + x.cpq * y.c1 + x.cp * y.cq := rfl
@[local simp] lemma M.mul_cqr {t : ℚ} (x y : M t) :
    (x * y).cqr = x.c1 * y.cqr + x.cqr * y.c1 + x.cq * y.cr := rfl
@[local simp] lemma M.mul_cac {t : ℚ} (x y : M t) :
    (x * y).cac = x.c1 * y.cac + x.cac * y.c1 + x.ca * y.cc := rfl
@[local simp] lemma M.mul_cz {t : ℚ} (x y : M t) :
    (x * y).cz = x.c1 * y.cz + x.cz * y.c1 + x.ca * y.cb + t * x.cb * y.ca +
      x.cp * y.cqr + x.cpq * y.cr := rfl

instance (t : ℚ) : Ring (M t) where
  add_assoc := fun a b c => by apply M.ext <;> simp <;> ring
  zero_add := fun a => by apply M.ext <;> simp
  add_zero := fun a => by apply M.ext <;> simp
  add_comm := fun a b => by apply M.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => by apply M.ext <;> simp
  sub_eq_add_neg := fun a b => by apply M.ext <;> simp <;> ring
  mul_assoc := fun a b c => by apply M.ext <;> simp <;> ring
  zero_mul := fun a => by apply M.ext <;> simp
  mul_zero := fun a => by apply M.ext <;> simp
  one_mul := fun a => by apply M.ext <;> simp
  mul_one := fun a => by apply M.ext <;> simp
  left_distrib := fun a b c => by apply M.ext <;> simp <;> ring
  right_distrib := fun a b c => by apply M.ext <;> simp <;> ring

instance (t : ℚ) : Module ℚ (M t) where
  one_smul := fun a => by apply M.ext <;> simp
  mul_smul := fun r s a => by apply M.ext <;> simp <;> ring
  smul_zero := fun r => by apply M.ext <;> simp
  smul_add := fun r a b => by apply M.ext <;> simp <;> ring
  add_smul := fun r s a => by apply M.ext <;> simp <;> ring
  zero_smul := fun a => by apply M.ext <;> simp

instance (t : ℚ) : Algebra ℚ (M t) where
  algebraMap :=
    { toFun := fun q => q • (1 : M t)
      map_one' := by apply M.ext <;> simp
      map_mul' := fun r s => by apply M.ext <;> simp <;> ring
      map_zero' := by apply M.ext <;> simp
      map_add' := fun r s => by apply M.ext <;> simp }
  commutes' := fun r x => by apply M.ext <;> simp <;> ring
  smul_def' := fun r x => by apply M.ext <;> simp

def M.linearEquiv (t : ℚ) : M t ≃ₗ[ℚ] (Fin 11 → ℚ) where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => x.c1
    | ⟨1, _⟩ => x.ca
    | ⟨2, _⟩ => x.cb
    | ⟨3, _⟩ => x.cc
    | ⟨4, _⟩ => x.cp
    | ⟨5, _⟩ => x.cq
    | ⟨6, _⟩ => x.cr
    | ⟨7, _⟩ => x.cpq
    | ⟨8, _⟩ => x.cqr
    | ⟨9, _⟩ => x.cac
    | ⟨10, _⟩ => x.cz
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10⟩
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' q x := by
    funext i
    fin_cases i <;> rfl
  left_inv x := by
    apply M.ext <;> rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

def mA (t : ℚ) : M t := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def mB (t : ℚ) : M t := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
def mC (t : ℚ) : M t := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def mP (t : ℚ) : M t := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
def mQ (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
def mR (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
def mPQ (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def mQR (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
def mAC (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
def mZ (t : ℚ) : M t := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

def genMap (t : ℚ) : Q0.Vertex ⊕ Q0.Arrow → M t
  | Sum.inl _ => 1
  | Sum.inr ⟨0, _⟩ => mA t
  | Sum.inr ⟨1, _⟩ => mB t
  | Sum.inr ⟨2, _⟩ => mC t
  | Sum.inr ⟨3, _⟩ => mP t
  | Sum.inr ⟨4, _⟩ => mQ t
  | Sum.inr ⟨5, _⟩ => mR t

def freeToModel (t : ℚ) : Q0.Presentation →ₐ[ℚ] M t :=
  FreeAlgebra.lift ℚ (genMap t)

lemma freeToModel_rel (t : ℚ) ⦃x y : Q0.Presentation⦄ (h : Defining Q0 (R0 t) x y) :
    freeToModel t x = freeToModel t y := by
  cases h with
  | unit =>
    simp [freeToModel, vertex, genMap]
  | idem u v =>
    fin_cases u; fin_cases v
    simp [freeToModel, vertex, genMap]
  | left v a =>
    fin_cases v; fin_cases a <;> simp [freeToModel, vertex, arrow, genMap, Q0]
  | right a v =>
    fin_cases a <;> fin_cases v <;> simp [freeToModel, vertex, arrow, genMap, Q0]
  | relation p hp =>
    rcases p with ⟨u, v⟩
    fin_cases u <;> fin_cases v <;>
      first
      | (simp [R0, arrA, arrB, arrC, arrP, arrQ, arrR] at hp; done)
      | (simp [freeToModel, arrow, pathWord, R0, genMap, arrA, arrB, arrC, arrP, arrQ, arrR,
          mA, mB, mC, mP, mQ, mR]
         apply M.ext <;> simp)

def toModel (t : ℚ) : BoundAlgebra Q0 (R0 t) →ₐ[ℚ] M t :=
  RingQuot.liftAlgHom ℚ ⟨freeToModel t, freeToModel_rel t⟩

abbrev mkQ (t : ℚ) : Q0.Presentation →ₐ[ℚ] BoundAlgebra Q0 (R0 t) :=
  RingQuot.mkAlgHom ℚ (Defining Q0 (R0 t))

abbrev qArr (t : ℚ) (a : Q0.Arrow) : BoundAlgebra Q0 (R0 t) :=
  mkQ t (arrow Q0 a)

abbrev qA (t : ℚ) := qArr t arrA
abbrev qB (t : ℚ) := qArr t arrB
abbrev qC (t : ℚ) := qArr t arrC
abbrev qP (t : ℚ) := qArr t arrP
abbrev qQ (t : ℚ) := qArr t arrQ
abbrev qR (t : ℚ) := qArr t arrR

lemma qVert_eq_one (t : ℚ) (v : Q0.Vertex) : mkQ t (vertex Q0 v) = 1 := by
  fin_cases v
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.unit (Q := Q0) (R := R0 t))
  simpa [Q0] using h

lemma qRel_zero (t : ℚ) (u v : Q0.Arrow)
    (hp : (u, v) ≠ (arrP, arrQ) ∧ (u, v) ≠ (arrQ, arrR) ∧ (u, v) ≠ (arrA, arrC))
    (hab : (u, v) ≠ (arrA, arrB)) (hba : (u, v) ≠ (arrB, arrA)) :
    qArr t u * qArr t v = 0 := by
  have hp' : (u, v) ∈ (R0 t).pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have ht' : (R0 t).tails (u, v) = [] := by
    dsimp [R0]
    rw [if_neg hab, if_neg hba]
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.relation (Q := Q0) (R := R0 t) (u, v) hp')
  simpa [qArr, mkQ, ht'] using h

lemma qA_mul_qB (t : ℚ) : qA t * qB t = qP t * qQ t * qR t := by
  have hp : (arrA, arrB) ∈ (R0 t).pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.relation (Q := Q0) (R := R0 t) (arrA, arrB) hp)
  have ht : (R0 t).tails (arrA, arrB) = [(1, [arrP, arrQ, arrR])] := by
    simp [R0]
  rw [ht] at h
  simpa [qA, qB, qP, qQ, qR, qArr, mkQ, pathWord, mul_assoc] using h

lemma qB_mul_qA (t : ℚ) : qB t * qA t = t • (qP t * qQ t * qR t) := by
  have hp : (arrB, arrA) ∈ (R0 t).pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.relation (Q := Q0) (R := R0 t) (arrB, arrA) hp)
  have ht : (R0 t).tails (arrB, arrA) = [(t, [arrP, arrQ, arrR])] := by
    simp [R0, arrA, arrB]
  rw [ht] at h
  simpa [qA, qB, qP, qQ, qR, qArr, mkQ, pathWord, mul_assoc] using h

lemma qP_mul_qQ_mul_qR_mul (t : ℚ) (u : Q0.Arrow) :
    (qP t * qQ t * qR t) * qArr t u = 0 := by
  rw [mul_assoc, mul_assoc]
  have hr : qR t * qArr t u = 0 := by
    fin_cases u <;> exact qRel_zero t arrR _ (by decide) (by decide) (by decide)
  rw [hr, mul_zero, mul_zero]

lemma q_mul_qP (t : ℚ) (u : Q0.Arrow) : qArr t u * qP t = 0 := by
  fin_cases u <;> exact qRel_zero t _ arrP (by decide) (by decide) (by decide)

lemma qR_mul (t : ℚ) (u : Q0.Arrow) : qR t * qArr t u = 0 := by
  fin_cases u <;> exact qRel_zero t arrR _ (by decide) (by decide) (by decide)

lemma qC_mul (t : ℚ) (u : Q0.Arrow) : qC t * qArr t u = 0 := by
  fin_cases u <;> exact qRel_zero t arrC _ (by decide) (by decide) (by decide)

def fromModelFun (t : ℚ) (x : M t) : BoundAlgebra Q0 (R0 t) :=
  x.c1 • 1 + x.ca • qA t + x.cb • qB t + x.cc • qC t + x.cp • qP t + x.cq • qQ t + x.cr • qR t +
  x.cpq • (qP t * qQ t) + x.cqr • (qQ t * qR t) + x.cac • (qA t * qC t) +
  x.cz • (qP t * qQ t * qR t)

lemma fromModelFun_add (t : ℚ) (x y : M t) :
    fromModelFun t (x + y) = fromModelFun t x + fromModelFun t y := by
  simp only [fromModelFun, M.add_c1, M.add_ca, M.add_cb, M.add_cc, M.add_cp, M.add_cq, M.add_cr,
    M.add_cpq, M.add_cqr, M.add_cac, M.add_cz, add_smul]
  abel

lemma fromModelFun_smul (t : ℚ) (q : ℚ) (x : M t) :
    fromModelFun t (q • x) = q • fromModelFun t x := by
  simp only [fromModelFun, M.smul_c1, M.smul_ca, M.smul_cb, M.smul_cc, M.smul_cp, M.smul_cq,
    M.smul_cr, M.smul_cpq, M.smul_cqr, M.smul_cac, M.smul_cz, smul_add, smul_smul]

lemma fromModelFun_mul_qA (t : ℚ) (x : M t) :
    fromModelFun t x * qA t = fromModelFun t (x * mA t) := by
  have hAA : qA t * qA t = 0 := qRel_zero t arrA arrA (by decide) (by decide) (by decide)
  have hCA : qC t * qA t = 0 := qC_mul t arrA
  have hPA : qP t * qA t = 0 := qRel_zero t arrP arrA (by decide) (by decide) (by decide)
  have hQA : qQ t * qA t = 0 := qRel_zero t arrQ arrA (by decide) (by decide) (by decide)
  have hRA : qR t * qA t = 0 := qR_mul t arrA
  simp only [fromModelFun, mA, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [hAA, qB_mul_qA, hCA, hPA, hQA, hRA, mul_assoc (qP t) (qQ t) (qA t), hQA, mul_zero,
    mul_assoc (qQ t) (qR t) (qA t), hRA, mul_zero, mul_assoc (qA t) (qC t) (qA t), hCA, mul_zero,
    qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm t x.cb]

lemma fromModelFun_mul_qB (t : ℚ) (x : M t) :
    fromModelFun t x * qB t = fromModelFun t (x * mB t) := by
  have hBB : qB t * qB t = 0 := qRel_zero t arrB arrB (by decide) (by decide) (by decide)
  have hCB : qC t * qB t = 0 := qC_mul t arrB
  have hPB : qP t * qB t = 0 := qRel_zero t arrP arrB (by decide) (by decide) (by decide)
  have hQB : qQ t * qB t = 0 := qRel_zero t arrQ arrB (by decide) (by decide) (by decide)
  have hRB : qR t * qB t = 0 := qR_mul t arrB
  simp only [fromModelFun, mB, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [qA_mul_qB, hBB, hCB, hPB, hQB, hRB, mul_assoc (qP t) (qQ t) (qB t), hQB, mul_zero,
    mul_assoc (qQ t) (qR t) (qB t), hRB, mul_zero, mul_assoc (qA t) (qC t) (qB t), hCB, mul_zero,
    qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add]

lemma fromModelFun_mul_qC (t : ℚ) (x : M t) :
    fromModelFun t x * qC t = fromModelFun t (x * mC t) := by
  have hBC : qB t * qC t = 0 := qRel_zero t arrB arrC (by decide) (by decide) (by decide)
  have hCC : qC t * qC t = 0 := qC_mul t arrC
  have hPC : qP t * qC t = 0 := qRel_zero t arrP arrC (by decide) (by decide) (by decide)
  have hQC : qQ t * qC t = 0 := qRel_zero t arrQ arrC (by decide) (by decide) (by decide)
  have hRC : qR t * qC t = 0 := qR_mul t arrC
  simp only [fromModelFun, mC, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [hBC, hCC, hPC, hQC, hRC, mul_assoc (qP t) (qQ t) (qC t), hQC, mul_zero,
    mul_assoc (qQ t) (qR t) (qC t), hRC, mul_zero, mul_assoc (qA t) (qC t) (qC t), hCC, mul_zero,
    qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add]

lemma fromModelFun_mul_qP (t : ℚ) (x : M t) :
    fromModelFun t x * qP t = fromModelFun t (x * mP t) := by
  have hAP : qA t * qP t = 0 := q_mul_qP t arrA
  have hBP : qB t * qP t = 0 := q_mul_qP t arrB
  have hCP : qC t * qP t = 0 := q_mul_qP t arrC
  have hPP : qP t * qP t = 0 := q_mul_qP t arrP
  have hQP : qQ t * qP t = 0 := q_mul_qP t arrQ
  have hRP : qR t * qP t = 0 := q_mul_qP t arrR
  simp only [fromModelFun, mP, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [hAP, hBP, hCP, hPP, hQP, hRP, mul_assoc (qP t) (qQ t) (qP t), hQP, mul_zero,
    mul_assoc (qQ t) (qR t) (qP t), hRP, mul_zero, mul_assoc (qA t) (qC t) (qP t), hCP, mul_zero,
    qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add]

lemma fromModelFun_mul_qQ (t : ℚ) (x : M t) :
    fromModelFun t x * qQ t = fromModelFun t (x * mQ t) := by
  have hAQ : qA t * qQ t = 0 := qRel_zero t arrA arrQ (by decide) (by decide) (by decide)
  have hBQ : qB t * qQ t = 0 := qRel_zero t arrB arrQ (by decide) (by decide) (by decide)
  have hCQ : qC t * qQ t = 0 := qC_mul t arrQ
  have hQQ : qQ t * qQ t = 0 := qRel_zero t arrQ arrQ (by decide) (by decide) (by decide)
  have hRQ : qR t * qQ t = 0 := qR_mul t arrQ
  simp only [fromModelFun, mQ, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [hAQ, hBQ, hCQ, hQQ, hRQ, mul_assoc (qP t) (qQ t) (qQ t), hQQ, mul_zero,
    mul_assoc (qQ t) (qR t) (qQ t), hRQ, mul_zero, mul_assoc (qA t) (qC t) (qQ t), hCQ, mul_zero,
    qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add]

lemma fromModelFun_mul_qR (t : ℚ) (x : M t) :
    fromModelFun t x * qR t = fromModelFun t (x * mR t) := by
  have hAR : qA t * qR t = 0 := qRel_zero t arrA arrR (by decide) (by decide) (by decide)
  have hBR : qB t * qR t = 0 := qRel_zero t arrB arrR (by decide) (by decide) (by decide)
  have hCR : qC t * qR t = 0 := qC_mul t arrR
  have hPR : qP t * qR t = 0 := qRel_zero t arrP arrR (by decide) (by decide) (by decide)
  have hRR : qR t * qR t = 0 := qR_mul t arrR
  simp only [fromModelFun, mR, M.mul_c1, M.mul_ca, M.mul_cb, M.mul_cc, M.mul_cp, M.mul_cq,
    M.mul_cr, M.mul_cpq, M.mul_cqr, M.mul_cac, M.mul_cz, add_mul, smul_mul_assoc, one_mul,
    zero_smul, add_zero, zero_add, mul_zero, mul_one]
  rw [hAR, hBR, hCR, hPR, hRR, mul_assoc (qQ t) (qR t) (qR t), hRR, mul_zero,
    mul_assoc (qA t) (qC t) (qR t), hCR, mul_zero, qP_mul_qQ_mul_qR_mul]
  simp only [smul_zero, add_zero, zero_add]

lemma fromModelFun_mul (t : ℚ) (x y : M t) :
    fromModelFun t (x * y) = fromModelFun t x * fromModelFun t y := by
  have hy : y = y.c1 • (1 : M t) + y.ca • mA t + y.cb • mB t + y.cc • mC t + y.cp • mP t +
      y.cq • mQ t + y.cr • mR t + y.cpq • (mP t * mQ t) + y.cqr • (mQ t * mR t) +
      y.cac • (mA t * mC t) + y.cz • (mP t * mQ t * mR t) := by
    apply M.ext <;> simp [mA, mB, mC, mP, mQ, mR]
  have hPQ : fromModelFun t x * (qP t * qQ t) = fromModelFun t (x * (mP t * mQ t)) := by
    rw [← mul_assoc, fromModelFun_mul_qP, fromModelFun_mul_qQ, mul_assoc]
  have hQR : fromModelFun t x * (qQ t * qR t) = fromModelFun t (x * (mQ t * mR t)) := by
    rw [← mul_assoc, fromModelFun_mul_qQ, fromModelFun_mul_qR, mul_assoc]
  have hAC : fromModelFun t x * (qA t * qC t) = fromModelFun t (x * (mA t * mC t)) := by
    rw [← mul_assoc, fromModelFun_mul_qA, fromModelFun_mul_qC, mul_assoc]
  have hZ : fromModelFun t x * (qP t * qQ t * qR t) = fromModelFun t (x * (mP t * mQ t * mR t)) := by
    rw [← mul_assoc, hPQ, fromModelFun_mul_qR, mul_assoc]
  conv_lhs => rw [hy]
  simp only [mul_add, mul_smul_comm, mul_one, fromModelFun_add, fromModelFun_smul]
  conv_rhs => arg 2; rw [fromModelFun]
  simp only [mul_add, mul_smul_comm, mul_one, fromModelFun_mul_qA, fromModelFun_mul_qB,
    fromModelFun_mul_qC, fromModelFun_mul_qP, fromModelFun_mul_qQ, fromModelFun_mul_qR,
    hPQ, hQR, hAC, hZ]

def fromModel (t : ℚ) : M t →ₐ[ℚ] BoundAlgebra Q0 (R0 t) where
  toFun := fromModelFun t
  map_one' := by simp [fromModelFun]
  map_mul' := fromModelFun_mul t
  map_zero' := by simp [fromModelFun]
  map_add' := fromModelFun_add t
  commutes' := fun q => by
    simp [fromModelFun, Algebra.algebraMap_eq_smul_one]

lemma toModel_comp_fromModel (t : ℚ) :
    (toModel t).comp (fromModel t) = AlgHom.id ℚ (M t) := by
  ext x
  apply M.ext <;>
    simp [toModel, fromModel, fromModelFun, qA, qB, qC, qP, qQ, qR, qArr, mkQ,
      freeToModel, arrow, genMap, mA, mB, mC, mP, mQ, mR]

lemma fromModel_comp_toModel (t : ℚ) :
    (fromModel t).comp (toModel t) = AlgHom.id ℚ (BoundAlgebra Q0 (R0 t)) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext s
  rcases s with v | a
  · simp [toModel, fromModel, fromModelFun, freeToModel, genMap]
    exact (qVert_eq_one t v).symm
  · fin_cases a <;>
      simp [toModel, fromModel, fromModelFun, freeToModel, genMap, mA, mB, mC, mP, mQ, mR,
        qA, qB, qC, qP, qQ, qR, qArr, mkQ, arrow]

def equivModel (t : ℚ) : BoundAlgebra Q0 (R0 t) ≃ₐ[ℚ] M t :=
  AlgEquiv.ofAlgHom (toModel t) (fromModel t)
    (toModel_comp_fromModel t) (fromModel_comp_toModel t)

def isJ {t : ℚ} (x : M t) : Prop := x.c1 = 0

def isJ2 {t : ℚ} (x : M t) : Prop :=
  x.c1 = 0 ∧ x.ca = 0 ∧ x.cb = 0 ∧ x.cc = 0 ∧ x.cp = 0 ∧ x.cq = 0 ∧ x.cr = 0

def isJ3 {t : ℚ} (x : M t) : Prop :=
  isJ2 x ∧ x.cpq = 0 ∧ x.cqr = 0 ∧ x.cac = 0

lemma mul_isJ2 {t : ℚ} {x y : M t} (hx : isJ x) (hy : isJ y) : isJ2 (x * y) := by
  simp [isJ, isJ2] at hx hy ⊢
  simp [hx, hy]

lemma mul_isJ3_left {t : ℚ} {x y : M t} (hx : isJ x) (hy : isJ2 y) : isJ3 (x * y) := by
  simp only [isJ] at hx
  rcases hy with ⟨h1, ha, hb, hc, hp, hq, hr⟩
  simp [isJ3, isJ2, hx, h1, ha, hb, hc, hp, hq, hr]

lemma mul_isJ3_zero {t : ℚ} {x y : M t} (hx : isJ x) (hy : isJ3 y) : x * y = 0 := by
  rcases hy with ⟨⟨h1, ha, hb, hc, hp, hq, hr⟩, hpq, hqr, hac⟩
  apply M.ext <;> simp [isJ] at hx <;> simp [hx, h1, ha, hb, hc, hp, hq, hr, hpq, hqr, hac]

lemma freeToModel_pathWord_c1 (t : ℚ) (a : Q0.Arrow) (rest : List Q0.Arrow) :
    isJ (freeToModel t (pathWord Q0 (a :: rest))) := by
  have ha : (freeToModel t (arrow Q0 a)).c1 = 0 := by
    fin_cases a <;> simp [freeToModel, arrow, genMap, mA, mB, mC, mP, mQ, mR]
  simp [isJ, pathWord, ha]

lemma admissible_R0 (t : ℚ) : admissible Q0 (R0 t) := by
  refine ⟨4, by decide, ?_⟩
  intro u v word hlen _
  match word with
  | a :: b :: c :: d :: rest =>
    apply (equivModel t).injective
    rw [map_zero]
    change toModel t (mkQ t (pathWord Q0 (a :: b :: c :: d :: rest))) = 0
    simp only [toModel, mkQ, RingQuot.liftAlgHom_mkAlgHom_apply]
    have ha : isJ (freeToModel t (arrow Q0 a)) := by
      fin_cases a <;> simp [isJ, freeToModel, arrow, genMap, mA, mB, mC, mP, mQ, mR]
    have hb : isJ (freeToModel t (arrow Q0 b)) := by
      fin_cases b <;> simp [isJ, freeToModel, arrow, genMap, mA, mB, mC, mP, mQ, mR]
    have hc : isJ (freeToModel t (arrow Q0 c)) := by
      fin_cases c <;> simp [isJ, freeToModel, arrow, genMap, mA, mB, mC, mP, mQ, mR]
    have hd : isJ (freeToModel t (pathWord Q0 (d :: rest))) :=
      freeToModel_pathWord_c1 t d rest
    have hcd : isJ2 (freeToModel t (arrow Q0 c) * freeToModel t (pathWord Q0 (d :: rest))) :=
      mul_isJ2 hc hd
    have hbcd : isJ3 (freeToModel t (arrow Q0 b) *
        (freeToModel t (arrow Q0 c) * freeToModel t (pathWord Q0 (d :: rest)))) :=
      mul_isJ3_left hb hcd
    have habcd : freeToModel t (arrow Q0 a) *
        (freeToModel t (arrow Q0 b) *
          (freeToModel t (arrow Q0 c) * freeToModel t (pathWord Q0 (d :: rest)))) = 0 :=
      mul_isJ3_zero ha hbcd
    simpa [pathWord] using habcd
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen

lemma finite_boundAlgebra (t : ℚ) : Module.Finite ℚ (BoundAlgebra Q0 (R0 t)) :=
  Module.Finite.equiv ((equivModel t).toLinearEquiv.trans (M.linearEquiv t)).symm

lemma finrank_boundAlgebra (t : ℚ) : Module.finrank ℚ (BoundAlgebra Q0 (R0 t)) = 11 := by
  have e : BoundAlgebra Q0 (R0 t) ≃ₗ[ℚ] (Fin 11 → ℚ) :=
    (equivModel t).toLinearEquiv.trans (M.linearEquiv t)
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun ℚ]

lemma pow_c1 {t : ℚ} (x : M t) : ∀ n : ℕ, (x ^ n).c1 = x.c1 ^ n
  | 0 => by simp
  | n + 1 => by simp [pow_succ, pow_c1 x n]

lemma isJ_iff_isNilpotent {t : ℚ} (x : M t) : isJ x ↔ IsNilpotent x := by
  constructor
  · intro hx
    refine ⟨4, ?_⟩
    have h2 : isJ2 (x * x) := mul_isJ2 hx hx
    have h3 : isJ3 (x * (x * x)) := mul_isJ3_left hx h2
    have h4 : x * (x * (x * x)) = 0 := mul_isJ3_zero hx h3
    simpa [pow_succ, mul_assoc] using h4
  · rintro ⟨n, hn⟩
    have h0 : (x ^ n).c1 = 0 := by rw [hn]; rfl
    rw [pow_c1] at h0
    by_contra hx
    exact pow_ne_zero n hx h0

lemma map_isJ {s t : ℚ} (φ : M s ≃ₐ[ℚ] M t) {x : M s} (hx : isJ x) : isJ (φ x) := by
  rw [isJ_iff_isNilpotent] at hx ⊢
  rcases hx with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [← map_pow, hn, map_zero]

lemma isJ2_add {t : ℚ} {x y : M t} (hx : isJ2 x) (hy : isJ2 y) : isJ2 (x + y) := by
  rcases hx with ⟨h1, ha, hb, hc, hp, hq, hr⟩
  rcases hy with ⟨h1', ha', hb', hc', hp', hq', hr'⟩
  simp [isJ2, h1, ha, hb, hc, hp, hq, hr, h1', ha', hb', hc', hp', hq', hr']

lemma isJ2_smul {t : ℚ} (q : ℚ) {x : M t} (hx : isJ2 x) : isJ2 (q • x) := by
  rcases hx with ⟨h1, ha, hb, hc, hp, hq, hr⟩
  simp [isJ2, h1, ha, hb, hc, hp, hq, hr]

lemma isJ3_smul {t : ℚ} (q : ℚ) {x : M t} (hx : isJ3 x) : isJ3 (q • x) := by
  rcases hx with ⟨h2, hpq, hqr, hac⟩
  refine ⟨isJ2_smul q h2, ?_, ?_, ?_⟩ <;> simp [hpq, hqr, hac]

lemma map_isJ2 {s t : ℚ} (φ : M s ≃ₐ[ℚ] M t) {x : M s} (hx : isJ2 x) : isJ2 (φ x) := by
  rcases hx with ⟨h1, ha, hb, hc, hp, hq, hr⟩
  have hx_eq : x = x.cpq • (mP s * mQ s) + x.cqr • (mQ s * mR s) +
      x.cac • (mA s * mC s) + x.cz • (mA s * mB s) := by
    apply M.ext <;> simp [h1, ha, hb, hc, hp, hq, hr, mA, mB, mC, mP, mQ, mR]
  rw [hx_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_mul, map_mul, map_mul, map_mul]
  refine isJ2_add (isJ2_add (isJ2_add ?_ ?_) ?_) ?_
  · exact isJ2_smul _ (mul_isJ2 (map_isJ φ rfl) (map_isJ φ rfl))
  · exact isJ2_smul _ (mul_isJ2 (map_isJ φ rfl) (map_isJ φ rfl))
  · exact isJ2_smul _ (mul_isJ2 (map_isJ φ rfl) (map_isJ φ rfl))
  · exact isJ2_smul _ (mul_isJ2 (map_isJ φ rfl) (map_isJ φ rfl))

lemma map_isJ3 {s t : ℚ} (φ : M s ≃ₐ[ℚ] M t) {x : M s} (hx : isJ3 x) : isJ3 (φ x) := by
  rcases hx with ⟨⟨h1, ha, hb, hc, hp, hq, hr⟩, hpq, hqr, hac⟩
  have hx_eq : x = x.cz • (mP s * (mQ s * mR s)) := by
    apply M.ext <;> simp [h1, ha, hb, hc, hp, hq, hr, hpq, hqr, hac, mP, mQ, mR]
  rw [hx_eq, map_smul, map_mul, map_mul]
  exact isJ3_smul _ (mul_isJ3_left (map_isJ φ rfl) (mul_isJ2 (map_isJ φ rfl) (map_isJ φ rfl)))

lemma model_iso_eq {s t : ℚ} (φ : M s ≃ₐ[ℚ] M t) : s = t := by
  let X := φ (mA s)
  let Y := φ (mB s)
  let Z := φ (mZ s)
  have hX1 : X.c1 = 0 := map_isJ φ rfl
  have hY1 : Y.c1 = 0 := map_isJ φ rfl
  have hZ3 : isJ3 Z := map_isJ3 φ (by simp [isJ3, isJ2, mZ])
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hmZ : mZ s = 0 := φ.injective (by simpa [Z] using h0)
    have : (1 : ℚ) = 0 := congr_arg M.cz hmZ
    norm_num at this
  have hZcz : Z.cz ≠ 0 := by
    intro h0
    apply hZ_ne
    rcases hZ3 with ⟨⟨h1, ha, hb, hc, hp, hq, hr⟩, hpq, hqr, hac⟩
    apply M.ext <;> simp [h1, ha, hb, hc, hp, hq, hr, hpq, hqr, hac, h0]
  have hQR_J2 : isJ2 (φ.symm (mQR t)) := map_isJ2 φ.symm (by simp [isJ2, mQR])
  have hPQ_J2 : isJ2 (φ.symm (mPQ t)) := map_isJ2 φ.symm (by simp [isJ2, mPQ])
  have hXp : X.cp = 0 := by
    have hmul : mA s * φ.symm (mQR t) = 0 := by
      rcases hQR_J2 with ⟨h1, ha, hb, hc, hp, hq, hr⟩
      apply M.ext <;> simp [mA, h1, ha, hb, hc, hp, hq, hr]
    have h0 : X * mQR t = 0 := by
      have := congr_arg φ hmul
      simpa [X] using this
    have hz := congr_arg M.cz h0
    simpa [mQR, hX1] using hz
  have hYp : Y.cp = 0 := by
    have hmul : mB s * φ.symm (mQR t) = 0 := by
      rcases hQR_J2 with ⟨h1, ha, hb, hc, hp, hq, hr⟩
      apply M.ext <;> simp [mB, h1, ha, hb, hc, hp, hq, hr]
    have h0 : Y * mQR t = 0 := by
      have := congr_arg φ hmul
      simpa [Y] using this
    have hz := congr_arg M.cz h0
    simpa [mQR, hY1] using hz
  have hXr : X.cr = 0 := by
    have hmul : φ.symm (mPQ t) * mA s = 0 := by
      rcases hPQ_J2 with ⟨h1, ha, hb, hc, hp, hq, hr⟩
      apply M.ext <;> simp [mA, h1, ha, hb, hc, hp, hq, hr]
    have h0 : mPQ t * X = 0 := by
      have := congr_arg φ hmul
      simpa [X] using this
    have hz := congr_arg M.cz h0
    simpa [mPQ, hX1] using hz
  have hYr : Y.cr = 0 := by
    have hmul : φ.symm (mPQ t) * mB s = 0 := by
      rcases hPQ_J2 with ⟨h1, ha, hb, hc, hp, hq, hr⟩
      apply M.ext <;> simp [mB, h1, ha, hb, hc, hp, hq, hr]
    have h0 : mPQ t * Y = 0 := by
      have := congr_arg φ hmul
      simpa [Y] using this
    have hz := congr_arg M.cz h0
    simpa [mPQ, hY1] using hz
  have hYa : Y.ca = 0 := by
    have hC_J : isJ (φ.symm (mC t)) := map_isJ φ.symm rfl
    have hmul : isJ3 (mB s * φ.symm (mC t)) := by
      simp [isJ, isJ3, isJ2, mB] at hC_J ⊢
      simp [hC_J]
    have hYC : isJ3 (Y * mC t) := by
      have := map_isJ3 φ hmul
      simpa [Y] using this
    rcases hYC with ⟨_, _, _, hac⟩
    simpa [mC, hY1] using hac
  have hXY : X * Y = Z := by
    have hab : mA s * mB s = mZ s := by
      apply M.ext <;> simp [mA, mB, mZ]
    have := congr_arg φ hab
    simpa [X, Y, Z] using this
  have hYX : Y * X = s • Z := by
    have hba : mB s * mA s = s • mZ s := by
      apply M.ext <;> simp [mA, mB, mZ]
    have := congr_arg φ hba
    simpa [X, Y, Z] using this
  have h1 : X.ca * Y.cb = Z.cz := by
    have := congr_arg M.cz hXY
    simpa [hX1, hY1, hXp, hXr, hYp, hYr, hYa] using this
  have h2 : t * Y.cb * X.ca = s * Z.cz := by
    have := congr_arg M.cz hYX
    simpa [hX1, hY1, hXp, hXr, hYp, hYr, hYa] using this
  have h3 : t * Z.cz = s * Z.cz := by
    calc t * Z.cz = t * (X.ca * Y.cb) := by rw [← h1]
      _ = t * Y.cb * X.ca := by ring
      _ = s * Z.cz := h2
  exact (mul_right_cancel₀ hZcz h3).symm

end OMA.P_mo_390015

theorem OMA.solution : type_of% @OMA.S_mo_390015.main := by
  refine ⟨OMA.P_mo_390015.Q0, 11, OMA.P_mo_390015.R0, ?_, ?_⟩
  · intro t
    exact ⟨OMA.P_mo_390015.admissible_R0 t,
      OMA.P_mo_390015.finite_boundAlgebra t,
      OMA.P_mo_390015.finrank_boundAlgebra t⟩
  · intro s t ⟨e⟩
    let φ : OMA.P_mo_390015.M s ≃ₐ[ℚ] OMA.P_mo_390015.M t :=
      ((OMA.P_mo_390015.equivModel s).symm.trans e).trans (OMA.P_mo_390015.equivModel t)
    exact OMA.P_mo_390015.model_iso_eq φ
