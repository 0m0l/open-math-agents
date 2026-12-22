import OMAStatements.S_mo_25407
import Mathlib

-- Problem: mo-25407
-- Upstream: https://mathoverflow.net/questions/25407
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_25407
open OMA.S_mo_25407
variable (R : CommRingData) (n : ℕ)

local instance ringData : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.mul_add

lemma fs (f : Fin n → R.Carrier) : finSumR R n f = ∑ i, f i := by
  have aux (k : ℕ) (h : k ≤ n) :
      finSumR.go R n f k h = ∑ i : Fin k, f (Fin.castLE h i) := by
    induction k with
    | zero => simp [finSumR.go]; rfl
    | succ k ih =>
      rw [finSumR.go, ih, Fin.sum_univ_castSucc]
      rfl
  exact aux n le_rfl

abbrev M := Matrix (Fin n) (Fin n) R.Carrier
lemma mm (A B : Mat R n) : matMul R n A B = (Matrix.of A) * (Matrix.of B) := by
  funext i j
  exact fs R n (fun k => R.mul (A i k) (B k j))
lemma mv (A : Mat R n) (x : Fin n → R.Carrier) :
    matVec R n A x = Matrix.mulVec (Matrix.of A) x := by
  funext i
  exact fs R n _
lemma mo : matOne R n = (1 : M R n) := by
  funext i j
  rw [Matrix.one_apply]
  by_cases h : i = j <;> simp [matOne, h] <;> rfl
lemma rev (A B : Mat R n) (h : matMul R n A B = matOne R n) :
    matMul R n B A = matOne R n := by
  rw [mm, mo] at h ⊢
  exact mul_eq_one_comm.mp (show (Matrix.of A) * (Matrix.of B) = 1 from h)

lemma mz (A : Mat R n) : matMul R n A (matZero R n) = (matZero R n) := by
  rw [mm]
  exact mul_zero (Matrix.of A)
lemma zm (A : Mat R n) : matMul R n (matZero R n) A = (matZero R n) := by
  rw [mm]
  exact zero_mul (Matrix.of A)
lemma mi (A : Mat R n) : matMul R n A (matOne R n) = A := by
  rw [mm, mo]
  exact mul_one (Matrix.of A)
lemma im (A : Mat R n) : matMul R n (matOne R n) A = A := by
  rw [mm, mo]
  exact one_mul (Matrix.of A)
lemma az (A : Mat R n) : matAdd R n A (matZero R n) = A := by
  exact add_zero (Matrix.of A)
lemma za (A : Mat R n) : matAdd R n (matZero R n) A = A := by
  exact zero_add (Matrix.of A)

def corner (A : Mat R n) : BlockMat4 R n :=
  fun i j => if i = 3 ∧ j = 0 then A else matZero R n


lemma wu (A : Mat R n) (i j : Fin 4) : wildU R n A i j =
    if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then matOne R n
    else if i = 3 ∧ j = 1 then A else matZero R n := by
  fin_cases i <;> fin_cases j <;> rfl
lemma wv (B : Mat R n) (i j : Fin 4) : wildV R n B i j =
    if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then matOne R n
    else if i = 3 ∧ j = 2 then B else matZero R n := by
  fin_cases i <;> fin_cases j <;> rfl
lemma uv (A B : Mat R n) :
    bmMul R n (wildU R n A) (wildV R n B) = corner R n (matOne R n) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wu, wv, mz, zm, mi, az, za]


lemma vu (A B : Mat R n) :
    bmMul R n (wildV R n B) (wildU R n A) = corner R n (matOne R n) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wu, wv, mz, zm, mi, az, za]

lemma powU (A : Mat R n) (k : ℕ) :
    bmPow R n (wildU R n A) (k+2) = corner R n (if k = 0 then A else matZero R n) := by
  have base : bmMul R n (bmOne R n) (wildU R n A) = wildU R n A := by
    funext i j
    fin_cases i <;> simp [bmMul, bmOne, im, zm, az, za]
  induction k with
  | zero =>
    rw [bmPow, bmPow, bmPow, base]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wu, mz, zm, mi, az, za]
  | succ k ih =>
    rw [bmPow, ih]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wu, mz, zm, mi, az]

lemma powV (A : Mat R n) (k : ℕ) :
    bmPow R n (wildV R n A) (k+2) = corner R n (if k = 0 then A else matZero R n) := by
  have base : bmMul R n (bmOne R n) (wildV R n A) = wildV R n A := by
    funext i j
    fin_cases i <;> simp [bmMul, bmOne, im, zm, az, za]
  induction k with
  | zero =>
    rw [bmPow, bmPow, bmPow, base]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wv, mz, zm, mi, az, za]
  | succ k ih =>
    rw [bmPow, ih]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [corner, bmMul, wv, mz, zm, mi, az]

def diag (P : Mat R n) : BlockMat4 R n := fun i j => if i = j then P else matZero R n
lemma dd (P T : Mat R n) :
    bmMul R n (diag R n P) (diag R n T) = diag R n (matMul R n P T) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [diag, bmMul, mz, zm, az, za]

lemma liftU (P A C : Mat R n) (h : matMul R n P A = matMul R n C P) :
    bmMul R n (diag R n P) (wildU R n A) = bmMul R n (wildU R n C) (diag R n P) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [diag, bmMul, wu, mz, zm, mi, im, az, za, h]

lemma liftV (P A C : Mat R n) (h : matMul R n P A = matMul R n C P) :
    bmMul R n (diag R n P) (wildV R n A) = bmMul R n (wildV R n C) (diag R n P) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [diag, bmMul, wv, mz, zm, mi, im, az, za, h]

lemma extract (A B C D : Mat R n) (Q : BlockMat4 R n)
    (u : bmMul R n Q (wildU R n A) = bmMul R n (wildU R n C) Q)
    (v : bmMul R n Q (wildV R n B) = bmMul R n (wildV R n D) Q) :
    Q 0 1 = matZero R n ∧ Q 0 2 = matZero R n ∧ Q 0 3 = matZero R n ∧
    Q 1 2 = matZero R n ∧ Q 1 3 = matZero R n ∧ Q 2 1 = matZero R n ∧
    Q 2 3 = matZero R n ∧ Q 1 1 = Q 0 0 ∧ Q 2 2 = Q 0 0 ∧ Q 3 3 = Q 0 0 ∧
    matMul R n (Q 0 0) A = matMul R n C (Q 0 0) ∧
    matMul R n (Q 0 0) B = matMul R n D (Q 0 0) := by
  have u00 := congrFun (congrFun u 0) 0
  have v00 := congrFun (congrFun v 0) 0
  have u02 := congrFun (congrFun u 0) 2
  have v10 := congrFun (congrFun v 1) 0
  have u12 := congrFun (congrFun u 1) 2
  have u20 := congrFun (congrFun u 2) 0
  have u22 := congrFun (congrFun u 2) 2
  have u10 := congrFun (congrFun u 1) 0
  have v20 := congrFun (congrFun v 2) 0
  have u32 := congrFun (congrFun u 3) 2
  have u31 := congrFun (congrFun u 3) 1
  have v32 := congrFun (congrFun v 3) 2
  simp [bmMul, wu, wv, mz, zm, mi, im, az, za] at u00 v00 u02 v10 u12 u20 u22 u10 v20 u32 u31 v32
  simp [v00] at u12
  simp [u10, v20, v10, u20, mz, az, za] at u32 u31 v32
  rw [u32] at u31 v32
  exact ⟨u00, v00, u02, v10, u12, u20, u22, u10, v20, u32, u31, v32⟩


lemma conjPair (A B C D : Mat R n) :
    BlockConj R n (wildU R n A) (wildV R n B) (wildU R n C) (wildV R n D) ↔
    PairConj R n A B C D := by
  constructor
  · rintro ⟨Q, T, _, h, u, v⟩
    obtain ⟨a,b,c,_,_,_,_,_,_,_,p,q⟩ := extract R n A B C D Q u v
    have e := congrFun (congrFun h 0) 0
    simp [bmMul, bmOne, a,b,c,zm,az] at e
    exact ⟨_, _, rev R n _ _ e, e, p, q⟩
  · rintro ⟨P,T,h,g,u,v⟩
    refine ⟨diag R n P, diag R n T, ?_, ?_, liftU R n _ _ _ u, liftV R n _ _ _ v⟩
    · rw [dd,h]; rfl
    · rw [dd,g]; rfl

lemma twice (P : Mat R n) : matAdd R n P P = P ↔ P = matZero R n :=
  add_eq_left (a := Matrix.of P) (b := Matrix.of P)

lemma indec (A B : Mat R n) :
    BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B := by
  constructor
  · intro h P e u v
    have f := h (diag R n P) (by rw [dd,e]) (liftU R n _ _ _ u) (liftV R n _ _ _ v)
    exact f.imp (fun g => congrFun (congrFun g 0) 0) (fun g => congrFun (congrFun g 0) 0)
  · intro h Q e u v
    obtain ⟨a,b,c,d,f,g,i,j,k,l,p,q⟩ := extract R n A B A B Q u v
    have t := congrFun (congrFun e 0) 0
    simp [bmMul,a,b,c,zm,az] at t
    have e10 := congrFun (congrFun e 1) 0
    have e20 := congrFun (congrFun e 2) 0
    have e31 := congrFun (congrFun e 3) 1
    have e32 := congrFun (congrFun e 3) 2
    have e30 := congrFun (congrFun e 3) 0
    simp [bmMul,a,b,d,f,g,i,j,k,l,mz,zm,az,za] at e10 e20 e31 e32 e30
    rcases h _ t p q with z | z
    · left
      simp [z,mz,zm,az,eq_comm (a := matZero R n)] at e10 e20 e31 e32
      simp [z,e10,e20,mz,zm,az,eq_comm (a := matZero R n)] at e30
      funext x y
      fin_cases x <;> fin_cases y <;>
        simp [bmZero,a,b,c,d,f,g,i,j,k,l,z,e10,e20,e31,e32,e30]
    · right
      simp [z,mi,im,twice] at e10 e20 e31 e32
      simp [z,e10,e20,mi,im,mz,az,za,twice] at e30
      funext x y
      fin_cases x <;> fin_cases y <;>
        simp [bmOne,a,b,c,d,f,g,i,j,k,l,z,e10,e20,e31,e32,e30]


lemma entry (A B : Mat R 1) :
    matMul R 1 A B 0 0 = A 0 0 * B 0 0 := by
  rw [mm, Matrix.mul_apply, Fin.sum_univ_one]
  rfl

lemma scalarCancel (P T : Mat R 1) (h : matMul R 1 T P = matOne R 1)
    (x y : R.Carrier) (e : matMul R 1 P (scalarMat R x) = matMul R 1 (scalarMat R y) P) :
    x = y := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun e 0) 0
  rw [entry] at a
  rw [entry, entry] at b
  change T 0 0 * P 0 0 = 1 at a
  change P 0 0 * x = y * P 0 0 at b
  calc
    x = T 0 0 * P 0 0 * x := by rw [a, one_mul]
    _ = y := by rw [mul_assoc, b, mul_comm y, ← mul_assoc, a, one_mul]

lemma splitNode (U V : Mat R n) (hu : matMul R n U V = matZero R n)
    (hv : matMul R n V U = matZero R n)
    (y x z : Fin n → R.Carrier) (hx : y = matVec R n U x) (hz : y = matVec R n V z) :
    matVec R n (matAdd R n U V) y = fun _ => R.zero := by
  rw [mm] at hu hv
  rw [mv] at hx hz ⊢
  change Matrix.mulVec (Matrix.of U + Matrix.of V) y = 0
  change Matrix.of U * Matrix.of V = 0 at hu
  change Matrix.of V * Matrix.of U = 0 at hv
  rw [Matrix.add_mulVec]
  conv_lhs =>
    lhs
    rw [hz, Matrix.mulVec_mulVec, hu, Matrix.zero_mulVec]
  rw [hx, Matrix.mulVec_mulVec, hv, Matrix.zero_mulVec, zero_add]

lemma zeroPow (m : ℕ) (h : 0 < m) : crPow R R.zero m = R.zero := by
  cases m with
  | zero => omega
  | succ k => exact mul_zero (crPow R R.zero k)

lemma rzm (x : R.Carrier) : R.mul R.zero x = R.zero := zero_mul x
lemma rmz (x : R.Carrier) : R.mul x R.zero = R.zero := mul_zero x
lemma rn : R.neg R.zero = R.zero := neg_zero

lemma factor (x y : R.Carrier) :
    R.add (R.mul y y) (R.neg (R.mul x x)) = R.mul (R.add y (R.neg x)) (R.add y x) := by
  change y*y + -(x*x) = (y + -x)*(y+x)
  ring

end OMA.Aux_mo_25407

open OMA.S_mo_25407 OMA.Aux_mo_25407

theorem OMA.solution : type_of% @OMA.S_mo_25407.main := by
  refine ⟨?_, ?_, ?_, conjPair, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ?_, ?_, factor R, ?_⟩
    · simp [nodalCubic, rzm, rn, R.zero_add]
    · simp [nodalCubicDx, rzm, rmz, rn, R.zero_add]
    · simp [nodalCubicDy, rzm, rmz]
    · simp [nodalCubicDz, rzm, rn, R.zero_add]
    · intro m hm x y z h
      simp [thickCubicDx, thickCubicDy, thickCubicDz, h, zeroPow R m (by omega),
        zeroPow R (m-1) (by omega), rmz, rzm]
  · intro R n U V hu hv inj y x z hx hz
    exact inj y (splitNode R n U V hu hv y x z hx hz)
  · intro R n A B
    refine ⟨(uv R n A B).trans (vu R n A B).symm, ?_, ?_, indec R n A B⟩
    · intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m-2, by omega⟩
      rw [powU, powV]
      funext i j
      simp [bmMul, corner, bmZero, mz, zm, az]
    · intro h hn e
      rw [uv] at e
      let i : Fin n := ⟨0, hn⟩
      have t := congrFun (congrFun (congrFun (congrFun e 3) 0) i) i
      exact h (by simpa [corner, bmZero, matOne, matZero] using t)
  · intro R x y z w
    rw [conjPair]
    constructor
    · rintro ⟨P,T,h,_,a,b⟩
      exact ⟨scalarCancel R P T h x z a, scalarCancel R P T h y w b⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨matOne R 1, matOne R 1, im R 1 _, im R 1 _, by rw [im,mi], by rw [im,mi]⟩
  · intro R h x y
    rw [indec]
    intro P e _ _
    have a := congrFun (congrFun e 0) 0
    rw [entry] at a
    rcases h (P 0 0) a with b | b
    · left
      funext i j
      fin_cases i
      fin_cases j
      exact b
    · right
      funext i j
      fin_cases i
      fin_cases j
      exact b

