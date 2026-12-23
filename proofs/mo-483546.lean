import OMAStatements.S_mo_483546

open Polynomial Matrix
open scoped BigOperators

namespace Paraunitary

noncomputable section

def circlePoint (t : ℝ) : ℂ := ((t : ℂ)+Complex.I)/((t : ℂ)-Complex.I)

private theorem top_ne (t : ℝ) : (t : ℂ)+Complex.I ≠ 0 := by
  intro h
  have im := congrArg Complex.im h
  simp at im

private theorem bottom_ne (t : ℝ) : (t : ℂ)-Complex.I ≠ 0 := by
  intro h
  have im := congrArg Complex.im h
  simp at im

theorem circlePoint_mem (t : ℝ) : circlePoint t ∈ unitCircle := by
  change (starRingEnd ℂ) (((t : ℂ)+Complex.I)/((t : ℂ)-Complex.I)) *
    (((t : ℂ)+Complex.I)/((t : ℂ)-Complex.I)) = 1
  have up : (starRingEnd ℂ) ((t : ℂ)+Complex.I) = (t : ℂ)-Complex.I := by
    simp [sub_eq_add_neg]
  have down : (starRingEnd ℂ) ((t : ℂ)-Complex.I) = (t : ℂ)+Complex.I := by
    simp [sub_eq_add_neg]
  rw [map_div₀, up, down]
  field_simp [top_ne t, bottom_ne t]

theorem circlePoint_injective : Function.Injective circlePoint := by
  intro x y h
  have cross := (div_eq_div_iff (bottom_ne x) (bottom_ne y)).1 h
  have im := congrArg Complex.im cross
  simp [Complex.mul_im] at im
  linarith

theorem circle_infinite : unitCircle.Infinite :=
  (Set.infinite_range_of_injective circlePoint_injective).mono
    (Set.range_subset_iff.mpr circlePoint_mem)

@[simp] theorem evalMatrix_mul {n : Type*} [Fintype n] [DecidableEq n]
    (z : ℂ) (A B : Matrix n n ℂ[X]) :
    evalMatrix z (A*B) = evalMatrix z A * evalMatrix z B := by
  apply Matrix.ext
  intro i j
  simp only [evalMatrix, Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]

@[simp] theorem evalMatrix_constMatrix {m n : Type*} (z : ℂ) (A : Matrix m n ℂ) :
    evalMatrix z (constMatrix A) = A := by
  ext i j
  exact eval_C

@[simp] theorem evalMatrix_one {n : Type*} [DecidableEq n] (z : ℂ) :
    evalMatrix z (1 : Matrix n n ℂ[X]) = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i=j <;> simp [evalMatrix, Matrix.one_apply, h]

def reverseEntry (D : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (D+1), monomial (D-k) (star (p.coeff k))

def reverseMatrix {n : Type*} (D : ℕ) (A : Matrix n n ℂ[X]) : Matrix n n ℂ[X] :=
  fun i j => reverseEntry D (A j i)

theorem reverseEntry_eval (D : ℕ) (p : ℂ[X]) (degrees : p.natDegree ≤ D)
    (z : ℂ) (hz : z ∈ unitCircle) : eval z (reverseEntry D p) = z^D * star (eval z p) := by
  have hz' : z * star z = 1 := (mul_comm _ _).trans hz
  have hp (k : ℕ) (hk : k ≤ D) : z^(D-k) = z^D*(star z)^k := by
    have eq := pow_sub_mul_pow z hk
    calc
      z^(D-k) = z^(D-k)*(z*star z)^k := by rw [hz', one_pow, mul_one]
      _ = z^D*(star z)^k := by rw [mul_pow, ← mul_assoc, eq]
  have bound : p.natDegree < D+1 := Nat.lt_succ_of_le degrees
  rw [eval_eq_sum_range' bound z]
  change eval z (reverseEntry D p) =
    z^D * (starRingEnd ℂ) (∑ i ∈ Finset.range (D+1), p.coeff i * z^i)
  rw [map_sum, Finset.mul_sum]
  simp only [reverseEntry, Polynomial.eval_finsetSum, eval_monomial, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hp k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  simp [mul_left_comm]

theorem evalMatrix_reverse {n : Type*} (D : ℕ) (A : Matrix n n ℂ[X])
    (degree : ∀ i j, (A i j).natDegree ≤ D) (z : ℂ) (hz : z ∈ unitCircle) :
    evalMatrix z (reverseMatrix D A) = z^D • (evalMatrix z A)ᴴ := by
  ext i j
  exact reverseEntry_eval D _ (degree j i) z hz

theorem equal_from_circle {m n : Type*} (A B : Matrix m n ℂ[X])
    (h : ∀ z ∈ unitCircle, evalMatrix z A = evalMatrix z B) : A=B := by
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply circle_infinite.mono
  intro z hz
  exact congrFun (congrFun (h z hz) i) j

theorem reverse_product {n : Type*} [Fintype n] [DecidableEq n]
    (D : ℕ) (A : Matrix n n ℂ[X]) (degree : ∀ i j, (A i j).natDegree ≤ D)
    (h : unitaryOnCircle A) :
    A * reverseMatrix D A = (Polynomial.X : ℂ[X])^D • (1 : Matrix n n ℂ[X]) := by
  apply equal_from_circle
  intro z hz
  rw [evalMatrix_mul, evalMatrix_reverse D A degree z hz, Matrix.mul_smul, (h z hz).1]
  apply Matrix.ext
  intro i j
  by_cases hEq : i=j <;> simp [evalMatrix, hEq]


end

end Paraunitary

open Polynomial Matrix
open scoped BigOperators

namespace Paraunitary

noncomputable section

def coefficients {m n : Type*} (D : ℕ) (A : Matrix m n ℂ[X]) : Matrix m n ℂ :=
  fun i j => (A i j).coeff D

theorem reverseEntry_zero (D : ℕ) (p : ℂ[X]) :
    eval 0 (reverseEntry D p) = star (p.coeff D) := by
  simp only [reverseEntry, Polynomial.eval_finsetSum, eval_monomial]
  rw [Finset.sum_eq_single D]
  · simp
  · intro k hk hkd
    have hd : D-k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    simp [zero_pow hd]
  · simp

theorem reverse_at_zero {n : Type*} (D : ℕ) (A : Matrix n n ℂ[X]) :
    evalMatrix 0 (reverseMatrix D A) = (coefficients D A)ᴴ := by
  apply Matrix.ext
  intro i j
  exact reverseEntry_zero D _

theorem maximalDegree_le {n : Type*} [Fintype n] (A : Matrix n n ℂ[X]) (i j : n) :
    (A i j).natDegree ≤ Finset.univ.sup (fun p : n × n => (A p.1 p.2).natDegree) :=
  Finset.le_sup (f := fun p : n × n => (A p.1 p.2).natDegree) (Finset.mem_univ (i,j))

theorem constant_of_invertible_start {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) (invertible : (evalMatrix 0 A).det ≠ 0) :
    A = constMatrix (evalMatrix 1 A) := by
  let D := Finset.univ.sup (fun p : n × n => (A p.1 p.2).natDegree)
  have degree (i j : n) : (A i j).natDegree ≤ D := maximalDegree_le A i j
  have zero : D = 0 := by
    by_contra hD
    have p := congrArg (evalMatrix 0) (reverse_product D A degree h)
    rw [evalMatrix_mul, reverse_at_zero] at p
    have rhs : evalMatrix 0 ((Polynomial.X : ℂ[X])^D • (1 : Matrix n n ℂ[X])) =
        (0 : Matrix n n ℂ) := by
      apply Matrix.ext
      intro i j
      by_cases eq : i=j <;> simp [evalMatrix, eq, zero_pow hD]
    rw [rhs] at p
    have inverse := Matrix.nonsing_inv_mul (evalMatrix 0 A) (isUnit_iff_ne_zero.mpr invertible)
    have zmat := congrArg (fun B => (evalMatrix 0 A)⁻¹ * B) p
    rw [← Matrix.mul_assoc, inverse, Matrix.one_mul, Matrix.mul_zero] at zmat
    have coefficientsZero : coefficients D A = 0 := by
      have rev := congrArg Matrix.conjTranspose zmat
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using rev
    have smaller (i j : n) : (A i j).natDegree < D := by
      by_contra notlt
      have eq : (A i j).natDegree = D := le_antisymm (degree i j) (not_lt.mp notlt)
      have polynomialNe : A i j ≠ 0 := by
        intro hz
        rw [hz, Polynomial.natDegree_zero] at eq
        exact hD eq.symm
      have coeffNe := Polynomial.leadingCoeff_ne_zero.mpr polynomialNe
      rw [← Polynomial.coeff_natDegree, eq] at coeffNe
      exact coeffNe (congrArg (fun B : Matrix n n ℂ => B i j) coefficientsZero)
    have allLess : D ≤ D-1 := by
      apply Finset.sup_le
      intro q _
      have hlt := smaller q.1 q.2
      omega
    omega
  apply Matrix.ext
  intro i j
  have aconst : A i j = Polynomial.C ((A i j).coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero ((degree i j).trans_eq zero)
  change A i j = Polynomial.C (eval 1 (A i j))
  rw [aconst, Polynomial.eval_C]

theorem unit_circle_one : (1 : ℂ) ∈ unitCircle := by simp [unitCircle]

theorem eval_det {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) (A : Matrix n n ℂ[X]) :
    (evalMatrix z A).det = eval z A.det := by
  exact (RingHom.map_det (Polynomial.evalRingHom z) A).symm

theorem determinant_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) : A.det ≠ 0 := by
  have product := congrArg Matrix.det (h 1 unit_circle_one).1
  rw [Matrix.det_mul, Matrix.det_one, eval_det] at product
  intro z
  rw [z, Polynomial.eval_zero, zero_mul] at product
  exact zero_ne_one product

theorem detDegree_zero_constant {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) (degree : A.det.natDegree = 0) :
    A = constMatrix (evalMatrix 1 A) := by
  apply constant_of_invertible_start A h
  rw [eval_det]
  have coeff : A.det = Polynomial.C (A.det.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero degree
  intro evalzero
  have iszero : A.det.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact evalzero
  rw [iszero, Polynomial.C_0] at coeff
  exact determinant_nonzero A h coeff


end

end Paraunitary

open Matrix Polynomial
open scoped BigOperators

namespace Paraunitary

noncomputable section

@[simp] theorem RankOne.proj_mul_self {n : Type*} [Fintype n] (P : RankOne n) :
    P.proj * P.proj = P.proj := by
  simp only [RankOne.proj, Matrix.vecMulVec_mul_vecMulVec, P.normalized, one_smul]

@[simp] theorem RankOne.conjTranspose_proj {n : Type*} [Fintype n] (P : RankOne n) :
    P.projᴴ = P.proj := P.hermitian

theorem rankOne_from_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (singular : A.det = 0) :
    ∃ P : RankOne n, A * P.proj = 0 := by
  obtain ⟨x,nonzero,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let s : ℝ := ∑ i, Complex.normSq (x i)
  have s0 : 0 < s := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! allzero
      exact nonzero (funext allzero)
    exact (Complex.normSq_pos.mpr hi).trans_le
      (Finset.single_le_sum (f:=fun i => Complex.normSq (x i))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  have sNe : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s0.ne'
  let y : n → ℂ := fun i => star (x i) / (s : ℂ)
  have yx : y ⬝ᵥ x = 1 := by
    unfold dotProduct
    calc
      (∑ i, y i * x i) = (∑ i, (Complex.normSq (x i) : ℂ)) / (s : ℂ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.normSq_eq_conj_mul_self]
        dsimp [y]
        ring
      _ = 1 := by
        rw [← Complex.ofReal_sum]
        exact div_self sNe
  have selfAdjoint : (vecMulVec x y)ᴴ = vecMulVec x y := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, y]
    change (starRingEnd ℂ) (x j * ((starRingEnd ℂ) (x i) / (s : ℂ))) = _
    rw [map_mul, map_div₀]
    change star (x j) * (star (star (x i)) / star (s:ℂ)) =
      x i * (star (x j) / (s:ℂ))
    simp only [Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
    ring
  refine ⟨⟨x,y,yx,selfAdjoint⟩, ?_⟩
  dsimp [RankOne.proj]
  rw [Matrix.mul_vecMulVec, kernel]
  apply Matrix.ext
  intro i j
  simp [Matrix.vecMulVec_apply]

def delayAt {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) (z : ℂ) : Matrix n n ℂ :=
  1 - P.proj + z • P.proj

@[simp] theorem eval_delay {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) (z : ℂ) :
    evalMatrix z (delay P) = delayAt P z := by
  apply Matrix.ext
  intro i j
  simp only [delay, evalMatrix, Matrix.map_apply, constMatrix, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    delayAt]

@[simp] theorem delayAt_one {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) :
    delayAt P 1 = 1 := by
  simp [delayAt, sub_add_cancel]

theorem delayAt_mul {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) (x y : ℂ) :
    delayAt P x * delayAt P y = delayAt P (x*y) := by
  have left : (1-P.proj)*P.proj = 0 := by simp [sub_mul]
  have right : P.proj*(1-P.proj) = 0 := by simp [mul_sub]
  have square : (1-P.proj)*(1-P.proj) = 1-P.proj := by
    rw [sub_mul, Matrix.one_mul, right, sub_zero]
  simp only [delayAt, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, left, right,
    square, P.proj_mul_self, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm y x]

theorem conjTranspose_delayAt {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) (z : ℂ) :
    (delayAt P z)ᴴ = delayAt P (star z) := by
  simp [delayAt]

theorem unitaryDelay {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) :
    unitaryOnCircle (delay P) := by
  intro z hz
  have zz : z*star z=1 := (mul_comm _ _).trans hz
  have sz : star z * z = 1 := hz
  constructor
  · rw [eval_delay, conjTranspose_delayAt, delayAt_mul, zz, delayAt_one]
  · rw [eval_delay, conjTranspose_delayAt, delayAt_mul, sz, delayAt_one]

theorem delayAt_det {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) (z : ℂ) :
    (delayAt P z).det = z := by
  let u : n → ℂ := fun i => (z-1)*P.column i
  have prod : Matrix.replicateCol Unit u * Matrix.replicateRow Unit P.row =
      (z-1) • P.proj := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.vecMulVec_apply, RankOne.proj, u, mul_assoc]
  have reform : delayAt P z = 1 + (z-1) • P.proj := by
    simp only [delayAt, sub_smul, one_smul]
    abel
  have dot : P.row ⬝ᵥ u = z-1 := by
    unfold dotProduct
    calc
      (∑ i, P.row i * u i) = (z-1) * (P.row ⬝ᵥ P.column) := by
        rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [u]
        ring
      _ = z-1 := by simp [P.normalized]
  rw [reform, ← prod, Matrix.det_one_add_replicateCol_mul_replicateRow, dot]
  ring

theorem delay_det {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) :
    (delay P).det = (Polynomial.X : ℂ[X]) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply circle_infinite.mono
  intro z _
  change eval z (delay P).det = eval z Polynomial.X
  rw [← eval_det, eval_delay, delayAt_det, Polynomial.eval_X]


end

end Paraunitary

open Matrix Polynomial
open scoped BigOperators

namespace Paraunitary

noncomputable section

def shiftMatrix {m n : Type*} (A : Matrix m n ℂ[X]) : Matrix m n ℂ[X] :=
  A.map Polynomial.divX

def removeDelay {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ[X])
    (P : RankOne n) : Matrix n n ℂ[X] :=
  A * constMatrix (1-P.proj) + shiftMatrix (A*constMatrix P.proj)

theorem circle_nonzero (z : ℂ) (hz : z ∈ unitCircle) : z ≠ 0 := by
  intro h
  simp [unitCircle,h] at hz

theorem circle_inv (z : ℂ) (hz : z ∈ unitCircle) : z⁻¹ = star z := by
  have product : star z * z = 1 := hz
  calc
    z⁻¹ = 1*z⁻¹ := (one_mul _).symm
    _ = (star z*z)*z⁻¹ := by rw [product]
    _ = star z := by rw [mul_assoc, mul_inv_cancel₀ (circle_nonzero z hz), mul_one]

@[simp] theorem evalMatrix_add {m n : Type*} (z : ℂ) (A B : Matrix m n ℂ[X]) :
    evalMatrix z (A+B) = evalMatrix z A + evalMatrix z B := by
  apply Matrix.ext
  intro i j
  exact eval_add

theorem eval_shift {m n : Type*} (A : Matrix m n ℂ[X]) (h0 : evalMatrix 0 A = 0)
    (z : ℂ) (hz : z ≠ 0) :
    evalMatrix z (shiftMatrix A) = z⁻¹ • evalMatrix z A := by
  apply Matrix.ext
  intro i j
  have a0 : (A i j).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact congrArg (fun B : Matrix m n ℂ => B i j) h0
  have shifted := congrArg (eval z) (Polynomial.X_mul_divX_add (A i j))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    a0, add_zero] at shifted
  change eval z ((A i j).divX) = z⁻¹ * eval z (A i j)
  rw [← shifted, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

theorem eval_removeDelay {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ[X])
    (P : RankOne n) (kernel : evalMatrix 0 A * P.proj = 0)
    (z : ℂ) (hz : z ∈ unitCircle) :
    evalMatrix z (removeDelay A P) = evalMatrix z A * delayAt P (star z) := by
  have zero : evalMatrix 0 (A * constMatrix P.proj) = 0 := by simpa using kernel
  simp only [removeDelay, evalMatrix_add, evalMatrix_mul, evalMatrix_constMatrix,
    eval_shift _ zero z (circle_nonzero z hz), circle_inv z hz, delayAt, mul_add,
    Matrix.mul_smul]

theorem unitary_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A*Aᴴ=1 ∧ Aᴴ*A=1) (hB : B*Bᴴ=1 ∧ Bᴴ*B=1) :
    (A*B)*(A*B)ᴴ=1 ∧ (A*B)ᴴ*(A*B)=1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A B Bᴴ,
      hB.1, Matrix.mul_one, hA.1]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ Aᴴ A,
      hA.2, Matrix.mul_one, hB.2]

theorem delay_split {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) (P : RankOne n)
    (kernel : evalMatrix 0 A * P.proj = 0) :
    unitaryOnCircle (removeDelay A P) ∧ removeDelay A P * delay P = A := by
  constructor
  · intro z hz
    rw [eval_removeDelay A P kernel z hz, ← conjTranspose_delayAt]
    have hd := unitaryDelay P z hz
    rw [eval_delay] at hd
    apply unitary_mul _ _ (h z hz)
    simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hd.2 hd.1
  · apply equal_from_circle
    intro z hz
    have cc : star z * z = 1 := hz
    rw [evalMatrix_mul, eval_removeDelay A P kernel z hz, eval_delay,
      Matrix.mul_assoc, delayAt_mul, cc, delayAt_one, Matrix.mul_one]

theorem det_constMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (constMatrix A).det = Polynomial.C A.det :=
  (RingHom.map_det Polynomial.C A).symm

theorem factorization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) :
    ∃ factors : List (RankOne n), factors.length = A.det.natDegree ∧
      A = constMatrix (evalMatrix 1 A) * (factors.map delay).prod := by
  suffices aux : ∀ k (M : Matrix n n ℂ[X]), M.det.natDegree = k → unitaryOnCircle M →
      ∃ factors : List (RankOne n), factors.length = k ∧
        M = constMatrix (evalMatrix 1 M) * (factors.map delay).prod from
    aux _ A rfl h
  intro k
  induction k with
  | zero =>
    intro M degree hM
    refine ⟨[],rfl,?_⟩
    simpa using detDegree_zero_constant M hM degree
  | succ k ih =>
    intro M degree hM
    have singular : (evalMatrix 0 M).det = 0 := by
      by_contra hn
      have constant := constant_of_invertible_start M hM hn
      rw [constant, det_constMatrix, Polynomial.natDegree_C] at degree
      omega
    obtain ⟨P,hP⟩ := rankOne_from_kernel (evalMatrix 0 M) singular
    let B := removeDelay M P
    have hsplit : unitaryOnCircle B ∧ B * delay P = M := delay_split M hM P hP
    have detMul := congrArg Matrix.det hsplit.2
    rw [Matrix.det_mul, delay_det] at detMul
    have degreeB : B.det.natDegree = k := by
      have diff := congrArg Polynomial.natDegree detMul
      rw [Polynomial.natDegree_mul (determinant_nonzero B hsplit.1) Polynomial.X_ne_zero,
        Polynomial.natDegree_X, degree] at diff
      omega
    obtain ⟨factors,len,eq⟩ := ih B degreeB hsplit.1
    have normalized : evalMatrix 1 B = evalMatrix 1 M := by
      have ev := congrArg (evalMatrix 1) hsplit.2
      simpa only [evalMatrix_mul, eval_delay, delayAt_one, Matrix.mul_one] using ev
    refine ⟨factors++[P], by simp [len], ?_⟩
    calc
      M = B * delay P := hsplit.2.symm
      _ = constMatrix (evalMatrix 1 M) * ((factors++[P]).map delay).prod := by
        rw [eq, normalized, List.map_append, List.prod_append, List.map_singleton,
          List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]


end

end Paraunitary

open Matrix Polynomial

namespace Paraunitary

noncomputable section

theorem polynomial_product_det {n : Type*} [Fintype n] [DecidableEq n]
    (factors : List (RankOne n)) :
    ((factors.map delay).prod).det = (Polynomial.X : ℂ[X])^factors.length := by
  induction factors with
  | nil => simp
  | cons P tail ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.det_mul, delay_det, ih, List.length_cons]
    rw [pow_succ']

theorem product_entries_bound {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ[X]) (a b : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ a) (hB : ∀ i j, (B i j).natDegree ≤ b)
    (i j : n) : ((A*B) i j).natDegree ≤ a+b := by
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_mul_le_of_le (hA i k) (hB k j)

theorem delay_entries_bound {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n)
    (i j : n) : (delay P i j).natDegree ≤ 1 := by
  change (Polynomial.C ((1 - P.proj) i j) + Polynomial.X * Polynomial.C (P.proj i j)).natDegree ≤ 1
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · simp
  · exact Polynomial.natDegree_mul_le_of_le
      (p:=(Polynomial.X : ℂ[X])) (q:=Polynomial.C (P.proj i j))
      (m:=1) (n:=0) (by simp) (by simp)

theorem word_entries_bound {n : Type*} [Fintype n] [DecidableEq n]
    (factors : List (RankOne n)) (i j : n) :
    (((factors.map delay).prod) i j).natDegree ≤ factors.length := by
  induction factors generalizing i j with
  | nil =>
    by_cases h : i=j <;> simp [h]
  | cons P tail ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    simpa only [Nat.add_comm] using
      product_entries_bound (delay P) (tail.map delay).prod 1 tail.length
        (delay_entries_bound P) ih i j

theorem factorization_consequences {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) :
    A.det = Polynomial.C ((evalMatrix 1 A).det) * (Polynomial.X : ℂ[X])^A.det.natDegree ∧
    ∀ i j, (A i j).natDegree ≤ A.det.natDegree := by
  obtain ⟨factors,len,prod⟩ := factorization A h
  constructor
  · rw [← len]
    conv_lhs => rw [prod]
    rw [Matrix.det_mul, det_constMatrix, polynomial_product_det]
  · intro i j
    rw [← len]
    conv_lhs => rw [prod]
    simpa only [Nat.zero_add] using product_entries_bound
      (constMatrix (evalMatrix 1 A)) (factors.map delay).prod 0 factors.length
      (fun i j => by change (Polynomial.C (evalMatrix 1 A i j)).natDegree ≤ 0; simp)
      (word_entries_bound factors) i j


end

end Paraunitary

open Paraunitary in
theorem OMA.solution : type_of% @OMA.S_mo_483546.main := by
  intro n _ _ A h
  exact ⟨factorization A h, factorization_consequences A h⟩
