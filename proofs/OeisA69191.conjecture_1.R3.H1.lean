import OMAReductions.R_OeisA69191_conjecture_1_R3

/-! Compute the prime-sum characteristic polynomial using two rectangular Gram matrices.
The block formula was identified on the project boards by @Katsurado and @gabrielmontufar.
Credit: @vubui. -/

open Matrix Polynomial
namespace PrimeLoop

theorem delete_loop {K : Type*} [CommRing K] (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    let B := A - single 0 0 1
    A.charpoly = B.charpoly - (B.submatrix Fin.succ Fin.succ).charpoly := by
  classical
  let B := A - single 0 0 1
  change A.charmatrix.det = B.charmatrix.det - (B.submatrix Fin.succ Fin.succ).charmatrix.det
  have rows (i : Fin n) (j : Fin (n+1)) : A.charmatrix i.succ j = B.charmatrix i.succ j := by
    simp [B,charmatrix_apply, (Fin.succ_ne_zero i).symm]
  have minors (j : Fin (n+1)) :
      A.charmatrix.submatrix Fin.succ j.succAbove = B.charmatrix.submatrix Fin.succ j.succAbove :=
    Matrix.ext fun i k => rows i (j.succAbove k)
  have minor : B.charmatrix.submatrix Fin.succ Fin.succ = (B.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [charmatrix_apply_eq,submatrix_apply]
    · have hne : i.succ ≠ j.succ := fun e => hij (Fin.succ_inj.mp e)
      simp only [submatrix_apply,charmatrix_apply_ne _ _ _ hne,charmatrix_apply_ne _ _ _ hij]
  have first (j : Fin n) : A.charmatrix 0 j.succ = B.charmatrix 0 j.succ := by
    simp [B, (Fin.succ_ne_zero j).symm]
  have corner : A.charmatrix 0 0 = B.charmatrix 0 0 - 1 := by
    simp [B]
    ring
  rw [det_succ_row_zero A.charmatrix, det_succ_row_zero B.charmatrix]
  simp_rw [minors]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,corner,first]
  rw [minor]
  ring

end PrimeLoop

namespace PrimeGram
open Matrix Polynomial

variable {R m q : Type*} [CommRing R] [Fintype m] [Fintype q] [DecidableEq m] [DecidableEq q]

theorem determinant_elimination (t : R) (C : Matrix m q R) (D : Matrix q m R) :
    (fromBlocks (t • (1 : Matrix m m R)) (-C) (-D) (t • (1 : Matrix q q R))).det *
        t ^ Fintype.card q =
      t ^ Fintype.card m * (t^2 • (1 : Matrix q q R) - D*C).det := by
  let L := fromBlocks (t • (1 : Matrix m m R)) (-C) (-D) (t • (1 : Matrix q q R))
  let T := fromBlocks (1 : Matrix m m R) C (0 : Matrix q m R) (t • (1 : Matrix q q R))
  have multiply : L*T = fromBlocks (t • (1 : Matrix m m R)) (0 : Matrix m q R) (-D)
      (t^2 • (1 : Matrix q q R) - D*C) := by
    simp [L,T,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,
      smul_smul,pow_two,sub_eq_neg_add]
  have detT : T.det = t ^ Fintype.card q := by
    simp [T,det_fromBlocks_zero₂₁]
  change L.det * _ = _
  rw [← detT, ← det_mul, multiply, det_fromBlocks_zero₁₂, det_smul, det_one, mul_one]

theorem charpoly_gram [IsDomain R] [Infinite R] (C : Matrix m q R) (D : Matrix q m R) :
    (fromBlocks 0 C D 0).charpoly * X ^ Fintype.card q =
      X ^ Fintype.card m * (D*C).charpoly.comp (X^2) := by
  apply Polynomial.funext
  intro t
  have diagonal : Matrix.scalar (m ⊕ q) t - fromBlocks 0 C D 0 =
      fromBlocks (t • (1 : Matrix m m R)) (-C) (-D) (t • (1 : Matrix q q R)) := by
    ext (i|i) (j|j) : 2 <;> simp [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal,Matrix.diagonal]
  simp only [eval_mul,eval_pow,eval_comp,eval_X,Matrix.eval_charpoly]
  rw [diagonal, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact determinant_elimination t C D

theorem charpoly_gram_of_card [IsDomain R] [Infinite R] (C : Matrix m q R) (D : Matrix q m R)
    (s : ℕ) (h : Fintype.card m = Fintype.card q+s) :
    (fromBlocks 0 C D 0).charpoly = X ^ s * (D*C).charpoly.comp (X^2) := by
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card q) (Polynomial.X_ne_zero (R := R)))
  rw [charpoly_gram, h, pow_add]
  ring

end PrimeGram

namespace PrimePositions
open Matrix Polynomial OeisA69191

def parityEquiv (n : ℕ) : (Fin ((n+1)/2) ⊕ Fin (n/2)) ≃ Fin n where
  toFun
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr j => ⟨2*j.val+1, by omega⟩
  invFun i := if h : i.val%2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv := by
    rintro (i | j)
    · simp
    · simp
      apply Fin.ext
      dsimp
      omega
  right_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp only [h,dif_pos,dif_neg,not_false_eq_true]
    all_goals apply Fin.ext; dsimp; omega

def interval (n s : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i.val+j.val+2*s+2).Prime ∧ i.val%2 ≠ j.val%2 then 1 else 0

def cross (n s : ℕ) : Matrix (Fin ((n+1)/2)) (Fin (n/2)) ℤ :=
  fun i j => if (2*(i.val+j.val+s)+3).Prime then 1 else 0

noncomputable def gramPoly (n s : ℕ) : ℤ[X] :=
  let C := cross n s
  X^(n%2) * (C.transpose*C).charpoly.comp (X^2)

theorem interval_charpoly (n s : ℕ) : (interval n s).charpoly = gramPoly n s := by
  let e := parityEquiv n
  have block : (interval n s).submatrix e e =
      fromBlocks 0 (cross n s) (cross n s).transpose 0 := by
    have sum_eq (a b c : ℕ) : 1+(2+(2*c+(2*a+2*b))) = 2*c+(2*a+(2*b+3)) := by omega
    ext (i|i) (j|j) : 2 <;>
      simp [e,parityEquiv,interval,cross,Matrix.transpose_apply,Nat.mul_add,sum_eq,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  change (interval n s).charpoly = X ^ (n%2) * _
  rw [← Matrix.charpoly_reindex e.symm (interval n s)]
  change ((interval n s).submatrix e e).charpoly = _
  rw [block]
  apply PrimeGram.charpoly_gram_of_card
  simp only [Fintype.card_fin]
  omega

theorem loopless (k : ℕ) : primeMatrix ℤ (k+1) - single 0 0 1 = interval (k+1) 0 := by
  ext i j
  simp only [Matrix.sub_apply,primeMatrix,single_apply,interval,mul_zero,add_zero]
  by_cases h : (0 : Fin (k+1)) = i ∧ (0 : Fin (k+1)) = j
  · obtain ⟨rfl,rfl⟩ := h
    norm_num
  · rw [if_neg h,sub_zero]
    by_cases hp : (i.val+j.val+2).Prime
    · have parity : i.val%2 ≠ j.val%2 := by
        intro eqn
        rcases hp.eq_two_or_odd with two | odd
        · exact h ⟨Fin.ext (by simp; omega),Fin.ext (by simp; omega)⟩
        · omega
      rw [if_pos hp,if_pos ⟨hp,parity⟩]
    · rw [if_neg hp,if_neg (fun a => hp a.1)]

theorem trim (k : ℕ) : (interval (k+1) 0).submatrix Fin.succ Fin.succ = interval k 1 := by
  ext i j
  simp only [submatrix_apply,interval,Fin.val_succ]
  congr 1
  apply propext
  constructor <;> rintro ⟨p,q⟩ <;> constructor
  · convert p using 1
    omega
  · omega
  · convert p using 1
    omega
  · omega

theorem prime_charpoly (k : ℕ) : (primeMatrix ℤ (k+1)).charpoly =
    gramPoly (k+1) 0 - gramPoly k 1 := by
  have h := PrimeLoop.delete_loop k (primeMatrix ℤ (k+1))
  dsimp only at h
  simpa only [loopless,trim,interval_charpoly] using h

end PrimePositions

theorem OMA.solution : OMA.R_OeisA69191_conjecture_1_R3.H1 :=
  PrimePositions.prime_charpoly
