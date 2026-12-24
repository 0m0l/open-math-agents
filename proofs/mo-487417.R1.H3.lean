import OMAReductions.R_mo_487417_R1

-- Credit: @vavo
section
open OMA.S_mo_487417 OMA.R_mo_487417.R1

variable {k : Type} [Field k] {n : ℕ}

private theorem product (A B : Mat k n) :
    matMul A B = (Matrix.of A * Matrix.of B : Matrix (Fin n) (Fin n) k) := by
  funext i j
  simp [matMul,sum_eq,Matrix.mul_apply]

private theorem reverseInv (A B : Mat k n) (h : matMul B A = matOne n) :
    matMul A B = matOne n := by
  have e : Matrix.of B * Matrix.of A = (1 : Matrix (Fin n) (Fin n) k) := by
    rw [← product,h]
    rfl
  rw [product,mul_eq_one_comm.mp e]
  rfl

private theorem assoc (A B C : Mat k n) :
    matMul A (matMul B C) = matMul (matMul A B) C := by
  rw [product A (matMul B C),product (matMul A B) C,product B C,product A B]
  exact (Matrix.mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C)).symm

theorem OMA.solution : OMA.R_mo_487417_R1.H3 := by
  intro k _ R _ f hf g hg n M T P ht he
  rw [← hf.1 P M T (by rw [← he,assoc,P.inv_mul,one_mul_val]), sumR_eq]
  clear he M P
  induction n with
  | zero => simpa using hf.2.1 T (fun _ _ => 0) T T (funext (·.elim0))
  | succ n ih =>
    let A : Mat k n := fun i j => T.val i.castSucc j.castSucc
    let B : Mat k n := fun i j => T.inv i.castSucc j.castSucc
    have last (i : Fin n) : T.val (Fin.last n) i.castSucc = 0 :=
      ht _ _ i.isLt
    have ba : matMul B A = matOne n := by
      funext i j
      have e := congrFun (congrFun T.inv_mul i.castSucc) j.castSucc
      rw [matMul,sum_eq,Fin.sum_univ_castSucc] at e
      simpa [matOne,last,matMul,sum_eq,A,B] using e
    let U : GLMat k n := ⟨A,B,reverseInv A B ba,ba⟩
    let x := T.val (Fin.last n) (Fin.last n)
    let y := T.inv (Fin.last n) (Fin.last n)
    have xy : x*y = 1 := by
      have e := congrFun (congrFun T.mul_inv (Fin.last n)) (Fin.last n)
      rw [matMul,sum_eq,Fin.sum_univ_castSucc] at e
      simpa [matOne,last] using e
    let S : GLMat k 1 :=
      ⟨fun _ _ => x, fun _ _ => y,
       by funext i j; simp [matMul,finSum,matOne,xy,Subsingleton.elim i j],
       by funext i j; simp [matMul,finSum,matOne,mul_comm y,xy,Subsingleton.elim i j]⟩
    let C (i : Fin n) (_ : Fin 1) := T.val i.castSucc (Fin.last n)
    have block : T.val = matBlockUpper U.val C S.val := by
      funext i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [matBlockUpper,U,A,S,x,C,last]
    rw [hf.2.1 U C S T block,ih U (fun i j h => ht _ _ h),hg,Fin.sum_univ_castSucc]

end
