import OMAStatements.S_mo_345339

namespace OMA.S_mo_345339
open Matrix Polynomial Finset

private abbrev N (m : ℕ) := 4*m+7
private abbrev Ix (m : ℕ) := Fin (N m)
private abbrev z (m : ℕ) : Ix m := ⟨0,by simp [N]⟩
private abbrev u (m : ℕ) : Ix m := ⟨1,by simp [N]⟩
private abbrev v (m : ℕ) : Ix m := ⟨2,by simp [N]⟩
private def e {m : ℕ} (a i : Ix m) : ℚ := if i=a then 1 else 0

private def L (m : ℕ) : Matrix (Ix m) (Fin 3) ℚ :=
  Matrix.of fun i => ![1,e (z m) i,e (u m) i+e (v m) i]

private def R (m : ℕ) (w : ℚ) : Matrix (Fin 3) (Ix m) ℚ :=
  Matrix.of ![fun _ => 1,fun j => w*e (u m) j,fun j => w*e (v m) j]

private def exampleMat (m : ℕ) (w : ℚ) : Mat (N m) := 1 + L m*R m w

private lemma entry (m : ℕ) (w : ℚ) (i j : Ix m) : exampleMat m w i j =
    (if i=j then 1 else 0) + 1 + e (z m) i*(w*e (u m) j) +
      (e (u m) i+e (v m) i)*(w*e (v m) j) := by
  simp [exampleMat,Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply,L,R,Fin.sum_univ_succ]
  ring

private lemma entries (m : ℕ) : ∀ i j, ∃ k : ℕ, 0 < k ∧ exampleMat m (m+2) i j = k := by
  intro i j
  let d := fun a b : Ix m => if b=a then (1:ℕ) else 0
  refine ⟨(d j i + 1) + d (z m) i*((m+2)*d (u m) j) +
    (d (u m) i + d (v m) i)*((m+2)*d (v m) j),by omega,?_⟩
  simp only [entry,d,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]

private lemma sum_e {m : ℕ} (a : Ix m) : ∑ j, e a j = 1 := by
  rw [Finset.sum_eq_single a]
  · simp [e]
  · intro b _ h; simp [e,h]
  · simp

private lemma weighted_sum {m : ℕ} (a : Ix m) (f : Ix m → ℚ) :
    ∑ j, e a j * f j = f a := by
  rw [Finset.sum_eq_single a]
  · simp [e]
  · intro b _ h; simp [e,h]
  · simp

private lemma total (m : ℕ) (w : ℚ) : ∑ i, ∑ j, exampleMat m w i j =
    (N m : ℚ)^2+N m+3*w := by
  simp_rw [entry,Finset.sum_add_distrib,← Finset.mul_sum,sum_e,mul_one]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,sum_e]
  ring

private lemma reversed (m : ℕ) (w : ℚ) : R m w*L m =
    !![(N m:ℚ),1,2;w,0,w;w,0,w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,R,L,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,sum_e,weighted_sum]
  all_goals norm_num [e,z,u,v]

private lemma small_char (m : ℕ) :
    (R m (m+2)*L m).charpoly = X*(X-C ((m:ℚ)+1))*(X-C ((N m:ℚ)+1)) := by
  rw [reversed,Matrix.charpoly,Matrix.det_fin_three]
  simp [N,Polynomial.C_ofNat]
  ring

private lemma characteristic (m : ℕ) :
    (exampleMat m (m+2)).charpoly = (X-1)^(N m-2)*(X-C ((m:ℚ)+2))*(X-C ((N m:ℚ)+2)) := by
  have hc := Matrix.charpoly_mul_comm_of_le (L m) (R m (m+2)) (by simp [N])
  rw [small_char] at hc
  have hs := Matrix.charpoly_sub_scalar (L m * R m (m+2)) (-1)
  have hd : L m * R m (m+2) - Matrix.scalar (Ix m) (-1) = exampleMat m (m+2) := by
    rw [map_neg,map_one,sub_neg_eq_add,add_comm]; rfl
  rw [hd,hc] at hs
  simp [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp] at hs
  rw [hs,show N m - 2 = (N m-3)+1 by simp [N],pow_succ]
  simp [N,Polynomial.C_ofNat]
  ring

private lemma left_product (m : ℕ) (P : Mat (N m)) (w : ℚ) (i j : Ix m) :
    (exampleMat m w * P) i j = P i j + (∑ t, P t j) +
      e (z m) i * (w*P (u m) j) + (e (u m) i+e (v m) i) * (w*P (v m) j) := by
  rw [exampleMat,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.add_apply]
  simp [Matrix.mul_apply,L,R,Fin.sum_univ_three,Matrix.vecMul,dotProduct,mul_assoc,← Finset.mul_sum,weighted_sum]
  ring

private lemma defect (m : ℕ) : ¬ rationalDiagonalizable (exampleMat m (m+2)) := by
  rintro ⟨P,d,h⟩
  have hP := congrArg (fun B : Mat (N m) => B*(P:Mat (N m))) h
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one] at hP
  have hp (i j : Ix m) := congrFun (congrFun hP i) j
  have hp' (i j : Ix m) : P.val i j + (∑ t, P.val t j) +
      e (z m) i * (((m:ℚ)+2)*P.val (u m) j) +
      (e (u m) i+e (v m) i) * (((m:ℚ)+2)*P.val (v m) j) = P.val i j * d j := by
    simpa [left_product,Matrix.mul_diagonal] using hp i j
  have h12 (j : Ix m) : P.val (u m) j=P.val (v m) j := by
    have h0 := hp' (z m) j
    have h1 := hp' (u m) j
    have h2 := hp' (v m) j
    simp [e,z,u,v] at h0 h1 h2
    by_cases hj : d j=1
    · rw [hj,mul_one] at h0 h1
      have hw : (m:ℚ)+2 ≠ 0 := by positivity
      have cancel (a b s t l : ℚ) (ha : a+s+t=a) (hb : b+s+l=b) : t=l := by linarith
      have hu := mul_left_cancel₀ hw (cancel _ _ _ _ _ h0 h1)
      simpa [u,v] using hu
    · have hb : (P.val (u m) j-P.val (v m) j)*(d j-1)=0 := by
        dsimp [u,v]; nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hj))
  have he : ∀ k, ((P:Mat (N m))*(↑P⁻¹:Mat (N m))) (u m) k =
      ((P:Mat (N m))*(↑P⁻¹:Mat (N m))) (v m) k := by
    intro k
    simp only [Matrix.mul_apply]
    simp_rw [h12]
  have hbad := he (u m)
  simp [u,v] at hbad

end OMA.S_mo_345339
open OMA.S_mo_345339 in
theorem OMA.solution : type_of% @OMA.S_mo_345339.main := by
  intro m
  dsimp only
  refine ⟨exampleMat m (m+2),entries m,?_,defect m,?_,?_⟩
  · simpa [N] using characteristic m
  · simpa using total m (m+2)
  · rw [total]
    dsimp [N]
    push_cast
    nlinarith [Nat.cast_nonneg m (α:=ℚ)]
