import OMAStatements.S_oeis_a001722

-- Statement @ivillar; use fixed moments instead of the existing iterated difference operators.
open Finset Nat OMA.S_oeis_a001722

private def B (V : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ range (m+2), V j * (stirlingFirst (m+1) j : ℤ)

private theorem step (V : ℕ → ℤ) (m : ℕ) :
    B V (m+1) = ((m:ℤ)+1)*B V m+B (fun j => V (j+1)) m := by
  have h : (stirlingFirst (m+1) (m+2) : ℤ)=0 := by
    rw [stirlingFirst_eq_zero_of_lt (by omega)]; simp
  have e : B V m = ∑ j ∈ range (m+2), V (j+1)*(stirlingFirst (m+1) (j+1):ℤ) := by
    unfold B
    rw [sum_range_succ' (fun j => V j*(stirlingFirst (m+1) j:ℤ)) (m+1),
      sum_range_succ (fun j => V (j+1)*(stirlingFirst (m+1) (j+1):ℤ)) (m+1),h,stirlingFirst_succ_zero]
    simp
  unfold B at e ⊢
  rw [sum_range_succ' (fun j => V j*(stirlingFirst (m+1+1) j:ℤ)) (m+2),stirlingFirst_succ_zero,e]
  simp only [cast_zero,mul_zero,add_zero,stirlingFirst_succ_succ,cast_add,cast_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private def F (r m : ℕ) : ℤ := B (fun j => (choose j r:ℤ)*5^j) m

private theorem H (r m : ℕ) : F (r+1) (m+1) = ((m:ℤ)+6)*F (r+1) m+5*F r m := by
  unfold F
  rw [step]
  unfold B
  simp only [choose_succ_succ',cast_add,pow_succ,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

private theorem H0 (m : ℕ) : F 0 (m+1) = ((m:ℤ)+6)*F 0 m := by
  unfold F
  rw [step]
  unfold B
  simp only [choose_zero_right,cast_one,one_mul,pow_succ,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

private theorem ha (i : ℕ) : 25*a i = F 2 (i+1) := by
  unfold F B a
  conv_rhs => rw [sum_range_succ',sum_range_succ']
  simp only [zero_add,reduceAdd,show choose 0 2=0 by decide,show choose 1 2=0 by decide,cast_zero,zero_mul,add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have hs : (-1:ℤ)^(i+k)*(-1)^(i+2+(k+2))=1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨i+k+2,by ring⟩
  unfold s
  simp only [add_assoc,reduceAdd]
  linear_combination (25*(choose (k+2) 2:ℤ)*5^k*(stirlingFirst (i+2) (k+2):ℤ))*hs

theorem OMA.solution : type_of% @OMA.S_oeis_a001722.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,show k+3-3=k by omega]
  apply mul_left_cancel₀ (show (25:ℤ)≠0 by norm_num)
  linear_combination (norm := (push_cast; ring)) ha (k+3) - 3*((k:ℤ)+8)*ha (k+2) + (3*((k:ℤ)+7)^2+3*((k:ℤ)+7)+1)*ha (k+1) - ((k:ℤ)+7)^3*ha k + H 1 (k+3) - (2*((k:ℤ)+7)+1)*H 1 (k+2) + ((k:ℤ)+7)^2*H 1 (k+1) + 5*H 0 (k+2) - 5*((k:ℤ)+7)*H 0 (k+1) + 25*H0 (k+1)
