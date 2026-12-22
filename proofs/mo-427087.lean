import OMAStatements.S_mo_427087

open OMA.S_mo_427087
open PowerSeries

namespace OMA.P_mo_427087

lemma exp_coeff (d : ℂ) (n : ℕ) :
    coeff n (scalarExp d) = d ^ n / (n.factorial : ℂ) := by
  simp [scalarExp, div_eq_mul_inv]

lemma integ (d : ℂ) : C d * integratedExp d = scalarExp d - 1 := by
  ext n
  cases n with
  | zero =>
    simp [integratedExp]
    rw [← coeff_zero_eq_constantCoeff_apply, exp_coeff]
    simp
  | succ n =>
    simp [integratedExp, exp_coeff, coeff_one, pow_succ, mul_comm, div_eq_mul_inv, mul_left_comm] <;> ring

lemma opposite_exp (d : ℂ) : scalarExp d * scalarExp (-d) = 1 := by
  simp [scalarExp, exp_mul_exp_eq_exp_add, rescale_zero_apply]

lemma exp_zero_ps : scalarExp 0 = 1 := by
  simp [scalarExp, rescale_zero_apply]

lemma hsum_exp (d : ℂ) (hd : d ≠ 0) (he : Complex.exp d = 1) :
    HasSum (fun n : ℕ => coeff n (scalarExp d) / (n + 1 : ℂ)) 0 := by
  have h := NormedSpace.expSeries_div_hasSum_exp d
  rw [← Complex.exp_eq_exp_ℂ, he] at h
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self] at ht
  have ht' := ht.div_const d
  have hh : HasSum (fun n : ℕ => d ^ (n + 1) / ((n + 1).factorial : ℂ) / d) 0 := by
    simpa using ht'
  have hEq : (fun n : ℕ => d ^ (n + 1) / ((n + 1).factorial : ℂ) / d) =
      (fun n : ℕ => coeff n (scalarExp d) / (n + 1 : ℂ)) := by
    funext n
    rw [exp_coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  rw [← hEq]
  exact hh

lemma hsum_X (u : ℂ) :
    HasSum (fun n : ℕ => coeff (n + 1) (C u * X) / (n + 1 : ℂ)) u := by
  have h : ∀ n : ℕ, n ≠ 0 → coeff (n + 1) (C u * X) / (n + 1 : ℂ) = 0 := by
    intro n hn
    simp [coeff_succ_mul_X, coeff_C, hn]
  simpa [coeff_succ_mul_X] using hasSum_single 0 h

lemma finish (x y z : Affine)
    (hs : ∀ i, (delta x y ^ 2) i 2 = 0)
    (h0 : HasSum (degreeTerm x y 0 0) z.1)
    (h1 : HasSum (degreeTerm x y 0 1) z.2) :
    HasAffineBCH x y z := by
  have hp (k : ℕ) : ∀ i, (delta x y ^ (k + 2)) i 2 = 0 := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      intro i
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ', Matrix.mul_apply]
      simp [ih]
  have hz (k : ℕ) (i : Fin 3) : degreeTerm x y (k + 1) i = 0 := by
    funext n
    simp [degreeTerm, hp k i]
  have hor (i : Fin 3) (v : ℂ) (h : HasSum (degreeTerm x y 0 i) v) :
      HasSum (fun k => outerTerm x y k i) v := by
    have hz' : ∀ k : ℕ, k ≠ 0 → outerTerm x y k i = 0 := by
      intro k hk
      cases k with
      | zero => contradiction
      | succ k => simp [outerTerm, hz k i]
    simpa [outerTerm, h.tsum_eq] using hasSum_single 0 hz'
  refine ⟨?_, ?_, hor 0 _ h0, hor 1 _ h1⟩
  · intro k
    cases k with
    | zero => exact h0.summable
    | succ k => rw [hz k]; exact summable_zero
  · intro k
    cases k with
    | zero => exact h1.summable
    | succ k => rw [hz k]; exact summable_zero

lemma opp (u d : ℂ) (hd : d ≠ 0) (he : Complex.exp d = 1) :
    HasAffineBCH (u,d) (0,-d) (0,0) := by
  have hm : delta (u,d) (0,-d) =
      !![0, -(C u) * integratedExp d, C u * scalarExp d * X; 0,0,0; 0,0,0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [delta, letterExp, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, opposite_exp]
    have hh := integ d
    linear_combination (C u * X) * hh
  apply finish
  · intro i
    rw [hm, pow_two]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · have h : HasSum (fun n : ℕ => u * (coeff n (scalarExp d) / (n + 1 : ℂ))) 0 := by
      simpa using (hsum_exp d hd he).mul_left u
    refine h.congr fun n => ?_
    simp [degreeTerm, hm, coeff_succ_mul_X, coeff_C_mul, mul_div_assoc]
  · change HasSum (fun n => degreeTerm (u,d) (0,-d) 0 1 n) 0
    simp [degreeTerm, hm, hasSum_zero]

lemma zero_letter : letterExp (0,0) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [letterExp, exp_zero_ps, Matrix.one_apply]

lemma unit_aux (u d : ℂ) (x y : Affine)
    (hm : delta x y = letterExp (u,d) - 1) :
    HasAffineBCH x y (u,d) := by
  have hd : delta x y =
      !![scalarExp d - 1, -(C u) * integratedExp d, C u * X;
        0,0,C d * X; 0,0,0] := by
    rw [hm]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [letterExp, Matrix.one_apply]
  apply finish
  · intro i
    rw [hd, pow_two]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(C u * X) * integ d
  · refine (hsum_X u).congr fun n => ?_
    simp [degreeTerm, hd]
  · refine (hsum_X d).congr fun n => ?_
    simp [degreeTerm, hd]

lemma left_unit (u d : ℂ) : HasAffineBCH (0,0) (u,d) (u,d) := by
  apply unit_aux
  simp [delta, zero_letter]

lemma right_unit (u d : ℂ) : HasAffineBCH (u,d) (0,0) (u,d) := by
  apply unit_aux
  simp [delta, zero_letter]

end OMA.P_mo_427087

open OMA.P_mo_427087

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427087.main) := by
  intro h
  let d : ℂ := 2 * Real.pi * Complex.I
  have hd : d ≠ 0 := Complex.two_pi_I_ne_zero
  have he : Complex.exp d = 1 := Complex.exp_two_pi_mul_I
  have he' : Complex.exp (-d) = 1 := by simp [Complex.exp_neg, he]
  let a : Banach := ((1,d),0)
  let b : Banach := ((0,-d),0)
  let c : Banach := ((0,d),0)
  let z : Banach := ((0,0),0)
  have hab : HasBCH a b z := ⟨opp 1 d hd he, by simp [a,b,z]⟩
  have hbc : HasBCH b c z := by
    refine ⟨?_, by simp [b,c,z]⟩
    simpa [b,c,z] using opp 0 (-d) (neg_ne_zero.mpr hd) he'
  have hl : HasBCH z c c := ⟨left_unit 0 d, by simp [z,c]⟩
  have hr : HasBCH a z a := ⟨right_unit 1 d, by simp [a,z]⟩
  have hc := congrArg (fun w : Banach => w.1.1) (h a b c z z c a hab hbc hl hr)
  exact zero_ne_one hc
