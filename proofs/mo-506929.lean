import OMAStatements.S_mo_506929
import Mathlib

/-!
# Ordered factorizations and the Bernoulli functional

Source: Glacier, https://mathoverflow.net/questions/506929. KenRumments and
Sam Hopkins discuss expansion in falling factorials in the source comments.
Here the polynomial counting allocations to possibly empty slots is instead a
product of rising factorials. Its forward differences count allocations to
nonempty slots. We construct two polynomial antidifferences, one in the
Newton basis and one in the Bernoulli basis. Their derivatives at zero agree,
which gives the advertised formula and the two mixed-prime counterexamples.
-/

namespace OMA.S_mo_506929
open Polynomial Finset Function
open scoped fwdDiff
noncomputable section
def Δc (P : ℚ[X]) (k : ℕ) : ℚ := (fwdDiff (1 : ℚ))^[k] P.eval 0

lemma slot_eval (a : List ℕ) (j : ℕ) :
    (slotPoly a).eval (j:ℚ)=(a.map (fun r => (Nat.multichoose j r:ℚ))).prod := by
  induction a with
  | nil => simp [slotPoly]
  | cons r a ih =>
    change ((C (r.factorial:ℚ)⁻¹ * ascPochhammer ℚ r)*slotPoly a).eval (j:ℚ)=_
    rw [eval_mul,eval_mul,eval_C,← Nat.cast_ascFactorial,Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul,ih]
    simp [Nat.multichoose_eq,Nat.factorial_ne_zero]

lemma slot_degree (a : List ℕ) : (slotPoly a).natDegree≤a.sum := by
  induction a with
  | nil => simp [slotPoly]
  | cons r a ih =>
    change ((C (r.factorial:ℚ)⁻¹ * ascPochhammer ℚ r)*slotPoly a).natDegree ≤ r+a.sum
    exact (natDegree_mul_le).trans (Nat.add_le_add (by simpa using
      (natDegree_mul_le (p:=C (r.factorial:ℚ)⁻¹) (q:=ascPochhammer ℚ r))) ih)

lemma delta_count (a : List ℕ) (k : ℕ) : Δc (slotPoly a) k=orderedCount a k := by
  simp [Δc,fwdDiff_iter_eq_sum_shift,orderedCount,zsmul_eq_mul,slot_eval]

lemma newton_eval (P : ℚ[X]) (d j : ℕ) (hd : P.natDegree≤d) :
    (∑ k ∈ range (d+1), (j.choose k:ℚ)*Δc P k) = P.eval (j:ℚ) := by
  let f (k : ℕ) := (j.choose k:ℚ)*Δc P k
  have he : P.eval (j:ℚ) = ∑ k ∈ range (j+1), f k := by
    simpa [f,Δc,nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter (1:ℚ) P.eval j 0
  rw [he]
  change (∑ k ∈ range (d+1), f k) = _
  rcases le_total d j with h|h
  · apply sum_subset (range_mono (by omega))
    intro k _ hk
    have hpk : P.natDegree<k := by simp at hk;omega
    simp [f,Δc,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hpk]
  · symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    have : j<k := by simp at hk;omega
    simp [f,Nat.choose_eq_zero_of_lt this]

def newtonPrim (P : ℚ[X]) (d : ℕ) : ℚ[X] :=
  ∑ k ∈ range (d+1), C (Δc P k/(k+1).factorial)*descPochhammer ℚ (k+1)

lemma newtonPrim_eval (P : ℚ[X]) (d j : ℕ) : (newtonPrim P d).eval (j:ℚ) =
    ∑ k ∈ range (d+1), (j.choose (k+1):ℚ)*Δc P k := by
  simp only [newtonPrim,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl;intro k _
  rw [Nat.cast_choose_eq_descPochhammer_div]
  ring

lemma newtonPrim_step (P : ℚ[X]) (d j : ℕ) (hd : P.natDegree≤d) :
    (newtonPrim P d).eval ((j+1:ℕ):ℚ) - (newtonPrim P d).eval (j:ℚ) = P.eval (j:ℚ) := by
  rw [newtonPrim_eval,newtonPrim_eval,← newton_eval P d j hd,← sum_sub_distrib]
  apply sum_congr rfl; intro k _
  rw [Nat.choose_succ_succ',Nat.cast_add]
  ring

private lemma desc_eval_zero (k : ℕ) : (descPochhammer ℚ (k+1)).eval 0=0 := by
  simp

private lemma desc_deriv_zero (k : ℕ) :
    (descPochhammer ℚ (k+1)).derivative.eval 0 = (-1:ℚ)^k*(k.factorial:ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right,derivative_mul,eval_add,eval_mul,eval_mul,desc_eval_zero,ih]
    simp [pow_succ,Nat.factorial_succ]
    ring

lemma newtonPrim_deriv (P : ℚ[X]) (d : ℕ) : (newtonPrim P d).derivative.eval 0 =
    ∑ k ∈ range (d+1), (-1:ℚ)^k * Δc P k/(k+1) := by
  simp only [newtonPrim,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,desc_deriv_zero]
  apply sum_congr rfl;intro k _
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

end
end OMA.S_mo_506929

namespace OMA.S_mo_506929
open Polynomial Finset
noncomputable section
def bernPrim (P : ℚ[X]) (d : ℕ) : ℚ[X] :=
  ∑ j ∈ range (d+1), C (P.coeff j/(j+1))*Polynomial.bernoulli (j+1)

lemma bernPrim_step (P : ℚ[X]) (d j : ℕ) (hd : P.natDegree≤d) :
    (bernPrim P d).eval ((j+1:ℕ):ℚ) - (bernPrim P d).eval (j:ℚ) = P.eval (j:ℚ) := by
  rw [Polynomial.eval_eq_sum_range' (p:=P) (n:=d+1) (by omega) (j:ℚ)]
  simp only [bernPrim,eval_finsetSum,eval_mul,eval_C,← sum_sub_distrib,Nat.cast_succ]
  apply sum_congr rfl;intro k _
  rw [add_comm (j:ℚ) 1,Polynomial.bernoulli_eval_one_add]
  simp only [Nat.add_sub_cancel,Nat.cast_succ]
  field_simp
  ring

lemma bernPrim_deriv (P : ℚ[X]) (d : ℕ) : (bernPrim P d).derivative.eval 0 =
    ∑ k ∈ range (d+1), P.coeff k*_root_.bernoulli k := by
  simp only [bernPrim,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,
    Polynomial.derivative_bernoulli_add_one,eval_add,eval_natCast,eval_one,Polynomial.bernoulli_eval_zero]
  apply sum_congr rfl;intro k _
  field_simp

private lemma equaldiffs (P Q : ℚ[X])
    (h : ∀ j : ℕ, P.eval ((j+1:ℕ):ℚ)-P.eval (j:ℚ) = Q.eval ((j+1:ℕ):ℚ)-Q.eval (j:ℚ)) :
    P.derivative.eval 0=Q.derivative.eval 0 := by
  have hval (j : ℕ) : P.eval (j:ℚ)-Q.eval (j:ℚ)=P.eval 0-Q.eval 0 := by
    induction j with
    | zero => simp
    | succ j ih => linarith [h j]
  have heq : P-Q = C (P.eval 0-Q.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro _ ⟨j,rfl⟩
    simpa using hval j
  have hd := congrArg (fun R : ℚ[X] => R.derivative.eval 0) heq
  simpa only [derivative_sub,eval_sub,derivative_C,eval_zero,sub_eq_zero] using hd

lemma bernoulli_transform (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    (∑ k ∈ range (d+1), (-1:ℚ)^k * Δc P k / (k+1)) =
      ∑ k ∈ range (d+1), P.coeff k*_root_.bernoulli k := by
  rw [←newtonPrim_deriv,←bernPrim_deriv]
  exact equaldiffs _ _ (fun j => (newtonPrim_step P d j hd).trans (bernPrim_step P d j hd).symm)

lemma value_all (a : List ℕ) (ha : a≠[]) (hpos : ∀ r ∈ a, 0<r) :
    value a = -(∑ j ∈ range (a.sum+1), (slotPoly a).coeff j*_root_.bernoulli j) := by
  have h0 : Δc (slotPoly a) 0=0 := by
    change (slotPoly a).eval (0:ℚ)=0
    rw [← Nat.cast_zero (R:=ℚ),slot_eval]
    cases a with
    | nil => contradiction
    | cons r a =>
      have hr : 0<r := hpos r (by simp)
      cases r with
      | zero => omega
      | succ r => simp
  rw [←bernoulli_transform _ _ (slot_degree a),sum_range_succ']
  simp only [h0,pow_zero,one_mul,zero_div,add_zero,← sum_neg_distrib,value]
  apply sum_congr rfl;intro k _
  rw [delta_count,pow_succ,Nat.cast_succ]
  ring

end
end OMA.S_mo_506929

namespace OMA.S_mo_506929
open Polynomial Finset
noncomputable section

lemma one_double (r : ℕ) : value (2::List.replicate r 1) =
    -(_root_.bernoulli (r+2)+_root_.bernoulli (r+1))/2 := by
  have hs : slotPoly (2::List.replicate r 1) = C (1/2:ℚ)*(X^(r+2)+X^(r+1)) := by
    simp [slotPoly,List.map_replicate,List.prod_replicate,ascPochhammer_succ_right,pow_succ]
    ring
  rw [value_all _ (by simp) (by simp +contextual),hs]
  simp only [List.sum_cons,List.sum_replicate,nsmul_eq_mul,mul_one,coeff_C_mul,coeff_add,coeff_X_pow]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp [Nat.add_comm,Nat.add_left_comm,show r+1<r+2+1 by omega,show r+2<r+2+1 by omega]
  ring

private lemma bounds_pair : 1 < value (2::List.replicate 14 1) ∧ value (2::List.replicate 16 1)< -1 := by
  have b0 : _root_.bernoulli 0 = 1 := bernoulli_zero
  have b1 : _root_.bernoulli 1 = (-1:ℚ)/2 := by
    have h := _root_.sum_bernoulli 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0] at h
    norm_num [Nat.choose] at h ⊢
  have b2 : _root_.bernoulli 2 = (1:ℚ)/6 := by
    have h := _root_.sum_bernoulli 3
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1] at h
    norm_num [Nat.choose] at h ⊢
  have b3 : _root_.bernoulli 3 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3)]; norm_num
  have b4 : _root_.bernoulli 4 = (-1:ℚ)/30 := by
    have h := _root_.sum_bernoulli 5
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b5 : _root_.bernoulli 5 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5)]; norm_num
  have b6 : _root_.bernoulli 6 = (1:ℚ)/42 := by
    have h := _root_.sum_bernoulli 7
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b7 : _root_.bernoulli 7 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7)]; norm_num
  have b8 : _root_.bernoulli 8 = (-1:ℚ)/30 := by
    have h := _root_.sum_bernoulli 9
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b9 : _root_.bernoulli 9 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9)]; norm_num
  have b10 : _root_.bernoulli 10 = (5:ℚ)/66 := by
    have h := _root_.sum_bernoulli 11
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b11 : _root_.bernoulli 11 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 11)]; norm_num
  have b12 : _root_.bernoulli 12 = (-691:ℚ)/2730 := by
    have h := _root_.sum_bernoulli 13
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b13 : _root_.bernoulli 13 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 13)]; norm_num
  have b14 : _root_.bernoulli 14 = (7:ℚ)/6 := by
    have h := _root_.sum_bernoulli 15
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b15 : _root_.bernoulli 15 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 15)]; norm_num
  have b16 : _root_.bernoulli 16 = (-3617:ℚ)/510 := by
    have h := _root_.sum_bernoulli 17
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  have b17 : _root_.bernoulli 17 = (0:ℚ)/1 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 17)]; norm_num
  have b18 : _root_.bernoulli 18 = (43867:ℚ)/798 := by
    have h := _root_.sum_bernoulli 19
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17] at h
    norm_num [Nat.choose] at h ⊢
    linarith
  rw [one_double,one_double]
  norm_num [b15,b16,b17,b18]

theorem solution : type_of% @OMA.S_mo_506929.main := ⟨value_all,one_double,bounds_pair⟩

end
end OMA.S_mo_506929

theorem OMA.solution : type_of% @OMA.S_mo_506929.main := OMA.S_mo_506929.solution
