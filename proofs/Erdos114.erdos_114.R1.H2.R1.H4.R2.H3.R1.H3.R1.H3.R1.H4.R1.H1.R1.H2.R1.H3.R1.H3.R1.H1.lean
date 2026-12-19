import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib


noncomputable section
namespace EHP
open Polynomial Complex Finset Metric Set
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree  ≤  p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree  ≤  p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree  ≤  1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree  ≤  p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree  ≤  j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0  ≤  z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

namespace EHP.Certificates



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_nonneg (N d : ℕ) : 0  ≤  stripSineLower N d :=
  (by positivity : 0  ≤  2*((d:ℚ)/N)).trans (le_max_left ..)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_margin {x t : ℝ} (ht : 0  ≤  t)
    (hlo : Real.pi*t  ≤  x) (hhi : x  ≤  Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6)  ≤  |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t  ≤  y := le_min hlo (by linarith)
  have hy0 : 0  ≤  y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y  ≤  Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0  ≤  2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t  ≤  y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d  ≤  stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ))  ≤  θ)
    (hhi : θ  ≤  (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ)  ≤  |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width  ≤  N := by omega
  have hlowNat : N*(start/N)+d  ≤  start := by omega
  have hhighNat : start+width+d  ≤  N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ)  ≤  start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ)  ≤  (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a  ≤  θ at hlo
  change θ  ≤  (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N then
    1+(2*Q*stripAngleMargin N start width)/N else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start%N+width ≤ N) (t : ℝ)
    (hl : start*(Real.pi/N) ≤ t) (hr : t ≤ (start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N)%2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k ≤ start := by dsimp only [k]; omega
  have hhi : start+width ≤ N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ) ≤ (start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ) ≤ ((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a ≤ t at hl
  change t ≤ ((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi ≤ Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width  ≤  Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start%N) (N-start%N-width)
    have h₂ := min_le_right (start%N) (N-start%N-width)
    have hmin : 2*stripAngleMargin N start width ≤ N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width ≤ Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _ ≤ _ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P) ≤ t) (hr : t ≤ (i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N) ≤ v) (vr : v ≤ (start+width:ℕ)*(Real.pi/N))
    (hX : 0 ≤ X) (hx : X ≤ |Real.sin t|) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v)))  ≤ 
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N)  ≤  stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ)  ≤  (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N)  ≤  |Real.sin v| := lr.trans nonnegSin
    have jj : J*N ≤ 2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q  ≤  2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N ≤ 2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N)%2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q)  ≤  2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,if_pos ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,if_false,Nat.add_sub_cancel_left] 
    change -(2*Real.sin t*(B*(b*Real.sin v)))  ≤  -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _  ≤  _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,if_neg ok,stripSignedUpper,if_pos rfl]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))|  ≤  2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have ht : |Real.sin t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _  ≤  2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod

end EHP.Certificates


noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1  ≤  q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree) :
    q.coeff (q.natDegree-1)^2  ≤  (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _  ≤  q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (hzero : q.coeff 0  ≠  0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i  ≠  0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i  ≠  0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ) ^ 2  ≤ 
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2  ≤  q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2  ≤  g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP

noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0  ≤  (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0|  ≤  A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0)  ≤  B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D  ≤  |q.coeff 0|)
    (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) (hT : 0  ≤  T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff  ≤  T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0  ≤  (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2  ≤ 
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP

noncomputable section

open Polynomial

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D A B : ℝ} (hX : 0  ≤  X) (hl : X  ≤  |q.leadingCoeff|) (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2*|q.coeff 2|  ≤  B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0  ≤  v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
         ≤  (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _  ≤  _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0))  ≤  2*|q.coeff 2| := by
    calc
      _  ≤  s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v  ≤  A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)  ≤ 
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP

noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_forward_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.coeff 0 / q.leadingCoeff)^2  ≤ 
      ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
        2*q.coeff (q.natDegree-2)/q.leadingCoeff)^q.natDegree := by
  classical
  obtain ⟨r, _, _, hconst, hsums, _⟩ := split_real_root_moments q hs hm hzero
  have hm' : 0 < q.natDegree := by omega
  have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun e => hzero (by simp [e]))
  have hp : (∏ i, r i ^ 2) = (q.coeff 0 / q.leadingCoeff)^2 := by
    rw [hconst, mul_div_cancel_left₀ _ hlc, ← prod_pow]
    simp only [neg_sq]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => r i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using (show (0:ℝ)<q.natDegree by exact_mod_cast hm')) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hg
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) hg q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm'.ne',
    div_pow,hp,hsums] at hpow
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hm' : (0:ℝ)<q.natDegree) _)).mp hpow


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_forward_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D T : ℝ} (hX : 0<X) (hx : X ≤ |q.leadingCoeff|) (hD : 0<D)
    (hd : D ≤ |q.coeff 0|)
    (htop : |q.leadingCoeff| * ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
      2*q.coeff (q.natDegree-2)/q.leadingCoeff)  ≤  T)
    (htest : T^q.natDegree < (q.natDegree:ℝ)^q.natDegree * X^(q.natDegree-2) * D^2) :
    ¬q.Splits := by
  intro hs
  let a := |q.leadingCoeff|
  let v := (q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
    2*q.coeff (q.natDegree-2)/q.leadingCoeff
  have ha : 0<a := hX.trans_le hx
  have hz := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r,_,_,_,hr,_⟩ := split_real_root_moments q hs hm hz
  have hv : 0 ≤ v := by dsimp only [v]; rw [←hr]; positivity
  have he := split_real_forward_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at he
  have hqa : q.leadingCoeff^2=a^2 := (sq_abs _).symm
  have hpow : a^(q.natDegree-2)*a^2=a^q.natDegree := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hcancel : (q.coeff 0/q.leadingCoeff)^2 * a^2 = |q.coeff 0|^2 := by
    rw [div_pow,hqa,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),sq_abs]
  have hid : ((q.natDegree:ℝ)^q.natDegree*(q.coeff 0/q.leadingCoeff)^2) * a^q.natDegree =
      (q.natDegree:ℝ)^q.natDegree * a^(q.natDegree-2) * |q.coeff 0|^2 := by
    rw [←hpow,←hcancel]
    ring
  have hscl := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le q.natDegree)
  rw [hid,←mul_pow,mul_comm v a] at hscl
  have hb := hscl.trans (pow_le_pow_left₀ (mul_nonneg ha.le hv) htop _)
  have hlow : (q.natDegree:ℝ)^q.natDegree*X^(q.natDegree-2)*D^2  ≤ 
      (q.natDegree:ℝ)^q.natDegree*a^(q.natDegree-2)*|q.coeff 0|^2 := by gcongr
  exact (not_lt_of_ge (hlow.trans hb)) htest

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_top (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := realHasseSlice p d u h
    let E := u^(m+d)
    let G := rotatedHasseSlice p d u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedHasseSlice p d u
  have hmd : 1 ≤ m := by omega
  have hmₙ : p.coeff (m+d)=1 := hd ▸ hp.coeff_natDegree
  have hc₁ : p.coeff (m-1+d)=0 := by
    rw [show m-1+d=p.natDegree-1 by omega]
    exact hc
  have htop : G.coeff m=u^(m+d) := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hd,hmₙ,div_self (by exact_mod_cast (Nat.choose_pos (by omega : d ≤ m+d)).ne')]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hc₁]
    ring
  have top := realHasseSlice_coeff_sum p d u h m 0 (by omega)
  have sub := realHasseSlice_coeff_sum p d u h (m-1) 1 (by omega)
  have third := realHasseSlice_coeff_sum p d u h (m-2) 2 (by omega)
  change (realHasseSlice p d u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hmd]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,G]
    ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_natDegree_of_im_ne_zero (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) : (realHasseSlice p d u h).natDegree=m := by
  have ht := (realHasseSlice_top p hp hm hd hc u h).1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero (ht ▸ ha))
  intro j hj
  rw [realHasseSlice_coeff_sum p d u h j 0 (by omega)]
  simp only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d),mul_zero,
    zero_mul,Complex.zero_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_moment (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := realHasseSlice p d u h
    let a := (u^(m+d)).im
    q.coeff (m-1)^2-2*a*q.coeff (m-2) =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨_,hb,he⟩ := realHasseSlice_top p hp hm hd hc u h
  dsimp only at hb he ⊢
  have hunit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at hunit
  rw [hb,he,mul_pow,mul_pow,←hunit]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_centered_moment_nonneg_of_hasse_splits (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) (hs : (realHasseSlice p d u h).Splits) :
    0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨ha',hb,_⟩ := realHasseSlice_top p hp hm hd hc u h
  have moment := realHasseSlice_moment p hp hm hd hc u hu h
  have deg := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have hv := split_real_centered_sum_nonneg _ hs (by omega)
  dsimp only at ha' hb moment
  rw [deg,leadingCoeff,deg,ha',moment,hb] at hv
  have unit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at unit
  rw [mul_pow,mul_pow,←unit] at hv
  have hp₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (mul_nonneg_iff_of_pos_left hp₀).mp
  linarith only [hv]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_signed_product (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h X D T : ℝ) (hx : 0<X) (hXa : X ≤ |(u^(m+d)).im|) (hD : 0<D)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hT : (m:ℝ)*h^2*((m:ℝ)-(u^(m+d)).im^2)-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im  ≤  T)
    (test : T^m < (m:ℝ)^m * X^(2*m-2) * D^2) : ¬(realHasseSlice p d u h).Splits := by
  intro hs
  let q := realHasseSlice p d u h
  let a := (u^(m+d)).im
  have ha : a ≠ 0 := abs_pos.mp (hx.trans_le hXa)
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  let V := (q.coeff (m-1)/a)^2 - 2*q.coeff (m-2)/a
  have hV : 0 ≤ V := by
    obtain ⟨r,_,_,_,hsum,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have hpos : 0 ≤ (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
        2*q.coeff (q.natDegree-2)/q.leadingCoeff := hsum ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [deg,top,V] using hpos
  have hVT : a^2*V ≤ T := by
    calc a^2*V = q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp [V]; field_simp [ha]
         _  ≤  T := (realHasseSlice_moment p hp hm hd hc u hu h).le.trans hT
  have hprod := split_real_forward_product_bound q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
  rw [deg,top] at hprod
  change (m:ℝ)^m*(q.coeff 0/a)^2  ≤  V^m at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod (pow_nonneg (sq_nonneg a) m)
  have hexp : 2*m=2*m-2+2 := by omega
  have heq : (a^2)^m*((m:ℝ)^m*(q.coeff 0/a)^2) =
      (m:ℝ)^m * |a|^(2*m-2) * |q.coeff 0|^2 := by
    rw [←pow_mul,←pow_abs_two_mul (n:=m) a]
    conv_lhs => rw [hexp,pow_add]
    rw [sq_abs,sq_abs,div_pow]
    field_simp [ha]
  have hlow : (m:ℝ)^m*X^(2*m-2)*D^2  ≤  (m:ℝ)^m*|a|^(2*m-2)*|q.coeff 0|^2 := by gcongr
  rw [heq,←mul_pow] at hscaled
  exact (not_lt_of_ge (hlow.trans (hscaled.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg a) hV) hVT m)))) test

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenSliceTail {K : Type*} [CommSemiring K] (m : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ i ∈ range m, if Even (i+1) then B (i+1)*H^(i+1) else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem even_average (m : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    ((∑ j ∈ range (m+1), a j*t^j)+(∑ j ∈ range (m+1), a j*(-t)^j))/2-a 0 =
      ∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0 := by
  have split : (∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0) =
      ((∑ j ∈ range m, a (j+1)*t^(j+1))+(∑ j ∈ range m, a (j+1)*(-t)^(j+1)))/2 := by
    rw [←sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : Even (j+1)
    · rw [if_pos h,h.neg_pow]
      ring
    · rw [if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  rw [split,sum_range_succ',sum_range_succ' (f:=fun j => a j*(-t)^j)]
  simp only [pow_zero,mul_one]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem realHasseSlice_constant_sum (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h : ℝ) :
    (realHasseSlice p d u h).coeff 0 =
      (∑ j ∈ range (m+1), (rotatedHasseSlice p d u).coeff j*((h:ℂ)*I)^j).im := by
  simpa only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    realHasseSlice_coeff_sum p d u h 0 m (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_constant_im (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    ((rotatedHasseSlice p d u).coeff 0).im = (p.coeff d*u^d).im/(p.natDegree.choose d:ℝ) := by
  rw [rotatedHasseSlice_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_div,mul_assoc,
    ←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree < k) (hj : j < k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖ ≤ H) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < k → ‖P.coeff t‖ ≤ B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖  ≤ 
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree  <  b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d) (u : ℂ)
    (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im| / (p.natDegree.choose d:ℝ) -
      (∑ j ∈ range m, B (j+1)*H^(j+1))  ≤  |(realHasseSlice p d u h).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have hbound := hasse_eval_tail_bound G (m+1) 0 (by
    have e := natDegree_hasseDeriv_le (p.comp (C u*X)) d
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt e
    have hrot : (p.comp (C u*X)).natDegree  ≤  p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
    omega) (by omega) H t ht B (fun j hj hj' => hB j hj (by omega))
  simp only [hasseDeriv_zero,LinearMap.id_apply,Nat.add_one_sub_one,Nat.sub_zero,
    Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hbound
  have hn := (abs_im_le_norm _).trans hbound
  rw [Complex.sub_im] at hn
  have hs : (realHasseSlice p d u h).coeff 0=(G.eval t).im := by
    rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff_zero]
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [hs,←hgabs]
  have hab := abs_sub_abs_le_abs_sub (G.coeff 0).im (G.eval t).im
  rw [abs_sub_comm] at hab
  linarith only [hab,hn]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_opposite_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im|/(p.natDegree.choose d:ℝ)-evenSliceTail m B H  ≤ 
      max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  let A := ∑ j ∈ range (m+1), G.coeff j*t^j
  let B' := ∑ j ∈ range (m+1), G.coeff j*(-t)^j
  have ha : (realHasseSlice p d u h).coeff 0=A.im := realHasseSlice_constant_sum p d m hd u h
  have hb : (realHasseSlice p d u (-h)).coeff 0=B'.im := by
    simpa only [B',t,G,Complex.ofReal_neg,neg_mul] using realHasseSlice_constant_sum p d m hd u (-h)
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have bound : ‖(A+B')/2-G.coeff 0‖  ≤  evenSliceTail m B H := by
    rw [show (A+B')/2-G.coeff 0=_ from even_average m G.coeff t]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    by_cases he : Even (j+1)
    · simp only [if_pos he,norm_mul,norm_pow]
      apply mul_le_mul (hB _ (by omega) (by have := mem_range.mp hj; omega))
        (pow_le_pow_left₀ (norm_nonneg t) ht _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB _ (by omega) (by have := mem_range.mp hj; omega)))
    · simp [he]
  have hdiff := (abs_im_le_norm _).trans bound
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at hdiff
  have hsum : |(A.im+B'.im)/2|  ≤  max |A.im| |B'.im| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [abs_add_le A.im B'.im,le_max_left |A.im| |B'.im|,le_max_right |A.im| |B'.im|]
  have he := abs_sub_abs_le_abs_sub (G.coeff 0).im ((A.im+B'.im)/2)
  rw [abs_sub_comm] at he
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [ha,hb,←hgabs]
  linarith only [hdiff,hsum,he]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseHeightCoefficient {K : Type*} [CommSemiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j+1), ((l+j).choose j:K)*B (l+j)*H^l

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_abs_coeff_le (p : ℂ[X]) {d m j : ℕ} (hd : p.natDegree=m+d)
    (hj : 1 ≤ j) (hm : j ≤ m) (u : ℂ) {h H : ℝ} (hh : |h| ≤ H) (B : ℕ→ℝ)
    (hB : ∀ k, 0<k → k ≤ m → ‖(rotatedHasseSlice p d u).coeff k‖ ≤ B k) :
    |(realHasseSlice p d u h).coeff j|  ≤  hasseHeightCoefficient m j B H := by
  rw [realHasseSlice_coeff_sum p d u h j (m-j) (by omega)]
  refine (abs_im_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum ?_))
  intro l hl
  have hk : l+j ≤ m := by have := mem_range.mp hl; omega
  simp only [norm_mul,norm_natCast,norm_pow,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (by omega) hk) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg h) hh l) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB _ (by omega) hk)))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedHasseStripTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (H X A D W Z : K) : Prop :=
  let T := (m:K)*H^2*((m:K)-X^2)+A
  0<X ∧ ((m:K)*((m:K)-1)*H^2+A<0 ∨ (0<D ∧
    ((W^2/D+Z)^m<(m:K)^m*X^2*D^(m-2) ∨
     T^m<(m:K)^m*X^(2*m-2)*D^2 ∨
     (T/X^2)*(W^2+D*Z)<(m:K)^2*D^2)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signedHasseStripTest_cast (m : ℕ) (H X A D W Z : ℚ)
    (ht : signedHasseStripTest m H X A D W Z) :
    signedHasseStripTest m (H:ℝ) X A D W Z := by
  unfold signedHasseStripTest at ht ⊢
  dsimp only at ht ⊢
  exact_mod_cast ht


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_strip_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    {h H X A D W Z : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  A)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hW : |(realHasseSlice p d u h).coeff 1| ≤ W)
    (hZ : 2*|(realHasseSlice p d u h).coeff 2| ≤ Z)
    (test : signedHasseStripTest m H X A D W Z) : ¬(realHasseSlice p d u h).Splits := by
  let a := (u^(m+d)).im
  let b := ((rotatedHasseSlice p d u).coeff (m-2)).im
  let q := realHasseSlice p d u h
  let T := (m:ℝ)*H^2*((m:ℝ)-X^2)+A
  obtain ⟨hx,criteria⟩ := test
  change (m:ℝ)*((m:ℝ)-1)*H^2+A<0 ∨ 0<D ∧
    ((W^2/D+Z)^m<(m:ℝ)^m*X^2*D^(m-2) ∨ T^m<(m:ℝ)^m*X^(2*m-2)*D^2 ∨
     T/X^2*(W^2+D*Z)<(m:ℝ)^2*D^2) at criteria
  have hapos : 0 < |a| := hx.trans_le hX
  have ha := abs_pos.mp hapos
  have hh₂ : h^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA' : -(2*a*b) ≤ A := hA
  rcases criteria with center|⟨hD,tests⟩
  · intro hs
    have v := signed_centered_moment_nonneg_of_hasse_splits p hp hm hd hc u hu h ha hs
    change 0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*a*b at v
    have hh' := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm₁))
    linarith only [v,hA',hh',center]
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  have xa : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have aunit : |a| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have a₂ : a^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) aunit 2
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (Nat.cast_nonneg m))
    (sub_le_sub_left xa (m:ℝ)) (sub_nonneg.mpr (a₂.trans hm₁))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg H))
  have hT : (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*b  ≤  T := by
    dsimp only [T]; linarith only [prod,hA']
  rcases tests with hr|hf|hM
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le (top ▸ hX) hD hDq hW hZ
    simpa only [deg] using hr
  · exact nonsplit_hasse_of_signed_product p hp hm hd hc u hu h X D T hx hX hD hDq hT hf
  · intro hs
    let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
    obtain ⟨r,_,_,_,hv,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have vnonneg : 0 ≤ V := by
      have hn : 0  ≤  (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
          2*q.coeff (q.natDegree-2)/q.leadingCoeff := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [deg,top,V] using hn
    have raw := realHasseSlice_moment p hp hm hd hc u hu h
    have vT : a^2*V ≤ T := by
      calc a^2*V=q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp only [V]; field_simp [ha]
           _  ≤  T := raw.le.trans hT
    have vbound : V ≤ T/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      ((mul_le_mul_of_nonneg_left xa vnonneg).trans ((mul_comm V (a^2)).le.trans vT))
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (T/X^2) hD hDq hW hZ
      (vnonneg.trans vbound) _ _ hs
    · simpa only [deg,top] using vbound
    · simpa only [deg] using hM


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_coefficient_envelope {x X X₁ b b₀ b₁ j j₀ B : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hx : X ≤ x) (hx₁ : x ≤ X₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) (hj : j₀ ≤ j) :
    -(2*B*b*x*j)  ≤  if 0 ≤ j₀ then -(2*B*b₀*X*j₀) else -(2*B*b₁*X₁*j₀) := by
  have hb' : 0 ≤ b := hb₀.trans hb
  have hx' : 0 ≤ x := hX.trans hx
  have base := mul_le_mul_of_nonneg_left hj (mul_nonneg (mul_nonneg (by positivity) hb') hx')
  split_ifs with hz
  · have v : 2*B*b₀*X*j₀  ≤  2*B*b*x*j₀ := by gcongr
    linarith only [base,v]
  · have v := mul_le_mul_of_nonpos_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2*B)) hx₁ hx'
        (mul_nonneg (by positivity) (hb'.trans hb₁))) (le_of_not_ge hz)
    linarith only [base,v]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseRatio (K : Type*) [DivisionSemiring K] (n d k : ℕ) : K :=
  (k.choose d:K)/(n.choose d:K)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseCoeffBound {K : Type*} [DivisionSemiring K] (n d : ℕ) (cap : ℕ→K) (j : ℕ) : K :=
  hasseRatio K n d (j+d) * cap (j+d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_im (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    ((rotatedHasseSlice p d u).coeff j).im =
      hasseRatio ℝ p.natDegree d (j+d)*(p.coeff (j+d)*u^(j+d)).im := by
  rw [rotatedHasseSlice_coeff,mul_assoc]
  have scalar : ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) =
      (hasseRatio ℝ p.natDegree d (j+d):ℂ) := by simp [hasseRatio]
  rw [scalar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_norm (p : ℂ[X]) (d : ℕ) (u : ℂ) (hu : ‖u‖=1) (j : ℕ) :
    ‖(rotatedHasseSlice p d u).coeff j‖ =
      hasseRatio ℝ p.natDegree d (j+d)*‖p.coeff (j+d)‖ := by
  simp [rotatedHasseSlice_coeff,hasseRatio,norm_mul,norm_div,norm_pow,hu]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseStripConstant {K : Type*} [Field K] (m n d : ℕ) (B : ℕ→K) (H S : K) (pair : Bool) : K :=
  S/(n.choose d:K) - if pair then evenSliceTail m B H else ∑ j ∈ range m, B (j+1)*H^(j+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseGridTest {K : Type*} [Field K] [LinearOrder K] (m d : ℕ) (cap : ℕ→K)
    (H X S A : K) (pair : Bool) : Prop :=
  let B := hasseCoeffBound (m+d) d cap
  signedHasseStripTest m H X A (hasseStripConstant m (m+d) d B H S pair)
    (hasseHeightCoefficient m 1 B H) (2*hasseHeightCoefficient m 2 B H)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasseGridTest_cast (m d : ℕ) (cap : ℕ→ℚ) (H X S A : ℚ) (pair : Bool)
    (ht : hasseGridTest m d cap H X S A pair) :
    hasseGridTest m d (fun j => (cap j:ℝ)) (H:ℝ) X S A pair := by
  let B := hasseCoeffBound (m+d) d cap
  have hB : hasseCoeffBound (m+d) d (fun j => (cap j:ℝ)) = fun j => (B j:ℝ) := by
    funext j
    simp [B,hasseCoeffBound,hasseRatio]
  have hcoef (j : ℕ) : hasseHeightCoefficient m j (fun k => (B k:ℝ)) (H:ℝ) =
      (hasseHeightCoefficient m j B H:ℚ) := by
    simp [hasseHeightCoefficient,Rat.cast_sum]
  have hconst : hasseStripConstant m (m+d) d (fun k => (B k:ℝ)) H S pair =
      (hasseStripConstant m (m+d) d B H S pair:ℚ) := by
    cases pair <;> simp [hasseStripConstant,evenSliceTail,Rat.cast_sum,apply_ite]
  unfold hasseGridTest
  dsimp only
  rw [hB,hcoef,hcoef,hconst]
  have ht' := signedHasseStripTest_cast m _ _ _ _ _ _ ht
  push_cast only [Rat.cast_mul,Rat.cast_ofNat] at ht'
  exact ht'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_grid_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (cap : ℕ→ℝ)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ cap j)
    {h H X S A : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|) (hS : S ≤ |(p.coeff d*u^d).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ A)
    (pair : Bool) (test : hasseGridTest m d cap H X S A pair) :
    if pair then (¬(realHasseSlice p d u h).Splits ∨ ¬(realHasseSlice p d u (-h)).Splits)
    else ¬(realHasseSlice p d u h).Splits := by
  let B := hasseCoeffBound (m+d) d cap
  have bounds (j : ℕ) (hj : 0<j) (hjm : j ≤ m) : ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j := by
    rw [rotatedHasseSlice_coeff_norm p d u hu j,hd]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by unfold hasseRatio; positivity)
  let D := hasseStripConstant m (m+d) d B H S pair
  have bad (t : ℝ) (ht : |t| ≤ H) (hD : D ≤ |(realHasseSlice p d u t).coeff 0|) :
      ¬(realHasseSlice p d u t).Splits :=
    nonsplit_hasse_of_strip_test p hp hm hd hc u hu ht hX hA hD
      (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 1) (by omega) u ht B bounds)
      (mul_le_mul_of_nonneg_left (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 2) hm u ht B bounds)
        (by norm_num : (0:ℝ) ≤ 2)) test
  have hdiv := div_le_div_of_nonneg_right hS (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ _)
  cases pair with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply bad h hh
    have e := hasse_constant_lower p d m hd u h H hh B bounds
    exact (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
  | true =>
    simp only [if_true]
    have e := hasse_opposite_constant_lower p d m hd u h H hh B bounds
    have choice : D  ≤  max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| :=
      (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
    rcases le_max_iff.mp choice with yes|yes
    · left; exact bad h hh yes
    · right; exact bad (-h) (by simpa only [abs_neg] using hh) yes

end EHP

open Finset

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired


namespace EHP
open Polynomial Complex
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]


end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates


namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magBin (Q : ℕ) (s : IntSpan) : ℕ := s.absLo.toNat*Q/65536
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def productBin (Q : ℕ) (s t : IntSpan) : ℤ := ((s.mul t).lo*(Q:ℤ))/4294967296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem magBin_le (Q : ℕ) (hQ : 0 < Q) (s : IntSpan) (x : ℝ)
    (hx : s.Contains (65536*x)) :
    (magBin Q s:ℝ)/Q  ≤  |x| := by
  have hn : 0 ≤ s.absLo := le_max_left ..
  have habs : (s.absLo:ℝ)  ≤  |65536*x| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at habs
  have hin : magBin Q s * 65536  ≤  s.absLo.toNat*Q := Nat.div_mul_le_self _ _
  have hr : (magBin Q s:ℝ)*65536  ≤  ((s.absLo.toNat:ℕ):ℝ)*Q := by exact_mod_cast hin
  rw [show ((s.absLo.toNat:ℕ):ℝ)=(s.absLo:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn] at hr
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem productBin_le (Q : ℕ) (hQ : 0 < Q) (s t : IntSpan) (x y : ℝ)
    (hx : s.Contains (65536*x)) (hy : t.Contains (65536*y)) :
    (productBin Q s t:ℝ)/Q  ≤  x*y := by
  have hm := (IntSpan.mul_mem hx hy).1
  have hi : productBin Q s t*4294967296  ≤  (s.mul t).lo*(Q:ℤ) := by
    unfold productBin
    omega
  have hr : (productBin Q s t:ℝ)*4294967296  ≤  ((s.mul t).lo:ℝ)*(Q:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

structure Grid where
  count : ℕ
  xDen : ℕ
  yDen : ℕ
  prodDen : ℕ
  heightDen : ℕ

/- Endpoints of both closed phase intervals in units of π/count. -/
structure Phase where
  topStart : ℕ
  topWidth : ℕ
  lowStart : ℕ
  lowWidth : ℕ

structure Bin where
  x : ℕ
  y : ℕ
  prod : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.bin (g : Grid) (n d : ℕ) (b : Phase) (i : ℕ) : Bin :=
  let X := sinBox g.count (n*i) n
  let Y := sinBox g.count (d*i+b.lowStart) (d+b.lowWidth)
  let T := sinBox g.count ((n-2)*i+b.topStart) (n-2+b.topWidth)
  ⟨magBin g.xDen X,magBin g.yDen Y,productBin g.prodDen X T⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def correction {K : Type*} [Field K] [LinearOrder K] (b lo hi A : K) : K :=
  -(2*b*((if 0 ≤ A then lo else hi)*A))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem correction_bound (b lo v hi A actual : ℝ) (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (hlo' : lo ≤ v) (hv : v ≤ hi) (ha : A ≤ actual) :
    -(2*b*(v*actual)) ≤ correction b lo hi A := by
  have pos := hlo.trans hlo'
  have hvA := mul_le_mul_of_nonneg_left ha pos
  unfold correction
  split_ifs with hA
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlo' hA).trans hvA) (by positivity))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_right hv (le_of_not_ge hA)).trans hvA) (by positivity))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.test (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Prop :=
  let B := hasseRatio ℚ (m+d) d (m+d-2)
  hasseGridTest m d caps ((h:ℚ)/g.heightDen) ((s.x:ℚ)/g.xDen)
    (lower*((s.y:ℚ)/g.yDen)) (correction B top (caps (m+d-2)) ((s.prod:ℚ)/g.prodDen)) pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Decidable (g.test m d caps lower top s h pair) := by
  unfold Grid.test hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.valid (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Prop :=
  h.1 ≤ h.2 ∧ (0 < h.1 → g.test m d caps lower top s h.1 false) ∧
    (0 < h.2 → g.test m d caps lower top s h.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Decidable (g.valid m d caps lower top s h) := by
  unfold Grid.valid
  infer_instance

end EHP.Certificates.FineStrip


noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Phase.Contains (b : Phase) (step φ γ : ℝ) : Prop :=
  φ∈Icc ((b.topStart:ℝ)*step) ((b.topStart+b.topWidth:ℕ)*step) ∧
  γ∈Icc ((b.lowStart:ℝ)*step) ((b.lowStart+b.lowWidth:ℕ)*step)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.mass (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (b : Phase) : ℕ :=
  ∑ i ∈ range g.count, let h := height (g.bin n d b i); h.1+h.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_bounds (k i l w : ℕ) (a θ φ : ℝ)
    (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hφ : φ∈Icc ((l:ℝ)*a) ((l+w:ℕ)*a)) :
    (k:ℝ)*θ+φ∈Icc ((k*i+l:ℕ)*a) ((k*i+l+(k+w):ℕ)*a) := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hφ.1
  have hr := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hφ.2
  constructor
  · convert hl using 1 <;> push_cast <;> ring
  · convert hr using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Grid.slice_of_test (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (p : ℂ[X]) (hp : p.Monic) (m d : ℕ)
    (hm : 3 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (caps : ℕ→ℚ)
    (v top : ℚ) (htop₀ : 0 ≤ top)
    (hcap : ∀j,d < j → j ≤ m+d → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (htop : (top:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (phase : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (b : Phase) (phasebox : b.Contains (Real.pi/g.count) φ γ) (i : ℕ)
    (hθ : θ∈Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)))
    (t : ℕ) (pa : Bool) (test : g.test m d caps v top (g.bin (m+d) d b i) t pa)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :
    if pa then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let u := exp ((θ:ℂ)*I)
  let s := g.bin n d b i
  let B := hasseRatio ℚ n d (n-2)
  let magX : ℚ := s.x/g.xDen
  let Y : ℚ := s.y/g.yDen
  let A : ℚ := s.prod/g.prodDen
  have bnd (k start width : ℕ) (β : ℝ)
      (hm' : β∈Icc ((start:ℝ)*(Real.pi/g.count)) ((start+width:ℕ)*(Real.pi/g.count))) :=
    phase_bounds k i start width _ θ β hθ hm'
  have θ₀ := bnd n 0 0 0 (by simp)
  simp only [add_zero] at θ₀
  have tX := sinBox_mem g.count (n*i) n gN _ θ₀.1 θ₀.2
  have tl := bnd d _ _ γ phasebox.2
  have tY := sinBox_mem g.count _ _ gN _ tl.1 tl.2
  have tt := bnd (n-2) _ _ φ phasebox.1
  have tT := sinBox_mem g.count _ _ gN _ tt.1 tt.2
  have castX : (magX:ℝ)=(s.x:ℝ)/g.xDen := by simp [magX]
  have castY : (Y:ℝ)=(s.y:ℝ)/g.yDen := by simp [Y]
  have castA : (A:ℝ)=(s.prod:ℝ)/g.prodDen := by simp [A]
  have lead : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (magX:ℝ) ≤ |(u^n).im| := by rw [lead,castX]; exact magBin_le _ gx _ _ tX
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| := by rw [castY]; exact magBin_le _ gy _ _ tY
  have hY : 0 ≤ (Y:ℝ) := by rw [castY]; positivity
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,low,Rat.cast_mul]
    exact mul_le_mul hlin hy hY (norm_nonneg _)
  have prod : (A:ℝ) ≤ Real.sin ((n:ℝ)*θ)*Real.sin ((n-2:ℕ)*θ+φ) := by
    rw [castA]; exact productBin_le _ ga _ _ _ _ tX tT
  have hB : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,show m-2+d=n-2 by dsimp only [n]; omega,hd,hB,
      show (p.coeff (n-2)*u^(n-2)).im = _ from coefficient_phase_projection _ (n-2) θ φ phase]
  have hcorr : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤ 
      ((correction B top (caps (n-2)) A:ℚ):ℝ) := by
    have cast : ((correction B top (caps (n-2)) A:ℚ):ℝ)=
        correction (B:ℝ) (top:ℝ) (caps (n-2):ℝ) (A:ℝ) := by
      unfold correction
      split_ifs <;> push_cast at * <;> first | rfl | norm_cast at *
    rw [cast,lead,subcoeff]
    convert correction_bound (B:ℝ) (top:ℝ) ‖p.coeff (n-2)‖ _ (A:ℝ) _
      (by rw [hB]; unfold hasseRatio; positivity) (by exact_mod_cast htop₀) htop
      (hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)) prod using 1 <;> ring
  have ok := hasseGridTest_cast m d caps ((t:ℚ)/g.heightDen) magX (v*Y)
    (correction B top (caps (n-2)) A) pa test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _ hcap hh hx hS hcorr pa ok

end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section

def localCheck (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  g.valid m 1 caps v top (g.bin (m+1) 1 b i) (heights i)

instance (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Decidable (localCheck g m caps v top b heights i) := by
  unfold localCheck
  infer_instance

theorem localWitness (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (gh : 0 < g.heightDen)
    (m : ℕ) (hm : 3 ≤ m) (caps : ℕ → ℚ) (v top : ℚ) (htop : 0 ≤ top)
    (b : Phase) (heights : ℕ → ℕ × ℕ) (units : ℕ)
    (checked : ∀ i < g.count, localCheck g m caps v top b heights i)
    (mass : units ≤ ∑ i ∈ range g.count, ((heights i).1+(heights i).2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hcap : ∀ j, 1 < j → j ≤ m+1 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff 1‖) (hsmall : (top:ℝ) ≤ ‖p.coeff (m+1-2)‖)
    (φ γ : ℝ) (phase : p.coeff (m+1-2)=(‖p.coeff (m+1-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff 1*exp ((t:ℂ)*I)).im|=‖p.coeff 1‖*|Real.sin (t+γ)|)
    (hb : b.Contains (Real.pi/g.count) φ γ) :
    ∃ A C : ℕ → ℝ,
      (∀ i < g.count, 0 ≤ A i ∧ A i ≤ C i) ∧
      (let bad := fun θ h : ℝ => ¬(realHasseSlice p 1 (exp ((θ:ℂ)*I)) h).Splits
       ∀ i < g.count, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)),
         (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
         (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
      (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤
        (Real.pi/g.count)*∑ i ∈ range g.count,(A i+C i) := by
  let A (i : ℕ) := ((heights i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((heights i).2:ℝ)/g.heightDen
  have pos (i : ℕ) (hi : i < g.count) : 0 ≤ A i ∧ A i ≤ C i := by
    have h : (heights i).1 ≤ (heights i).2 := (checked i hi).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : g.test m 1 caps v top (g.bin (m+1) 1 b i) t pair)
        (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :=
      g.slice_of_test gN gx gy ga p hp m 1 hm hd hc caps v top htop hcap hlin hsmall
        φ γ θ phase low b hb i hθ t pair ht h hh
    constructor
    · intro h hh
      have ht : 0 < (heights i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have y : |h| ≤ A i := by rw [abs_of_pos hh.1]; exact hh.2
      exact ⟨useTest _ false ((checked i hi).2.1 ht) h y,
        useTest _ false ((checked i hi).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
    · intro h hh
      have hpos : 0 < h := (pos i hi).1.trans_lt hh.1
      have ht : 0 < (heights i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hpos)
      have y : |h| ≤ C i := by rw [abs_of_pos hpos]; exact hh.2
      exact useTest _ true ((checked i hi).2.2 ht) h y
  · have sum : (units:ℝ) ≤ ∑ i ∈ range g.count,(((heights i).1:ℝ)+(heights i).2) := by exact_mod_cast mass
    have h := div_le_div_of_nonneg_right sum (Nat.cast_nonneg g.heightDen : (0:ℝ) ≤ g.heightDen)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [A,C,←add_div,sum_div] using h
end
end EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGrid : Grid := ⟨768,32,32,32,1024⟩
def localCaps : ℕ → ℚ
| 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0000,0x400000,0x240024410001,0x240024410002,0x330033420003,0x3e003e430004,0x480048440005,0x480048440106,0x500050450106,0x580058460107,0x580058460108,0x5f005f470109,0x66006648010a,0x6c006c49010b,0x7800724a020c,0x7d00784b020d,0x82007d4c020e,0x83007d4c020f,0x8600824d020f,0x8a00874e0210,0x8a00874e0211,0x8c008c4f0211,0x9e0090500312,0xa20095510313,0xa50099520314,0xa9009d530315,0xb4009d530415,0xb800a1540416,0xbc00a5550417,0xbf00a9560418,0xc200ad570419,0xc400b1580419,0xd200b158051a,0xd500b559051b,0xd700b559051c,0xd800b85a051c,0xe600b85a061d,0xe700bc5b061d,0xe900bc5b061e,0xeb00bf5c061e,0xf500bf5c071e,0xf700bf5c071f,0xf600bc5b071f,0xff00bc5b081f,0xfd00b85a081f,0xfc00b559081f,0x10300b559091f,0xff00b559091e,0xfe00b158091e,0xfc00ad57091e,0xf800ad57091d,0xf600a956091d,0xfc00a9560a1d,0xfa00a5550a1d,0xf600a5550a1c,0xf400a1540a1c,0xee009d530a1b,0xe70099520a1a,0xe50095510b19,0xe20090500b19,0xdb008c4f0b18,0xd400874e0b17,0xd200824d0b17,0xcd00824d0b16]
  | 1 => #[0xc5007d4c0b15,0xc8007d4c0c15,0xc000784b0c14,0xbe00784a0c14,0xb800784a0c13,0xb00077490c12,0xa70076480c11,0xaa007c480d11,0xa10079470d10,0x980075460d0f,0x920073460d0e,0x88006e450d0d,0x82006c450d0c,0x7e0068440d0c,0x780065440d0b,0x6e0060430e0a,0x620057420e09,0x5c0052420e08,0x55004d420e07,0x470041410e06,0x3f003b410e05,0x380035410e04,0x250023400f03,0x1a0019400f02,0xf000f400f01,0x400f00,0x3f0f00,0x3f0f01,0x3f1002,0x900083f1003,0x1e001b3f1004,0x2b00273f1005,0x3600313f1006,0x40003a3f1007,0x4900413f1008,0x53004a3f1109,0x5c00513f110a,0x6500573f110b,0x6d005d3f110c,0x73006340110c,0x7a006840110d,0x82006d40110e,0x89007140110f,0x8d007441110f,0x940079411110,0x9d007f411211,0xa00082421211,0xa70086421212,0xab0088431212,0xb2008c431213,0xb8008e431214,0xbb0091441214,0xc20093441215,0xc50095451215,0xce009c451316,0xd7009f461317,0xe000a3471318,0xe900a6481319,0xeb00a7491319,0xf200a849131a,0xf400a94a131a,0xfd00b04a141b,0xff00b14b141b,0x10800b24c141c]
  | 2 => #[0x10a00b34d141c,0x11100b44d141d,0x11300b44e141d,0x11500b54f141d,0x11b00b54f141e,0x11d00b650141e,0x12000bc50151e,0x12200bd51151e,0x12a00bd52151f,0x12c00be53151f,0x12e00be54151f,0x13200c555161f,0x13400c556161f,0x13600c557161f,0x12f00c557161e,0x13200cb57171e,0x12b00cb57171d,0x12d00cb58171d,0x12500ca57171c,0x11e00ca57171b,0x11800c957171a,0x11600c956171a,0x10f00c8561719,0x11100cd561819,0x10900ca551818,0x10200c9551817,0x10000c8541817,0xfa00c6541816,0xf100c3531815,0xe900bf521814,0xe200bd521813,0xdb00bb511912,0xd900b9501912,0xd200b6501911,0xd000b34f1911,0xc900b04f1910,0xc000aa4e190f,0xbd00a84d190f,0xb700a44d190e,0xae009d4c190d,0xa400964b190c,0x9a008e4a190b,0x91008649190a,0x86007e481909,0x7c0076471a08,0x760071471a07,0x6b0067461a06,0x660062451a06,0x590056441a05,0x530051441a04,0x450044431a03,0x3d003c421a03,0x360036421a02,0x240024411a01,0x401a00,0x3f1a00,0x3e1a00,0x3d1a01,0x3c1b02,0x3c1b03,0x3b1b03,0x3a1b04,0x391b05,0x391b06]
  | 3 => #[0x381b06,0x371b07,0x371b08,0x361b09,0x351b0a,0x341b0b,0xf0008341b0c,0x331b0c,0x210017331b0d,0x2d0022321b0e,0x430035321b0f,0x3b002e311c0f,0x4e003e311c10,0x5d004c311c11,0x560045301c11,0x650051301c12,0x6c00572f1c13,0x7900612f1c14,0x85006b2f1c15,0x9100742f1c16,0x9800782e1c17,0xa300802e1c18,0xae00882e1c19,0xb8008f2e1c1a,0xbc00922f1c1a,0xc600992f1c1b,0xd0009f2f1c1c,0xd200a22f1d1c,0xd500a5301d1c,0xdf00aa301d1d,0xe200ad311d1d,0xec00b2311d1e,0xef00b5321d1e,0xf200b7331d1e,0xfb00bc331d1f,0xfe00be341d1f,0x10000c0351d1f,0x10300c2361d1f,0x10600c4371d1f,0x10800c6381d1f,0x10b00c8391d1f,0x10e00ca3a1d1f,0x11000cc3b1d1f,0x10800c83b1d1e,0x10a00ca3c1d1e,0x10d00cc3d1d1e,0x10700ca3e1d1d,0x10a00cc3f1d1d,0x10600cd401e1c,0x10800cf411e1c,0x10000cb411e1b,0x10200cd421e1b,0xfa00c9421e1a,0xf400c6431e19,0xf700c8441e19,0xef00c4441e18,0xe700c0441e17,0xe900c2451e17,0xe100bd451e16,0xd900b9451e15,0xd200b4451e14,0xd400b6461e14,0xcd00b1461e13,0xc500ac461e12]
  | 4 => #[0xbd00a7461e11,0xb600a2461e10,0xae009d461e0f,0xa70097461e0e,0x9f0092461e0d,0x940088451e0c,0x8c0082451e0b,0x85007c451e0a,0x790072441e09,0x71006b441e08,0x690065441e07,0x5c0059431e06,0x550052431e05,0x460044421e04,0x3e003d421e03,0x350034411e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e03,0x3b1e04,0x3a1e05,0x391e06,0x381e06,0x381e07,0x371e08,0x361e09,0x351e0a,0x341e0a,0x341e0b,0x331e0c,0x321e0c,0x311e0d,0x120009301e0e,0x350029301e0f,0x27001b2f1e0f,0x3500272e1e10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x66004e291d15,0x6f0055281d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0x8d006c261d19,0x880067251d19,0x91006d241d1a,0x990072231d1b,0xa6007b231d1c,0xa10078221d1c,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e,0xb20082201d1e]
  | 5 => #[0xbe008a201d1f,0xba0086201c1f,0xb20082211c1e,0xb60085221c1e,0xba0088231c1e,0xae0080231c1d,0xb20084241c1d,0xb60087251c1d,0xab007f251c1c,0xaf0083261c1c,0xac007f261b1c,0xa4007b271b1b,0xa9007f281b1b,0x9d0076281b1a,0xa1007a291b1a,0x9a00762a1b19,0x9f007a2b1b19,0x9800762c1b18,0x9100712d1b17,0x9500752e1b17,0x8a006d2e1b16,0x8300682f1b15,0x88006d301b15,0x7c0064301b14,0x820069311b14,0x7b0064321b13,0x6d0058321a12,0x73005e331a12,0x6d005a341a11,0x670055351a10,0x610051361a0f,0x5b004d371a0e,0x56004a381a0d,0x48003e381a0c,0x510046391a0c,0x43003a391a0b,0x3e00363a1a0a,0x3a00333b1a09,0x2700213b1908,0x23001f3c1907,0x3c1906,0x22001e3d1906,0x3d1905,0x3d1904,0x3e1903,0x3e1902,0x3f1901,0x3f1900,0x401900,0x110010401901,0x1d001c401802,0x280027401803,0x330031401804,0x31002e3f1805,0x3c00393f1806,0x4700423f1807,0x51004b3f1808,0x5b00533f1809,0x5d00543e180a,0x66005b3e170b,0x6f00623e170c,0x69005c3d170c,0x7200643d170d,0x7b006b3d170e]
  | 6 => #[0x7f006d3c170f,0x83006f3b1710,0x8c00763b1711,0x8800713a1711,0x9100783a1712,0x8c0073391712,0x95007a391713,0x9a007c381714,0x980079381614,0x9d007c371615,0xa2007e361616,0xab0083361617,0xa70080351617,0xac0082341618,0xb20085331619,0xae0081321619,0xb3008431161a,0xb0008031151a,0xb6008230151b,0xb2007f2f151b,0xbc00842f151c,0xb800822e151c,0xbe00842d151d,0xba00812c151d,0xb6007e2b151d,0xbc007f2b141e,0xb9007c2a141e,0xb5007929141e,0xb1007628141e,0xbb007c28141f,0xb7007927141f,0xb4007626141f,0xab006e25131f,0xa7006b24131f,0xa3006723131f,0x93005b23121e,0x8e005822121e,0x82005022121d,0x76004723111c,0x68003d23111b,0x60003824111a,0x570033251119,0x5f0039261119,0x4f002e261118,0x51002e271018,0x3e0021271017,0x480029281017,0x34001a281016,0x270011291015,0x1600062a1014,0x2a00142b1014,0x2b1013,0x2c0f12,0x2d0f11,0x2e0f11,0x2e0f10,0x2f0f0f,0x300f0f,0x300f0e,0x310f0d,0x320e0c,0x330e0b,0x340e0a,0x350e0a]
  | 7 => #[0x350e09,0x360e08,0x370e07,0x380e06,0x380d06,0x390d05,0x3a0d04,0x3b0d03,0x3c0d03,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0c00,0x400c00,0x240024410c01,0x290028410c02,0x390037420c03,0x420040430c03,0x470044430c04,0x53004d440b05,0x5e0056450b06,0x68005d460b07,0x6d0060460b08,0x770065470b09,0x7c0067470b0a,0x80006a480b0a,0x85006b480b0b,0x8c006c490a0c,0x91006c490a0d,0x9a00724a0a0e,0x9f00724a0a0f,0xa200784b0a0f,0xa700784b0a10,0xac00784b0a11,0xb0007d4c0912,0xb5007d4c0913,0xba007d4c0914,0xbe007d4c0915,0xc600824d0916,0xc3007d4c0817,0xc600824d0817,0xca00824d0818,0xc8007d4c0818,0xcc007d4c0819,0xca007d4c071a,0xce007d4c071b,0xcc00784b071b,0xd000784b071c,0xd200724a071d,0xc900724a061d,0xc7006c49061d,0xcb006c49061e,0xc9006648061e,0xc7005f47061e,0xca005f47061f,0xbe005846051f,0xbc005045051f,0xba004844051f,0xb8003e43051f,0xab003e43041f,0xa9003342041f,0xa7002c41041f,0xa5002c40041f]
  | 8 => #[0xa2002c3f041f,0x9f002c3f041e,0x8d00213e031e,0x8a00213d031e,0x8300203c031d,0x7000163c021d,0x6d00153b021d,0x6a00153b021c,0x6500143a021c,0x5d001339021b,0x59001339021a,0x53001138021a,0x300005380119,0x250003370119,0x1c0002370118,0xe0000370117,0x360116,0x360015,0x360014,0x360013,0x360012,0x360011,0x360010,0x36000f,0x37000f,0x37000e,0x37000d,0x37000c,0x38000b,0x38000a,0x390009,0x390008,0x390007,0x3a0006,0x3b0005,0x3b0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0200,0x400300,0x240024410301,0x250024410302,0x340033420303,0x41003e430304,0x4d0048440405,0x500048440406,0x560050450406,0x600058460407,0x630058460408,0x6b005f470409,0x73006648040a,0x7b006c49040b,0x8500724a050c,0x8c00784b050d,0x93007d4c050e,0x97007d4c050f,0x9a00824d050f,0xa000874e0510,0xa800874e0611,0xab008c4f0611,0xb10090500612,0xb70095510613]
  | 9 => #[0xbd0099520614,0xc2009d530615,0xc7009d530715,0xcd00a1540716,0xd300a5550717,0xd800a9560718,0xde00ad570719,0xe000b1580719,0xe900b158081a,0xee00b559081b,0xf200b559081c,0xf400b85a081c,0xfd00b85a091d,0xff00bc5b091d,0x10300bc5b091e,0x10400bf5c091e,0x10b00bf5c0a1e,0x10e00bf5c0a1f,0x10d00bc5b0a1f,0x11300bc5b0b1f,0x11100b85a0b1f,0x10f00b5590b1f,0x10b00b5590b1e,0x10e00b1580c1e,0x10c00ad570c1e,0x10800ad570c1d,0x10600a9560c1d,0x10800a5550d1d,0x10300a5550d1c,0x10100a1540d1c,0xfa009d530d1b,0xf30099520d1a,0xec0095510d19,0xed0090500e19,0xe5008c4f0e18,0xdd00894e0e17,0xdb00894d0e17,0xd600894d0e16,0xce00884c0e15,0xc8008e4b0f14,0xc5008d4a0f14,0xbf008c4a0f13,0xb70089490f12,0xae0086480f11,0xa50082470f10,0x9b007d460f0f,0x9d008046100f,0x96007d46100e,0x8d007745100d,0x86007445100c,0x82007044100c,0x7c006c44100b,0x70006443100a,0x65005a421009,0x5e0056421108,0x570051421107,0x490044411106,0x41003d411105,0x390037411104,0x250024401103,0x1b001a401102,0xf000f401101,0x401100,0x3f1200]
  | 10 => #[0x3f1201,0x3f1202,0xc000b3f1203,0x20001d3f1204,0x2d00293f1205,0x3900343f1306,0x43003d3f1307,0x4c00453f1308,0x56004d3f1309,0x5f00543f130a,0x67005b3f130b,0x7000613f130c,0x75006640130c,0x7e006e40140d,0x86007340140e,0x8e007940140f,0x92007c41140f,0x990081411410,0xa10085411411,0xa40088421411,0xab008c421412,0xae008e431412,0xb50092431413,0xbc0096431414,0xc1009b441514,0xc8009e441515,0xcb00a0451515,0xd200a3451516,0xdb00a8461517,0xe500ac471518,0xee00af481519,0xf200b5491619,0xf900b749161a,0xfb00b84a161a,0x10200ba4a161b,0x10400bb4b161b,0x10d00bd4c161c,0x10f00be4d161c,0x11600bf4d161d,0x11800c04e161d,0x11a00c14f161d,0x12300c74f171e,0x12500c850171e,0x12700c851171e,0x13000ca52171f,0x13100ca53171f,0x13300ca54171f,0x13500cb55171f,0x13800d155181f,0x13900d156181f,0x13b00d257181f,0x13400d157181e,0x13000d657191d,0x13200d758191d,0x12900d557191c,0x12200d457191b,0x11c00d357191a,0x11a00d256191a,0x11300d1561919,0x10b00cf551918,0x10c00d3551a18,0x10600d1551a17,0x10400cf541a17,0xfd00cd541a16]
  | 11 => #[0xf400c9531a15,0xec00c5521a14,0xe500c2521a13,0xdc00bd511a12,0xda00bb501a12,0xd300b8501a11,0xd100b64f1a11,0xca00b24f1a10,0xc100ac4e1a0f,0xbf00ab4d1b0f,0xb900a74d1b0e,0xaf00a04c1b0d,0xa600984b1b0c,0x9c00914a1b0b,0x920088491b0a,0x870080481b09,0x7d0076471b08,0x760071471b07,0x6b0067461b06,0x660062451b06,0x5a0057441b05,0x530051441b04,0x450044431b03,0x3d003c421b03,0x360036421b02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x3c1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x391c05,0x391c06,0x381c06,0x371c07,0x371c08,0x361c09,0x351c0a,0x341c0b,0x15000d341c0c,0x331c0c,0x25001b331c0d,0x310025321c0e,0x450038321c0f,0x3e0031311d0f,0x500041311d10,0x5f004e311d11,0x580047301d11,0x670054301d12,0x6e00592f1d13,0x7b00642f1d14,0x88006e2f1d15,0x9300772f1d16,0x9a007b2e1d17,0xa500832e1d18,0xb0008b2e1d19,0xba00922e1d1a,0xbe00952f1d1a,0xc8009c2f1d1b,0x10000c1341e1f,0x10300c3351e1f]
  | 12 => #[0x10600c5361e1f,0x10800c7371e1f,0x10b00c9381e1f,0x10e00cb391e1f,0x11000cd3a1e1f,0x11300cf3b1e1f,0x10a00cb3b1e1e,0x10d00cd3c1e1e,0x10f00cf3d1e1e,0x10900cd3e1e1d,0x10c00cf3f1e1d,0x3f1d00,0x3e1d00,0x3d1d01,0x3d1d02,0x3c1d03,0x3b1d03,0x3b1d04,0x3a1d05,0x391d06,0x381d06,0x381d07,0x371d08,0x361d09,0x351d0a,0x341d0a,0x341d0b,0x331d0c,0x321d0c,0x311d0d,0x70001301d0e,0x320025301d0f,0x2200172f1d0f,0x3100242e1d10,0x820063271c18,0x7d005e261c18,0x8a0068261c19,0x850064251c19,0x8e0069241c1a,0x96006f231c1b,0xa20078231c1c,0x9e0074221c1c,0xaa007d221c1d,0xa60079211c1d,0xae007e201c1e,0xb70082201b1f,0xaf007e211b1e,0xb30081221b1e,0xb70084231b1e,0xa80079231a1d,0xac007c241a1d,0xb00080251a1d,0xa50078251a1c,0xa9007c261a1c,0xa10077271a1b,0xa6007b281a1b,0x9a0073281a1a,0x9f0077291a1a,0x9700732a1a19,0x9c00772b1a19,0x9500722c1a18,0x92006f2c1918,0x8c006b2d1917,0x90006f2e1917]
  | 13 => #[0x8500672e1916,0x7e00632f1915,0x830067301915,0x78005e301914,0x7d0063311914,0x77005f321913,0x6b0056321912,0x71005b331912,0x6b0057341911,0x650053351910,0x5f004f36190f,0x5d004d36180f,0x58004937180e,0x52004638180d,0x45003a38180c,0x4d004239180c,0x3f003639180b,0x3b00333a180a,0x3700303b1809,0x2500203b1808,0x22001e3c1807,0x3c1806,0x1f001c3d1706,0x3d1705,0x3d1704,0x3e1703,0x3e1702,0x3f1701,0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x270026401603,0x320030401604,0x30002d3f1605,0x3b00373f1606,0x4500403f1607,0x4f00493f1608,0x5900513f1609,0x5b00523e160a,0x6400593e160b,0x6e00613e160c,0x6600593d150c,0x6f00603d150d,0x7800673d150e,0x7c00693c150f,0x80006a3b1510,0x8900713b1511,0x84006c3a1511,0x8d00733a1512,0x88006e391512,0x8f0071391413,0x930073381414,0x980075371415,0x9d0077361416,0xa6007c361417,0xa20079351417,0xa7007b341418,0xac007d331419,0xa50076321319,0xaa007831131a,0xaf007a30131b,0xab00772f131b]
  | 14 => #[0xb5007c2f131c,0xb100792e131c,0xb6007b2d131d,0xaf00732c121d,0xab00702b121d,0xb400752b121e,0xb100722a121e,0xad006f29121e,0xa9006c28121e,0xb3007128121f,0xaa006927111f,0xa6006626111f,0xa2006325111f,0x9e006024111f,0x94005723101f,0x89005023101e,0x84004c22101e,0x71003e220f1d,0x69003a230f1c,0x5b0031230f1b,0x4b0025240e1a,0x42001f250e19,0x4b0027260e19,0x380019260e18,0x430021270e18,0x2c0012270e17,0x39001c280e17,0x280d16,0x290d15,0x2a0d14,0x2b0d14,0x2b0d13,0x2c0d12,0x2d0d11,0x2e0c11,0x2e0c10,0x2f0c0f,0x300c0f,0x300c0e,0x310c0d,0x320c0c,0x320b0c,0x330b0b,0x340b0a,0x350b0a,0x350b09,0x360b08,0x370b07,0x380b06,0x390a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3c0a02,0x3d0a01,0x3e0a00,0x3f0a00,0x400900,0x240024410901,0x280027410902,0x380036420903,0x41003e430903,0x450041430904,0x51004a440905]
  | 15 => #[0x5c0052450906,0x5b0050450806,0x650058460807,0x6a0058460808,0x73005f470809,0x78005f47080a,0x7c006648080a,0x80006648080b,0x87006c49070c,0x8b006c49070d,0x9300724a070e,0x9700724a070f,0x9a00784b070f,0x9e00784b0710,0xa300784b0711,0xa6007d4c0612,0xa9007d4c0613,0xad007d4c0614,0xb1007d4c0615,0xb700824d0616,0xb2007d4c0517,0xb400824d0517,0xb700824d0518,0xb5007d4c0518,0xb8007d4c0519,0xb1007d4c041a,0xb3007d4c041b,0xb100784b041b,0xb400784b041c,0xb400724a041d,0xa400724a031d,0xa3006c49031d,0xa4006c49031e,0xa3006648031e,0x8b005f47021e,0x8b005f47021f,0x8a005846021f,0x89005045021f,0x88004844021f,0x86003e43021f,0x64003e43011f,0x63003342011f,0x62002441011f,0x61000b40011f,0x5f000b3f011f,0x3f001e,0x3e001e,0x3d001e,0x3c001d,0x3b001d,0x3b001c,0x3a001c,0x39001b,0x39001a,0x38001a,0x380019,0x370019,0x370018,0x370017,0x360016,0x38010b,0x38010a,0x390109,0x390108]
  | 16 => #[0x390107,0x3a0106,0x3b0205,0x3b0204,0x3c0203,0x3d0202,0x3e0201,0x3e0200,0x3f0600,0x400600,0x240024410601,0x270025410602,0x370033420603,0x43003e430604,0x500048440705,0x540048440706,0x5a0050450706,0x640058460707,0x680058460708,0x71005f470709,0x7a006648070a,0x82006c49070b,0x8c00724a080c,0x9400784b080d,0x9c007d4c080e,0xa0007d4c080f,0xa300824d080f,0xaa00874e0810,0xb200874e0911,0xb4008c4f0911,0xbb0090500912,0xc20095510913,0xc90099520914,0xd0009d530915,0xd3009d530a15,0xda00a1540a16,0xe000a5550a17,0xe700a9560a18,0xed00ad570a19,0xef00b1580a19,0xf800b1580b1a,0xfe00b5590b1b,0x10200b5590b1c,0x10400b85a0b1c,0x10d00b85a0c1d,0x10f00bc5b0c1d,0x11300bc5b0c1e,0x11500bf5c0c1e,0x11a00bf5c0d1e,0x11e00bf5c0d1f,0x11d00bc5b0d1f,0x12100bc5b0e1f,0x12000b85a0e1f,0x11e00b5590e1f,0x11900b5590e1e,0x11b00b1580f1e,0x11900ad570f1e,0x11400ad570f1d,0x11200a9560f1d,0x11000a5550f1d,0x10b00a5550f1c,0x10c00a154101c,0x104009d53101b,0xfd009952101a]
  | 17 => #[0xf50099511019,0xf30099501019,0xed00a04f1118,0xe5009e4e1117,0xe3009e4d1117,0xdd009d4d1116,0xd4009b4c1115,0xcc00994b1114,0xc900974a1114,0xc5009a4a1213,0xbc0096491212,0xb30091481211,0xaa008c471210,0xa0008646120f,0x99008346120e,0x8f007c45120d,0x8a007a45130c,0x86007644130c,0x7f007144130b,0x74006843130a,0x68005e421309,0x600059421308,0x590053421307,0x4a0046411306,0x42003f411305,0x3b0038411404,0x270025401403,0x1c001b401402,0x100010401401,0x401400,0x3f1400,0x3f1501,0x3f1502,0x10000e3f1503,0x2200203f1504,0x2f002c3f1505,0x3a00363f1506,0x45003f3f1507,0x4e00483f1508,0x5800503f1509,0x6100573f150a,0x6200583f160a,0x6b005f3f160b,0x7300663f160c,0x79006b40160c,0x81007240160d,0x89007740160e,0x91007d40160f,0x95008041160f,0x9c0085411610,0xa4008a411611,0xa9008f421711,0xb00094421712,0xb30096431712,0xba009b431713,0xc2009f431714,0xc500a1441714,0xcc00a5441715,0xce00a7451715,0xd600aa451716,0xdf00af461717,0xeb00b7471818,0xf400bc481819,0xf600bd491819]
  | 18 => #[0xfe00bf49181a,0x10000c14a181a,0x10700c34a181b,0x10900c44b181b,0x11200c74c181c,0x11400c84d181c,0x11b00c94d181d,0x11f00cf4e191d,0x12100d04f191d,0x12800d14f191e,0x12a00d250191e,0x12c00d351191e,0x13500d552191f,0x13700d553191f,0x13800d654191f,0x13b00db541a1f,0x13d00dc551a1f,0x13e00dc561a1f,0x14000dd571a1f,0x13900dc571a1e,0x13400e0571b1d,0x13600e1581b1d,0x12d00df571b1c,0x12600de571b1b,0x11f00dc571b1a,0x11e00db561b1a,0x11700d9561b19,0x10e00d6551b18,0x10900d7551c17,0x10700d6541c17,0x10000d3541c16,0xf700cf531c15,0xee00ca521c14,0xe800c7521c13,0xdf00c1511c12,0xdc00bf501c12,0xd500bc501c11,0xd300b94f1c11,0xcc00b64f1c10,0xc300af4e1c0f,0xc000ad4d1c0f,0xba00a84d1c0e,0xb000a14c1c0d,0xa6009a4b1c0c,0x9d00924a1c0b,0x93008a491d0a,0x890081481d09,0x7e0078471d08,0x770072471d07,0x6c0068461d06,0x670063451d06,0x5a0058441d05,0x530051441d04,0x460045431d03,0x3e003d421d03,0x370036421d02,0x240024411d01,0x401d00,0x3c1d02,0x3a1d04,0x391d05,0x371e07,0x1e0016341e0c,0x2b0021331e0d]
  | 19 => #[0x36002b321e0e,0x4a003d321e0f,0x400033311e0f,0x520043311e10,0x610051311e11,0x5a004a301e11,0x690056301e12,0x71005c2f1e13,0x7e00672f1e14,0x8a00702f1e15,0x9500792f1e16,0x9c007e2e1e17,0xa700862e1e18,0xb2008e2e1e19,0xbd00952e1e1a,0xc000982f1e1a,0xca009f2f1e1b,0xd400a52f1e1c,0xd800a8301e1c,0xe100ae301e1d,0xe500b0311e1d,0xf100b9311f1e,0xee00b6311e1e,0xf100b8321e1e,0xf300bb321f1e,0xf400ba331e1e,0xfd00bf331e1f,0x10200c5341f1f,0x10500c7351f1f,0x10800c9361f1f,0x10b00cb371f1f,0x10d00cd381f1f,0x11000cf391f1f,0x11200d13a1f1f,0x11500d33b1f1f,0x10c00cf3b1f1e,0x10f00d13c1f1e,0x11100d23d1f1e,0x10b00d03e1f1d,0x10e00d23f1f1d,0x10800d0401f1c,0x10a00d2411f1c,0x10200ce411f1b,0x10400d0421f1b,0xfc00cc421f1a,0xf600c9431f19,0xf800cb441f19,0xe800c2441f17,0xdb00bb451f15,0xab007a201b1e,0xb3007e201a1f,0xac007a211a1e,0xb0007d221a1e,0xb40080231a1e,0x97006f28191a,0x9c007329191a,0x95006f2a1919,0x9900732b1919,0x74005d321813,0x680053321812,0x6e0059331812,0x680055341811,0x630051351810,0x3900313a170a]
  | 20 => #[0x35002e3b1709,0x23001e3b1708,0x20001c3c1707,0x3c1706,0x3e1602,0x3f1601,0x3f1600,0x401600,0x100010401601,0x1c001c401602,0x31002f401504,0x5a00503e150a,0x6300583e150b,0x6c005f3e150c,0x6e005e3d140d,0x7700653d140e,0x7a00663c140f,0x7e00683b1410,0x87006e3b1411,0x82006a3a1411,0x8b00703a1412,0x86006b391412,0x8d006e391313,0x910070381314,0x960072371315,0x9a0074361316,0xa30079361317,0x9f0075351317,0xa40077341318,0xa90079331319,0xa10071321219,0xa7007331121a,0xac007530121b,0xa800722f121b,0xb100772f121c,0xad00742e121c,0xb300762d121d,0xab006e2c111d,0xa7006b2b111d,0xb000702b111e,0xac006d2a111e,0xa8006a29111e,0xa4006728111e,0xae006c28111f,0xa5006327101f,0xa1006026101f,0x9d005d25101f,0x98005a24101f,0x930054240f1f,0x8e0051230f1f,0x83004a230f1e,0x7d0046220f1e,0x770040220e1e,0x6a0038220e1d,0x630034230e1c,0x4b0023230d1b,0x42001e240d1a,0x380018250d19,0x43001f260d19,0x2d0011260d18,0x3a001a270d18,0x270c17,0x23000b280c17,0x280c16]
  | 21 => #[0x290c15,0x2a0c14,0x2b0c14,0x2b0c13,0x2c0b12,0x2d0b11,0x2e0b11,0x2e0b10,0x2f0b0f,0x300b0f,0x300a0e,0x310a0d,0x320a0c,0x330a0b,0x340a0a,0x350a0a,0x350a09,0x360a08,0x370907,0x380906,0x390905,0x3a0904,0x3b0903,0x3c0903,0x3c0902,0x3d0801,0x3e0800,0x3f0800,0x400800,0x240024410801,0x280026410802,0x370034420703,0x40003e430703,0x44003e430704,0x74005f47060a,0x78006648060a,0x7c006648060b,0x84006c49060c,0x88006c49060d,0x9000724a060e,0x9400724a060f,0x9300784b050f,0x9700784b0510,0x9a00784b0511,0xa1007d4c0512,0xa4007d4c0513,0xa1007d4c0414,0xa4007d4c0415,0xa900824d0416,0xa9007d4c0417,0xac00824d0417,0xae00824d0418,0xac007d4c0418,0xa1007d4c0319,0xa3007d4c031a,0xa5007d4c031b,0x8d00784b021b,0x8e00784b021c,0x8d00724a021d,0x8c006c49021d,0x8d006c49021e,0x6c006c49011e,0x66006648011e,0x66005f47011e]
  | 22 => #[0x66005f47011f,0x66005846011f,0x50005045001f,0x48004844001f,0x3e003e43001f,0x33003342001f,0x24002441001f,0x40001f,0x3f001f,0x180002360215,0x360214,0x360213,0x360212,0x360211,0x360310,0x36030f,0x37030f,0x37030e,0x37030d,0x37030c,0x37040c,0x38040b,0x38040a,0x390409,0x390408,0x390407,0x3a0406,0x3b0505,0x3b0504,0x3c0503,0x3d0502,0x3e0501,0x3e0500,0x3f0700,0x400700,0x240024410701,0x270026410702,0x380035420803,0x450040430804,0x510049440805,0x55004b440806,0x6b0059460908,0x74005f470909,0x7d006648090a,0x86006c49090b,0x8e00724a090c,0x9600784b090d,0xa0007d4c0a0e,0xa5007d4c0a0f,0xa800824d0a0f,0xb000874e0a10,0xb400874e0a11,0xb7008c4f0a11,0xbe0090500a12,0xc50095510a13,0xcf0099520b14,0xd6009d530b15,0xdd00a1540b16,0xe400a5550b17,0xee00a9560c18,0xf500ad570c19,0xf700b1580c19,0xfc00b1580c1a,0x10200b5590c1b]
  | 23 => #[0x10600b5590d1b,0x10b00b5590d1c,0x10d00b85a0d1c,0x11100b85a0d1d,0x11300bc5b0d1d,0x11800bc5b0d1e,0x11c00bc5b0e1e,0x11e00bf5c0e1e,0x12300bf5c0e1f,0x12500bc5b0f1f,0x12400b85a0f1f,0x12600b559101f,0x12000b559101e,0x11f00b158101e,0x11d00ad57101e,0x11700ad57101d,0x11500a956101d,0x11900a956111d,0x11700a555111d,0x11100a555111c,0x10f00a154111c,0x10700a153111b,0x10000a152111a,0xfa00a7511219,0xf800a7501219,0xf000a64f1218,0xe800a44e1217,0xe500a34d1217,0xdf00a34d1216,0xd700a04c1215,0xd000a14b1314,0xcd00a04a1314,0xc7009e4a1313,0xbe0099491312,0xb50094481311,0xab008f471310,0xa1008946130f,0x9b008546130e,0x92008045140d,0x8b007b45140c,0x87007844140c,0x80007344140b,0x75006a43140a,0x680060421409,0x61005a421408,0x590053421407,0x4c0047411506,0x430040411505,0x3b0039411504,0x270026401503,0x1c001b401502,0x100010401501,0x401500,0x3f1500,0x3f1602,0x11000f3f1603,0x2200203f1604,0x5a00523f1709,0x63005a3f170a,0x6c00613f170b,0x7500683f170c,0x7a006d40170c,0x82007340170d,0x8a007940170e]
  | 24 => #[0x92007f40170f,0x96008241170f,0x9e0087411710,0xa7008e411811,0xaa0091421811,0xb20096421812,0xb50099431812,0xbc009d431813,0xc400a1431814,0xc600a4441814,0xce00a8441815,0xd000aa451815,0xd700ad451816,0xe100b3461817,0xed00bb471918,0xf600bf481919,0xf800c1491919,0x10000c349191a,0x10200c54a191a,0x10900c74a191b,0x10b00c84b191b,0x11400cb4c191c,0x11600cd4d191c,0x11d00ce4d191d,0x12300d54f1a1d,0x12b00d64f1a1e,0x12d00d7501a1e,0x12e00d8511a1e,0x13700da521a1f,0x13900da531a1f,0x13f00e1551b1f,0x14100e1561b1f,0x14200e2571b1f,0x13b00e1571b1e,0x12f00e3571c1c,0x12800e2571c1b,0x12100e0571c1a,0x11f00df561c1a,0x11800dd561c19,0x11000da551c18,0xe000c3511d12,0xdd00c1501d12,0xd700be501d11,0xd400bb4f1d11,0xcd00b74f1d10,0xc400b14e1d0f,0xc100ae4d1d0f,0xbb00aa4d1d0e,0xb100a24c1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x3c1e02,0x3a1e04,0x391e05,0xb400902e1f19,0xcd00a22f1f1b,0xd700a82f1f1c,0xda00ab301f1c,0xe400b1301f1d,0xe700b3311f1d,0xf600be331f1e,0x10000c3331f1f,0x4500342e1c11,0x3a002b2d1c11]
  | 25 => #[0x4500342c1c12,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x93006b231b1b,0x9f0074231b1c,0x9b0070221b1c,0xa70079221b1d,0xa30075211b1d,0xac007922191e,0xb0007c23191e,0xa5007523191d,0xa9007824191d,0xad007c25191d,0xa1007425191c,0xa6007826191c,0x9e007427191b,0xa3007728191b,0x92006c2a1819,0x9600702b1819,0x8f006c2c1818,0x8900682d1817,0x8e006c2e1817,0x8200642e1816,0x7c00602f1815,0x810064301815,0x75005b301814,0x7b0060311814,0x660050321712,0x6c0056331712,0x660052341711,0x60004e351710,0x5b004b36170f,0x56004737170e,0x51004438170d,0x43003838170c,0x4c004039170c,0x3c003239160b,0x37002f3a160a,0x34002d3b1609,0x21001c3b1608,0x1f001a3c1607,0x3c1606,0x1e001a3d1606,0x3d1605,0x3d1604,0x3e1503,0x3e1502,0x31002f401404,0x2e002b3f1405,0x3900353f1406,0x44003e3f1407,0x4d00473f1408,0x57004e3f1409,0x59004f3e140a,0x6100553e130b,0x6a005b3e130c,0x6300553d130c,0x6c005c3d130d,0x7500633d130e]
  | 26 => #[0x7800643c130f,0x7c00653b1310,0x85006b3b1311,0x8000673a1311,0x89006d3a1312,0x820065391212,0x8a006b391213,0x8f006d381214,0x93006e371215,0x970070361216,0xa00075361217,0x9c0071351217,0xa10073341218,0x9d006f341118,0xa20070331119,0x9e006d321119,0xa3006f31111a,0xa8007030111b,0xa4006d2f111b,0xad00722f111c,0xa5006a2e101c,0xaa006b2d101d,0xa600682c101d,0xa200652b101d,0xab006a2b101e,0xa800672a101e,0xa3006429101e,0x9e005f290f1e,0x9a005b280f1e,0xa40060280f1f,0xa0005d270f1f,0x9c005a260f1f,0x970057250f1f,0x910051250e1f,0x8d004e240e1f,0x88004a230e1f,0x75003d230d1e,0x700039220d1e,0x620031220d1d,0x520025230c1c,0x41001b230c1b,0x370015240c1a,0x2c000f250c19,0x1a0005250b19,0x2c000f260b19,0x260b18,0x1f0008270b18,0x270b17,0xa0001280b17,0x280b16,0x290a15,0x2a0a14,0x2b0a14,0x2b0a13,0x2c0a12,0x2d0a11,0x2e0a11,0x2e0910,0x2f090f,0x30090f,0x30090e,0x31090d,0x32090c,0x33090b]
  | 27 => #[0x34080a,0x35080a,0x350809,0x360808,0x370807,0x380806,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3c0702,0x3d0701,0x3e0700,0x3f003e430603,0x4f0048440605,0x590050450606,0x580050450506,0x610058460507,0x650058460508,0x6e005f470509,0x72005f47050a,0x76006648050a,0x7a006648050b,0x7e006c49040c,0x81006c49040d,0x8800724a040e,0x8c00724a040f,0x8f00784b040f,0x9200784b0410,0x9500784b0411,0x93007d4c0312,0x96007d4c0313,0x98007d4c0314,0x9a007d4c0315,0x8a007d4c0215,0x8d00824d0216,0x8c007d4c0217,0x8d00824d0217,0x8e00824d0218,0x8d007d4c0218,0x8d007d4c0219,0x7d007d4c011a,0x7d007d4c011b,0x7800784b011b,0x7800784b011c,0x7200724a011d,0x7200724a001d,0x6c006c49001d,0x6c006c49001e,0x66006648001e,0x5f005f47001e,0x5f005f47001f,0x58005846001f,0x59000b3d011e,0x54000a3c011d,0x50000a3b011d,0x4d000a3b011c,0x4900093a011c,0x4e0010380219,0x47000e370219,0x41000d370218,0x4d0016370317,0x3e0010360316,0x34000d360315]
  | 28 => #[0x290009360314,0x3a0013360414,0x2f000e360413,0x200008360412,0x360411,0x360410,0x36040f,0x37040f,0x37050e,0x37050d,0x37050c,0x38050b,0x38050a,0x390609,0x390608,0x390607,0x3a0606,0x3b0605,0x3b0604,0x3c0603,0x3d0702,0x3e0701,0x3f0900,0x52004c440a05,0x57004f440a06,0x5d0054450a06,0x67005b460a07,0x6c005d460a08,0x760062470a09,0x7f0066480a0a,0x88006c490a0b,0x9200724a0b0c,0x9a00784b0b0d,0xa2007d4c0b0e,0xa7007d4c0b0f,0xaa00824d0b0f,0xb200874e0b10,0xb700874e0b11,0xb9008c4f0b11,0xc30090500c12,0xcb0095510c13,0xd20099520c14,0xd9009d530c15,0xe300a1540d16,0xea00a5550d17,0xf100a9560d18,0xf800ad570d19,0xfa00b1580d19,0xff00b1580d1a,0x10300b1580e1a,0x10a00b5590e1b,0x10f00b5590e1c,0x11000b85a0e1c,0x11600b85a0e1d,0x11700bc5b0e1d,0x11b00bc5b0f1d,0x12000bc5b0f1e,0x12200bf5c0f1e,0x12700bf5c0f1f,0x12b00bf5c101f,0x12900bc5b101f,0x12800b85a101f,0x12b00b85a111f,0x12a00b559111f]
  | 29 => #[0x12400b559111e,0x12200b158111e,0x12000ad57111e,0x11b00ad57111d,0x11c00a956121d,0x11a00a955121d,0x11400a955121c,0x11200a954121c,0x10a00a853121b,0x10200a852121a,0xfd00ae511319,0xfb00ad501319,0xf200ac4f1318,0xea00aa4e1317,0xe700a94d1317,0xe100a84d1316,0xd900a54c1315,0xd200a54b1414,0xcf00a44a1414,0xc900a14a1413,0xbf009c491412,0xb60097481411,0xad0091471410,0xa3008b46140f,0x9c008746140e,0x93008245150d,0x8c007d45150c,0x88007944150c,0x81007444150b,0x76006b43150a,0x690061421509,0x62005b421508,0x5a0054421507,0x4c0048411606,0x440041411605,0x3b0039411604,0x3f1702,0x1100103f1703,0x2300213f1704,0x30002d3f1705,0x3c00383f1706,0x4600413f1707,0x50004a3f1708,0x7b006e40180c,0x83007540180d,0x8c007b40180e,0x94008140180f,0x97008441180f,0x9f0089411810,0xc800a6441914,0xcf00aa441915,0xd200ad451915,0xd900b0451916,0xe300b6461917,0x11600d04c1a1c,0x11800d14d1a1c,0x12000d34d1a1d,0x12200d44e1a1d,0x13c00df531b1f,0x13d00e0541b1f,0x13600e5571c1d,0x13800e5581c1d,0x10400ca401d1c,0x10600cc411d1c]
  | 30 => #[0xfe00c8411d1b,0x10000ca421d1b,0xf800c6421d1a,0xf300c4431d19,0xf500c5441d19,0xed00c1441d18,0xe500bd441d17,0xe800bf451d17,0xe000bb451d16,0xd800b6451d15,0xd000b2451d14,0xd300b4461d14,0xcb00af461d13,0xc400ab461d12,0xbc00a6461d11,0xb500a1461d10,0xad009b461d0f,0xa60096461d0e,0x9e0090461d0d,0x930087451d0c,0x8c0081451d0b,0x84007b451d0a,0x780070441c09,0x70006a441c08,0x690064441c07,0x5c0058431c06,0x540051431c05,0x450044421c04,0x3e003c421c03,0x350033411c03,0x2c002b411c02,0x3d1c02,0x3b1c04,0x3a1c05,0x381c07,0x341b0a,0x321b0c,0x311b0d,0x301b0e,0x2b001e301b0f,0x17000c2f1b0f,0x29001c2e1b10,0x4100312e1b11,0x3600272d1b11,0x4200302c1b12,0x4c00392b1b13,0x5e00472b1b14,0x53003d2a1a14,0x5c0044291a15,0x65004b281a16,0x740056281a17,0x6e0051271a17,0x7c005c271a18,0x770057261a18,0x840061261a19,0x7f005d251a19,0x870062241a1a,0x8f0067231a1b,0x99006d23191c,0x94006922191c,0xa0007122191d,0x9c006d21191d,0xa8007621191e,0xa4007220191e]
  | 31 => #[0xb0007a20191f,0xac007620181f,0xa8007120171f,0xa0006d21171e,0xa5007022171e,0xa9007423171e,0x9d006c23171d,0xa2007024171d,0xa6007425171d,0x9a006c25171c,0x9f007026171c,0x98006c27171b,0x99006c28161b,0x8d006428161a,0x92006829161a,0x8b00642a1619,0x9000682b1619,0x8900642c1618,0x8300612d1617,0x8800652e1617,0x7c005d2e1616,0x7600592f1615,0x79005b301515,0x6d0052301514,0x730057311514,0x6d0053321513,0x60004a321512,0x670050331512,0x61004c341511,0x5c0049351510,0x57004536150f,0x54004336140f,0x4f004037140e,0x4a003d38140d,0x3c003038140c,0x46003a39140c,0x38002d39140b,0x34002b3a140a,0x3000293b1409,0x1d00173b1408,0x1b00163c1407,0x3c1306,0x1900153d1306,0x3d1305,0x3d1304,0x3e1303,0x3e1302,0x3f1301,0x3f1300,0x401200,0xf000f401201,0x1b001b401202,0x260024401203,0x30002d401204,0x3800333f1206,0x3700323f1106,0x41003b3f1107,0x4a00433f1108,0x55004a3e110a,0x5e00513e110b,0x6700573e110c,0x6000513d110c,0x6900583d110d,0x72005e3d110e]
  | 32 => #[0x73005c3c100f,0x76005d3b1010,0x7e00623b1011,0x79005e3a1011,0x8200633a1012,0x7d005f391012,0x850064391013,0x890065381014,0x860061380f14,0x8a0062370f15,0x8e0063360f16,0x970068360f17,0x920064350f17,0x960065340f18,0x9b0066330f19,0x92005e320e19,0x97005f310e1a,0x9b0060300e1b,0x97005d2f0e1b,0xa000612f0e1c,0x9c005f2e0e1c,0x9b005a2d0d1d,0x9700572c0d1d,0x9300542b0d1d,0x9c00582b0d1e,0x9800552a0d1e,0x930052290d1e,0x8f004f280d1e,0x92004d280c1f,0x8d004a270c1f,0x890047260c1f,0x840043250c1f,0x7c003c250b1f,0x770039240b1f,0x710035230b1f,0x5b0026230a1e,0x540021220a1e,0x440019220a1d,0x2b000b23091c,0x23091b,0x24091a,0x250919,0x250819,0x260819,0x260818,0x270818,0x270817,0x280817,0x280816,0x290715,0x2a0714,0x2b0714,0x2b0713,0x2c0712,0x2d0711,0x2e0711,0x2e0610,0x2f060f,0x30060f,0x30060e,0x31060d,0x32060c,0x33060b,0x34050a]
  | 33 => #[0x35050a,0x350509,0x360508,0x370507,0x380506,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3c0402,0x3d0401,0x3e0400,0x3f0400,0x3e003e430303,0x490048440205,0x520050450206,0x5b0058460207,0x5d0058460208,0x65005f470209,0x67005f47020a,0x6b006648020a,0x6e006648020b,0x6c006c49010c,0x6c006c49010d,0x7200724a010e,0x7200724a010f,0x7800784b010f,0x7800784b0110,0x7800784b0111,0x7800784b0011,0x7d007d4c0012,0x7d007d4c0013,0x7d007d4c0014,0x7d007d4c0015,0x8200824d0016,0x7d007d4c0017,0x8200824d0017,0x8200824d0018,0x7d007d4c0018,0x7d007d4c0019,0x7d007d4c001a,0x7d007d4c001b,0x7800784b001b,0x7800784b001c,0x7c00163f021e,0x7900163e021e,0x7600163d021e,0x7c00203b031c,0x78001f3a031c,0x6f001e39031b,0x6a001d39031a,0x73002638041a,0x6d0025380419,0x680023370419,0x610022370418,0x5b0020370417,0x4c001a360416,0x4f0020360515,0x46001c360514,0x3c0017360513,0x300011360512,0x2d0012360611,0x1a0008360610,0x36060f]
  | 34 => #[0x1a000837060f,0x37060e,0x37060d,0x37060c,0x37070c,0x38070b,0x38070a,0x390709,0x390708,0x390707,0x3a0706,0x3b0805,0x3b0804,0x3c0803,0x3d0802,0x3e0801,0x3f0b00,0x53004e440c05,0x590053440d06,0x5f0058450d06,0x6a0061460d07,0x6f0064460d08,0x79006b470d09,0x820070480d0a,0x8c0076490d0b,0x95007a4a0d0c,0x96007d4a0e0c,0x9f00814b0e0d,0xa700844c0e0e,0xac00854c0e0f,0xaf00874d0e0f,0xb800884e0e10,0xbd00884e0e11,0xc0008c4f0e11,0xc70090500e12,0xc90091500f12,0xd10095510f13,0xd90099520f14,0xe1009d530f15,0xe800a1540f16,0xf000a5550f17,0xfa00a9561018,0x10100ad571019,0x10300b1581019,0x10900b158101a,0x11000b559101b,0x11900b559111c,0x11a00b85a111c,0x12000b85a111d,0x12200bc5b111d,0x12700bc5b111e,0x12900bf5c111e,0x12c00bf5c121e,0x13200bf5c121f,0x13000bc5b121f,0x13400bc5b131f,0x13200b85a131f,0x13000b559131f,0x12a00b559131e,0x12800b158131e,0x12b00b858141e,0x12a00b757141e,0x12300b757141d,0x12200b756141d]
  | 35 => #[0x12000b755141d,0x11a00b755141c,0x11800b754141c,0x11000b653141b,0x11200bc53151b,0x10a00bb52151a,0x10100b9511519,0xff00b8501519,0xf700b64f1518,0xee00b44e1517,0xec00b24d1517,0xe700b54d1616,0xde00b14c1615,0xd500ac4b1614,0xd300aa4a1614,0xcc00a84a1613,0xc200a2491612,0xb9009c481611,0xaf0096471610,0xa5008f46160f,0xa6009146170f,0x9f008d46170e,0x95008545170d,0x8e008045170c,0x8a007c44170c,0x83007744170b,0x77006d43170a,0x6b0063421709,0x63005c421708,0x5b0056421707,0x4d0049411706,0x440041411705,0x3c003a411804,0x100010401801,0x401800,0x3f1800,0x3f1801,0x3f1802,0x1200113f1803,0x1300123f1903,0x2400223f1904,0x32002f3f1905,0x3d00393f1906,0x4800433f1907,0x52004c3f1908,0x5c00543f1909,0x65005c3f190a,0x6e00643f190b,0x77006b3f190c,0x7c007040190c,0x85007640190d,0x8d007c40190e,0x960084401a0f,0x9a0087411a0f,0xa2008d411a10,0xaa0093411a11,0xad0095421a11,0xb4009b421a12,0xb7009d431a12,0xbf00a2431a13,0xc700a6431a14,0xc900a9441a14,0xd100ad441a15,0xd300af451a15]
  | 36 => #[0xdb00b3451a16,0xe500b9461a17,0xf000c1471b18,0xfa00c6481b19,0xfc00c8491b19,0x10400cb491b1a,0x10600cc4a1b1a,0x10d00cf4a1b1b,0x10f00d04b1b1b,0x11900d44c1b1c,0x11b00d54d1b1c,0x12200d74d1b1d,0x12400d84e1b1d,0x12600d94f1b1d,0x12d00db4f1b1e,0x12f00dc501b1e,0x13100e0501c1e,0x13300e1511c1e,0x13c00e3521c1f,0x13e00e4531c1f,0x14000e5541c1f,0x14100e6551c1f,0x14300e6561c1f,0x14500e7571c1f,0x13e00e6571c1e,0x13800e9571d1d,0x13a00ea581d1d,0x13100e7571d1c,0x12a00e6571d1b,0x12300e4571d1a,0x12100e3561d1a,0x11a00e1561d19,0x11100dd551d18,0x10a00da551d17,0x10800d9541d17,0x10100d6541d16,0xf800d1531d15,0xef00cc521d14,0xe900c9521d13,0x94008b491e0a,0x890082481e09,0x7e0078471e08,0x770073471e07,0x6c0068461e06,0x670064451e06,0x5b0058441e05,0x540052441e04,0x460045431e03,0x370036421e02,0xeb00bf441c18,0xe400bb441c17,0xe600bd451c17,0xde00b8451c16,0xd700b4451c15,0xcf00b0451c14,0xd200b2461c14,0xca00ad461c13,0xc200a9461c12,0xbb00a4461c11,0xb4009f461c10,0xac009a461c0f,0xa50095461c0e,0x9d008f461c0d,0x920086451c0c]
  | 37 => #[0x8b0080451c0b,0x83007b451c0a,0x770070441b09,0x700069441b08,0x680063441b07,0x5b0057431b06,0x540051431b05,0x450043421b04,0x340033411b03,0x2c002b411b02,0x240024411b01,0x401b00,0x3f1b00,0x3e1b00,0x3d1b01,0x3d1b02,0x3b1a03,0x3b1a04,0x3a1a05,0x391a06,0x381a06,0x381a07,0x371a08,0x361a09,0x351a0a,0x341a0a,0x341a0b,0x331a0c,0x321a0c,0x311a0d,0x301a0e,0x22001530190f,0x2f190f,0x1e00122e1910,0x3b002a2e1911,0x2e001e2d1911,0x3a00292c1912,0x4500312b1913,0x5700402b1914,0x4f00392a1914,0x590040291915,0x620047281916,0x710053281917,0x6b004d271917,0x760055271818,0x70004f261818,0x7d005a261819,0x780055251819,0x80005a24181a,0x88006023181b,0x95006823181c,0x90006422181c,0x99006922171d,0x94006521171d,0x9c006920171e,0xa4006c20161f,0x9c006821161e,0x98006421151e,0x9d006722151e,0xa1006b23151e,0x95006323151d,0x9a006724151d,0x9e006b25151d,0x93006325151c]
  | 38 => #[0x97006726151c,0x93006226141c,0x8c005f27141b,0x91006328141b,0x86005b28141a,0x8b005f29141a,0x84005c2a1419,0x8900602b1419,0x83005d2c1418,0x7c00592d1417,0x7e005a2e1317,0x7300522e1316,0x6c004e2f1315,0x720053301315,0x66004a301314,0x6d0050311314,0x67004d321313,0x5a0043321312,0x610049331312,0x5c0046341311,0x590043341211,0x540040351210,0x4f003d36120f,0x4a003a37120e,0x46003738120d,0x37002b38120c,0x42003539120c,0x33002839120b,0x2d00233a110a,0x2a00223b1109,0x13000d3b1108,0x12000e3c1107,0x3c1106,0x1500113d1106,0x3d1105,0x3d1104,0x3e1103,0x3e1002,0x3f1001,0x3f1000,0x401000,0xf000f401001,0x1b001a401002,0x250023401003,0x2e002b400f04,0x2a00263f0f05,0x3500303f0f06,0x3f00383f0f07,0x4800403f0f08,0x5100473f0f09,0x5200463e0f0a,0x5000443e0e0a,0x59004a3e0e0b,0x6100503e0e0c,0x5b004a3d0e0c,0x6300503d0e0d,0x6c00563d0e0e,0x6e00563c0e0f,0x7100563b0e10,0x7600573b0d11,0x7100533a0d11,0x7900573a0d12,0x740053390d12,0x7c0058390d13]
  | 39 => #[0x800058380d14,0x830059370d15,0x830054360c16,0x8b0058360c17,0x860055350c17,0x8a0055340c18,0x8e0056330c19,0x890053320c19,0x84004c320b19,0x88004d310b1a,0x8c004e300b1b,0x87004b2f0b1b,0x90004f2f0b1c,0x8b004c2e0b1c,0x90004c2d0b1d,0x8400422c0a1d,0x7f003f2b0a1d,0x8800432b0a1e,0x8400402a0a1e,0x7f003d290a1e,0x79003a280a1e,0x83003e280a1f,0x75003327091f,0x70003026091f,0x6a002c25091f,0x58002024081f,0x51001c23081f,0x2e000a23071e,0x1e000422071e,0x22071d,0x23061c,0x23061b,0x24061a,0x250619,0x250519,0x260519,0x260518,0x270518,0x270517,0x280517,0x280516,0x290415,0x2a0414,0x2b0414,0x2b0413,0x2c0412,0x2d0411,0x2e0411,0x2e0310,0x2f030f,0x30030f,0x30030e,0x31030d,0x32030c,0x32020c,0x33020b,0x34020a,0x35020a,0x350209,0x360208,0x370207,0x380206,0x390105,0x3a0104]
  | 40 => #[0x3b0103,0x3c0103,0x3c0102,0x3d0101,0x3e0100,0x3f0100,0x3e003e430003,0x500050450006,0x580058460007,0x580058460008,0x5f005f470009,0x5f005f47000a,0x66006648000a,0x66006648000b,0x6c006c49000c,0x6c006c49000d,0x7200724a000e,0x7200724a000f,0x7800784b000f,0x7800784b0010,0x8c006648021e,0xa1005846031f,0x9f005045031f,0x9d004844031f,0xaa00363f051e,0xa700363e051e,0xa400363d051e,0x9d00353c051d,0xa6003f3c061d,0xa3003e3b061d,0x9e003e3b061c,0x9a003d3a061c,0x90003b39061b,0x8b003a39061a,0x8e004138071a,0x880040380719,0x83003e370719,0x7c003c370718,0x75003a370717,0x680034360716,0x660038360815,0x5e0033360814,0x54002e360813,0x4a0029360812,0x440028360911,0x37001f360910,0x27001336090f,0x35001e37090f,0x24001237090e,0x37090d,0x37090c,0x370a0c,0x380a0b,0x380a0a,0x390a09,0x390a08,0x390a07,0x3a0a06,0x3b0b05,0x3b0b04,0x3c0b03,0x3d0b02,0x3e0b01,0x3e0b00]
  | 41 => #[0x3f0e00,0x400e00,0x240024410f01,0x2a0029410f02,0x3a0039420f03,0x480045430f04,0x550051440f05,0x5b0055440f06,0x60005a450f06,0x6b0063460f07,0x720068461008,0x7c0070471009,0x86007748100a,0x8f007d49100b,0x9800834a100c,0xa100884b100d,0xaa008d4c100e,0xb100924c110f,0xb400944d110f,0xbc00984e1110,0xc200994e1111,0xc5009b4f1111,0xcd009d501112,0xd5009f511113,0xdd00a0521114,0xe500a1531115,0xe700a7531215,0xef00a8541216,0xf700a8551217,0xff00a9561218,0x10600ad571219,0x10800b1581219,0x11100b158131a,0x11800b559131b,0x11e00b559131c,0x12000b85a131c,0x12600b85a131d,0x12800bc5b131d,0x12b00bc5b141d,0x13100bc5b141e,0x13200bf5c141e,0x13900bf5c141f,0x13a00bf5b151f,0x13800bf5a151f,0x13600bf59151f,0x13900c559161f,0x13300c559161e,0x13100c558161e,0x12900c557161d,0x12700c456161d,0x12500c455161d,0x11f00c455161c,0x11d00c354161c,0x11f00c954171c,0x11700c753171b,0x10e00c552171a,0x10500c3511719,0x10300c2501719,0xfb00bf4f1718,0xf200bc4e1717,0xef00bb4d1717,0xe900b84d1716,0xe000b44c1715,0xe100b74c1815]
  | 42 => #[0xd800b24b1814,0xd600b04a1814,0xcf00ad4a1813,0xc500a7491812,0xbc00a1481811,0xb2009a471810,0xa8009346180f,0xa1008e46180e,0x97008845190d,0x90008345190c,0x8c007f44190c,0x85007944190b,0x79007043190a,0x6c0065421909,0x64005e421908,0x5c0057421907,0x4e004a411906,0x450042411905,0x3c003a411904,0x290027401903,0x1d001d401a02,0x110010401a01,0x3f1a01,0x3f1a02,0x1400123f1a03,0x2500233f1a04,0x32002f3f1a05,0x3e003a3f1a06,0x4800443f1a07,0x53004e3f1b08,0x5d00563f1b09,0x67005e3f1b0a,0x7000663f1b0b,0x79006d3f1b0c,0x7e0072401b0c,0x870079401b0d,0x8f0080401b0e,0x970086401b0f,0x9b0089411b0f,0xa3008f411b10,0xab0094411b11,0xae0097421b11,0xb6009d421b12,0xb9009f431b12,0xc000a4431b13,0xc800a9431b14,0xcc00ad441c14,0xd400b2441c15,0xe800be461c17,0xf200c4471c18,0xfc00c9481c19,0xfe00cb491c19,0x10600ce491c1a,0x10800cf4a1c1a,0x10f00d24a1c1b,0x11100d44b1c1b,0x11b00d84c1c1c,0x11d00d94d1c1c,0x12400db4d1c1d,0x12600dc4e1c1d,0x12800dd4f1c1d,0x12f00df4f1c1e,0x13300e4501d1e,0x13500e5511d1e]
  | 43 => #[0x13e00e8521d1f,0x14000e9531d1f,0x14200e9541d1f,0x14400ea551d1f,0x14500eb561d1f,0x14700ec571d1f,0x14000ea571d1e,0x11c00e4561e19,0x11300e0551e18,0x10c00dd551e17,0x10a00dc541e17,0x10300d9541e16,0xfa00d4531e15,0xf100cf521e14,0xea00cb521e13,0xe100c5511e12,0xde00c3501e12,0xd800bf501e11,0xd500bd4f1e11,0xce00b94f1e10,0xc500b24e1e0f,0xc200b04d1e0f,0xbb00ab4d1e0e,0xb200a34c1e0d,0xa8009c4b1e0c,0x9e00944a1e0b,0x10900c4391c1f,0x10b00c63a1c1f,0x10e00c83b1c1f,0x10500c43b1c1e,0x10800c63c1c1e,0x10b00c83d1c1e,0x10500c63e1c1d,0x10800c83f1c1d,0x10200c7401c1c,0x10400c8411c1c,0xfc00c5411c1b,0xfe00c6421c1b,0xf600c3421c1a,0xf100c1431c19,0xf300c2441c19,0xea00bc441b18,0xe200b8441b17,0xe400ba451b17,0xdd00b6451b16,0xd500b2451b15,0xcd00ad451b14,0xd000b0461b14,0xc900ab461b13,0xc100a7461b12,0xba00a2461b11,0xb2009d461b10,0xab0098461b0f,0xa40093461b0e,0x9b008d461a0d,0x910084451a0c,0x89007e451a0b,0x820079451a0a,0x76006f441a09,0x6f0069441a08,0x680063441a07,0x5b0057431a06,0x530050431a05,0x450043421a04]
  | 44 => #[0x340033411a03,0x2b002b411902,0x240024411901,0x3e1900,0x3d1901,0x3d1902,0x3c1903,0x3b1903,0x3b1904,0x3a1905,0x391906,0x381906,0x381907,0x371808,0x361809,0x35180a,0x34180a,0x34180b,0x33180c,0x32180c,0x31180d,0x30180e,0x1c001030180f,0x2f180f,0x17000b2e1810,0x3200222e1711,0x2300142d1711,0x3100202c1712,0x3d00292b1713,0x5000392b1714,0x4700312a1714,0x510038291715,0x5a003f281716,0x6a004b281717,0x630045271717,0x720051271718,0x6c004b261718,0x760052261619,0x70004d251619,0x78005224161a,0x80005723161b,0x8d006023161c,0x88005c22161c,0x95006422161d,0x90006021161d,0x8c005b21151d,0x93006020151e,0x9f006720151f,0x9b006220141f,0x96005d20131f,0x8f005921131e,0x93005d22131e,0x98006123131e,0x8c005923131d,0x91005d24131d,0x91005c25121d,0x85005525121c,0x8a005926121c,0x84005527121b,0x89005928121b,0x7d005228121a,0x82005629121a,0x7c00532a1219,0x78004e2a1119]
  | 45 => #[0x7d00522b1119,0x77004f2c1118,0x71004c2d1117,0x7700512e1117,0x6b00492e1116,0x6500462f1115,0x6b004b301115,0x5f0042301114,0x660048311114,0x5d0041321013,0x500037321012,0x58003e331012,0x53003b341011,0x4e0039351010,0x49003636100f,0x45003437100e,0x3e002e380f0d,0x2e0021380f0c,0x3a002c390f0c,0x2a001f390f0b,0x27001d3a0f0a,0x25001d3b0f09,0x600023b0f08,0x900043c0f07,0x3c0e06,0xa00063d0e06,0x3d0e05,0x3d0e04,0x3e0e03,0x3e0e02,0x3f0e01,0x400d00,0xe000e400d01,0x1a0019400d02,0x230022400d03,0x2d002a400d04,0x2800243f0d05,0x31002c3f0c06,0x3b00343f0c07,0x44003b3f0c08,0x4c00413f0c09,0x4d003f3e0c0a,0x5300423e0b0b,0x5b00473e0b0c,0x5400413d0b0c,0x5c00463d0b0d,0x65004b3d0b0e,0x66004a3c0b0f,0x68004a3b0b10,0x70004e3b0b11,0x6700453a0a11,0x6f00493a0a12,0x690045390a12,0x710049390a13,0x740048380a14,0x770048370a15,0x7a0048360a16,0x7c0045360917,0x770042350917,0x7a0042340918,0x7d0042330919,0x78003f320919,0x7c003f31091a,0x74003831081a]
  | 46 => #[0x77003830081b,0x7200352f081b,0x7b00382f081c,0x7600352e081c,0x7900362d081d,0x6a002a2c071d,0x6400272b071d,0x6e002b2b071e,0x6800282a071e,0x62002429071e,0x5b002128071e,0x66002528071f,0x51001827061f,0x49001526061f,0x41001125061f,0x13000124051f,0x23051f,0x23041e,0x22041e,0x22041d,0x23031c,0x23031b,0x24031a,0x24021a,0x250219,0x260219,0x260218,0x270218,0x270217,0x280217,0x280216,0x290115,0x2a0114,0x2b0114,0x2b0113,0x2c0112,0x2d0111,0x2e0011,0x2e0010,0x2f000f,0x30000f,0x30000e,0x31000d,0x32000c,0x33000b,0x34000a,0x35000a,0x350009,0x360008,0x370007,0x380006,0x390005,0x3a0004,0x3b0003,0x3c0002,0x3d0001,0x8300784b0211,0x87007d4c0212,0x88007d4c0213,0x89007d4c0214,0x9e007d4c0317,0xa000824d0317,0xa200824d0318,0xa0007d4c0318]
  | 47 => #[0xae007d4c0419,0xc000724a051d,0xbe006c49051d,0xc1006c49051e,0xbf006648051e,0xc8005846061f,0xc6005045061f,0xc4004844061f,0xcb004a43071f,0xc9004a42071f,0xc7004a41071f,0xc4004a40071f,0xc1004a3f071f,0xc400533f081e,0xc100533e081e,0xbe00523d081e,0xb600513c081d,0xbc005a3c091d,0xb900593b091d,0xb300583b091c,0xaf00573a091c,0xa5005439091b,0x9f005339091a,0xa10059380a1a,0x9a0057380a19,0x950054370a19,0x8e0052370a18,0x87004f370a17,0x76004a360b15,0x6d0046360b14,0x640040360b13,0x5a003a360b12,0x4f0033360b11,0x47002f360c10,0x390025360c0f,0x44002e370c0f,0x360024370c0e,0x240015370c0d,0x370c0c,0x380d0b,0x380d0a,0x390d09,0x390d08,0x390d07,0x3a0d06,0x3b0d05,0x3b0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f1100,0x240024411101,0x2a0029411102,0x3b0039421103,0x490046431104,0x560053441205,0x5d0057441206,0x62005d451206,0x6d0066461207,0x73006b461208,0x7d0073471209,0x87007a48120a,0x91008149120b]
  | 48 => #[0x9c008a4a130c,0xa500904b130d,0xae00954c130e,0xb400984c130f,0xb7009a4d130f,0xbf009f4e1310,0xc500a14e1311,0xc800a34f1311,0xd000a6501312,0xd200aa501412,0xda00ad511413,0xe300b0521414,0xeb00b2531415,0xf300b4541416,0xfb00b5551417,0x10300b6561418,0x10d00bd571519,0x10f00be581519,0x11500be58151a,0x11d00be59151b,0x12400be59151c,0x12500bf5a151c,0x12e00c55a161d,0x13000c65b161d,0x13600c65b161e,0x13800c65c161e,0x13e00c65c161f,0x14100cc5c171f,0x13f00cc5b171f,0x13e00cc5a171f,0x13c00cc59171f,0x13500cc59171e,0x13600d258181e,0x12e00d157181d,0x12c00d056181d,0x12a00cf55181d,0x12300cf55181c,0x12100ce54181c,0x11900cc53181b,0x11b00d153191b,0x11200cf52191a,0x10900cc511919,0x10700ca501919,0xfe00c74f1918,0xf500c34e1917,0xf300c24d1917,0xec00bf4d1916,0xe300ba4c1915,0xda00b54b1914,0xd700b34a1914,0xd200b24a1a13,0xc800ac491a12,0xbe00a5481a11,0xb4009e471a10,0xaa0097461a0f,0xa30092461a0e,0x980089451a0d,0x8d0080441a0c,0x85007b441a0b,0x7a0071431a0a,0x6e0067421b09,0x660060421b08,0x5e0059421b07,0x4f004b411b06]
  | 49 => #[0x460043411b05,0x3d003b411b04,0x290028401b03,0x1e001d401b02,0x110011401b01,0x3f1b01,0x3f1b02,0x1400133f1b03,0x1500143f1c03,0x2600243f1c04,0x3300313f1c05,0x3f003c3f1c06,0x4a00453f1c07,0x54004f3f1c08,0x5e00573f1c09,0x68005f3f1c0a,0x7100673f1c0b,0x7a006f3f1c0c,0x7f0074401c0c,0x88007a401c0d,0x900081401c0e,0x990087401c0f,0x9c008b411c0f,0xa40091411c10,0xac0096411c11,0xaf0099421c11,0xb7009f421c12,0xba00a1431c12,0xc200a6431c13,0xca00ab431c14,0xce00b0441d14,0xd600b4441d15,0xea00c1461d17,0xf400c7471d18,0xfe00cc481d19,0x10000ce491d19,0x10700d1491d1a,0x10900d34a1d1a,0x11100d64a1d1b,0x11300d74b1d1b,0x11d00db4c1d1c,0x11f00dc4d1d1c,0x12600df4d1d1d,0x12800e04e1d1d,0x12a00e14f1d1d,0x13100e34f1d1e,0x14600ef551e1f,0x14700ef561e1f,0x14900f0571e1f,0x14200ef571e1e,0x13a00ed571e1d,0x13c00ee581e1d,0x13300eb571e1c,0x12c00e9571e1b,0x12500e7571e1a,0x12300e6561e1a,0x371d07,0x1a0012341d0c,0x28001e331d0d,0x330028321d0e,0x48003a321d0f,0xd300a1301c1c,0xdd00a7301c1d,0xe000aa311c1d]
  | 50 => #[0xe900af311c1e,0xec00b1321c1e,0xef00b3331c1e,0xf800b8331c1f,0xfb00ba341c1f,0xfe00bc351c1f,0x10100be361c1f,0x10300c0371c1f,0x10600c2381c1f,0x10600c0391b1f,0x10900c23a1b1f,0x10b00c43b1b1f,0x10300c13b1b1e,0x10600c23c1b1e,0x10800c43d1b1e,0x10300c33e1b1d,0x10500c53f1b1d,0x10000c3401b1c,0x10200c5411b1c,0xfa00c1411b1b,0xfa00bf421a1b,0xf200bc421a1a,0xed00ba431a19,0xef00bc441a19,0xe800b9441a18,0xe000b5441a17,0xe200b7451a17,0xcc00ab451a14,0xcf00ad461a14,0xc600a7461913,0xbf00a3461912,0xb7009e461911,0xb0009a461910,0xa9009546190f,0xa2009046190e,0x9a008b46190d,0x88007d45190b,0x81007845190a,0x75006d441809,0x6e0067441808,0x670061441807,0x5a0056431806,0x530050431805,0x440042421804,0x3d003b421803,0x330032411803,0x2b002b411802,0x240024411801,0x3e1700,0x3d1701,0x3d1702,0x3c1703,0x3b1703,0x3b1704,0x3a1705,0x391706,0x381706,0x381707,0x371708,0x361709,0x35160a,0x34160a,0x34160b,0x33160c]
  | 51 => #[0x32160c,0x31160d,0x30160e,0x7000130160f,0x2f160f,0x2e1610,0x2d001d2e1611,0x1c000e2d1611,0x2500152c1512,0x33001f2b1513,0x4800302b1514,0x3e00282a1514,0x48002f291515,0x520036281516,0x620043281517,0x5b003d271517,0x660044271418,0x5f003e261418,0x6e0049261419,0x670043251419,0x70004824141a,0x78004d23141b,0x85005623141c,0x7f005222141c,0x7b004d22131c,0x87005522131d,0x82005121131d,0x8a005520131e,0x91005820121f,0x8b005220111f,0x84004e21111e,0x89005222111e,0x7d004923101d,0x82004d24101d,0x87005125101d,0x7b004a25101c,0x81004e26101c,0x7a004b27101b,0x7a0049280f1b,0x6e0042280f1a,0x740046290f1a,0x6e00432a0f19,0x7400482b0f19,0x6e00452c0f18,0x6800422d0f17,0x6a00422e0e17,0x5d003a2e0e16,0x5800372f0e15,0x5f003d300e15,0x520034300e14,0x5a003b310e14,0x550038320e13,0x47002e320e12,0x500035330e12,0x47002e340d11,0x42002c350d10,0x3e002a360d0f,0x3a0028370d0e,0x370026380d0d,0x250018380d0c,0x340025390d0c,0x1d0012390c0b,0x1b00113a0c0a,0x1a00123b0c09]
  | 52 => #[0x3b0c08,0x3c0c07,0x3c0c06,0x3d0b06,0x3d0b05,0x3d0b04,0x3e0b03,0x3e0b02,0x3f0b01,0x400a00,0xe000d400a01,0x180017400a02,0x22001f400a03,0x2a0027400a04,0x24001f3f0a05,0x2f00283f0a06,0x2d00263f0906,0x36002d3f0907,0x3f00343f0908,0x4700393f0909,0x4600363e090a,0x4e003b3e090b,0x5600403e090c,0x4b00353d080c,0x54003a3d080d,0x5b003d3d080e,0x5c003c3c080f,0x5d003b3b0810,0x65003e3b0811,0x5900333a0711,0x6100373a0712,0x5b0032390712,0x630036390713,0x640035380714,0x660034370715,0x68002f360617,0x62002b350617,0x64002b340618,0x66002b330619,0x600027320619,0x62002731061a,0x57001e31051a,0x59001e30051b,0x52001b2f051b,0x5b001e2f051c,0x55001b2e051c,0x57001b2d051d,0x3d000e2c041d,0x33000a2b041d,0x40000e2b041e,0x36000a2a041e,0x2a000629041e,0x19000228041e,0x2e000728041f,0x27031f,0x26031f,0x25031f,0x25021f,0x24021f,0x23021f,0x23011e,0x22011e,0x22011d,0x22001d]
  | 53 => #[0x23001c,0x23001b,0x24001a,0x250019,0x260019,0x260018,0x270018,0x270017,0x280017,0x280016,0x290015,0x2a0014,0x2b0014,0x2b0013,0x2c0012,0x2d0011,0x400200,0x240024410201,0x240024410202,0x330033420203,0x3e003e430203,0x3f003e430204,0x550050450306,0x5d0058460307,0x610058460308,0x69005f470309,0x6c005f47030a,0x70006648030a,0x77006648040b,0xa8007d4c0514,0xab007d4c0515,0xb8007d4c0617,0xbb00824d0617,0xbe00824d0618,0xbc007d4c0618,0xc0007d4c0619,0xc6007d4c0719,0xd900724a081d,0xd7006c49081d,0xdb006c49081e,0xd9006648081e,0xdd005f47091e,0xe2005f47091f,0xe0005d46091f,0xde005d45091f,0xdc005d44091f,0xe00066430a1f,0xde0066420a1f,0xdb0066410a1f,0xd90065400a1f,0xd600653f0a1f,0xd6006d3f0b1e,0xd3006c3e0b1e,0xd0006c3d0b1e,0xc7006a3c0b1d,0xc400693b0b1d,0xc3006f3b0c1c,0xbf006d3a0c1c,0xb5006a390c1b,0xae0068390c1a,0xaa0066380c1a,0xa7006a380d19,0xa30067370d19,0x9b0064370d18]
  | 54 => #[0x940061370d17,0x870059360d16,0x7e0055360d15,0x82005a360e15,0x790054360e14,0x6f004f360e13,0x650048360e12,0x5b0041360e11,0x4f0038360e10,0x460032360f0f,0x4e003a370f0f,0x410030370f0e,0x320023370f0d,0x1c0011370f0c,0x16000c380f0b,0x380f0a,0x391009,0x391008,0x391007,0x3a1006,0x3b1005,0x3b1004,0x3c1003,0x3d1102,0x3e1101,0x3e1100,0x401300,0x240024411401,0x2b002a411402,0x3c003a421403,0x4a0048431404,0x570054441405,0x5e0059441406,0x63005e451406,0x6e0068461407,0x74006d461408,0x7f0075471409,0x8a007f48150a,0x94008649150b,0x9d008d4a150c,0xa100904b150c,0xa700944b150d,0xb0009a4c150e,0xb900a04d150f,0xc200a54e1510,0xcc00ac4f1611,0xd500b1501612,0xd700b2511612,0xdd00b5511613,0xe600b8521614,0xe800ba531614,0xee00bb531615,0xf000bd541615,0xf900bf551616,0xff00c0551617,0x10100c1561617,0x10900c7561718,0x10b00c8571718,0x11100c8571719,0x11300c9581719,0x11c00ca59171a,0x12400cb5a171b,0x12a00cc5a171c,0x12c00cc5b171c]
  | 55 => #[0x13200cc5b171d,0x13400cc5c171d,0x13600d35c181d,0x13d00d35c181e,0x13f00d35d181e,0x14500d35d181f,0x14800d95d191f,0x14600d95c191f,0x14400d95b191f,0x13c00d85a191e,0x13a00d859191e,0x13d00dd591a1e,0x13400dc581a1d,0x13200db571a1d,0x12900d9561a1c,0x12800d9551a1c,0x12100d7551a1b,0x11f00d6541a1b,0x11800d5541a1a,0x11600d4531a1a,0x10d00d1521a19,0x10b00d0511a19,0x10600d1511b18,0x10400cf501b18,0xfb00cb4f1b17,0xf200c74e1b16,0xe800c24d1b15,0xdf00bc4c1b14,0xd500b64b1b13,0xcc00b04a1b12,0xc200aa491b11,0xb800a3481b10,0xae009b471b0f,0x87007d441c0b,0x7f0077441c0a,0x7b0073431c0a,0x73006c431c09,0x6b0065431c08,0x5e0059421c07,0x560052421c06,0x4f004c411c06,0x460044411c05,0x3d003c411c04,0x290028401c03,0x1e001d401c02,0x110011401c01,0x3f1c01,0x3f1c02,0x1500143f1d03,0x2600253f1d04,0x3400313f1d05,0x40003c3f1d06,0x4b00463f1d07,0x55004f3f1d08,0x5f00583f1d09,0x6800603f1d0a,0x7200683f1d0b,0x7b00703f1d0c,0x800075401d0c,0x89007c401d0d,0x910082401d0e,0x9a0089401d0f,0x9d008c411d0f,0xa50092411d10]
  | 56 => #[0xad0098411d11,0xb0009b421d11,0xb800a0421d12,0xbb00a3431d12,0xc300a8431d13,0xcb00ad431d14,0x10b00d64a1e1a,0x11500da4b1e1b,0x11f00df4c1e1c,0x12000e04d1e1c,0x12800e34d1e1d,0x12a00e44e1e1d,0x12c00e54f1e1d,0x13500e8501e1e,0x13700e9511e1e,0x13900ea521e1e,0x14100ec521e1f,0x14200ed531e1f,0x14400ee541e1f,0x14300f0581e1e,0x13500ec581e1c,0x12e00eb581e1b,0x11e00e5571e19,0x11500e1561e18,0xfc00d6541e15,0xf300d1531e14,0xc800b54f1e0f,0xb500a64d1e0d,0xab009f4c1e0c,0x97008e4a1d0a,0x82007c481d08,0x60005d451d05,0x361d0a,0x3d0031331c0e,0x72005c301c13,0x9c007c2f1c17,0xa700842f1c18,0xb1008b2f1c19,0xc300952f1b1b,0xcd009b2f1b1c,0xd0009e301b1c,0xda00a4301b1d,0xdd00a6311b1d,0xe600ab311b1e,0xe900ae321b1e,0xec00b0331b1e,0xf500b4331b1f,0xf800b6341b1f,0xfb00b8351b1f,0xfb00b7361a1f,0xfe00b9371a1f,0x10100ba381a1f,0x10300bc391a1f,0x10600be3a1a1f,0x10900c03b1a1f,0x10000bd3b1a1e,0x10300bf3c1a1e,0x10600c03d1a1e,0x10300bc3d191e,0xfe00bb3e191d,0x10100bd3f191d,0xfb00bc40191c,0xfe00bd41191c,0xf600ba41191b]
  | 57 => #[0xf800bc42191b,0xf000b942191a,0xeb00b7431919,0xe400b2441818,0xdc00af441817,0xdf00b1451817,0xc900a6451814,0xcc00a8461814,0xc400a4461813,0xbd00a0461812,0xb5009a461711,0xae0096461710,0x98008846170d,0x92008346170c,0x87007b45170b,0x80007645170a,0x74006c441709,0x6d0066441708,0x650060441607,0x5f005a441606,0x590055431606,0x52004f431605,0x440041421604,0x3c003b421603,0x330032411603,0x2b002a411602,0x240024411601,0x3e1500,0x3e1501,0x3d1502,0x3c1503,0x3b1504,0x3a1505,0x391506,0x381507,0x371408,0x361409,0x36140a,0x35140a,0x34140b,0x33140c,0x32140d,0x31140e,0x30140f,0x2f1310,0x19000b2e1311,0x2d1311,0x2800162d1312,0x1200052c1312,0x2500132b1313,0x3e00272b1314,0x33001d2a1314,0x3e0025291315,0x420027281216,0x540034281217,0x4c002d271217,0x5c003a271218,0x550033261218,0x64003f261219,0x5d0039251219,0x65003e24121a,0x70004222111c,0x7d004a22111d,0x77004621111d]
  | 58 => #[0x79004420101e,0x85004c20101f,0x7f0045200f1f,0x7e0043210e1f,0x71003b210e1e,0x7c0044230e1e,0x760041240e1d,0x6f003a240d1d,0x75003e250d1d,0x6e003b260d1c,0x740040270d1c,0x680038270d1b,0x6e003d280d1b,0x68003a290d1a,0x5c00312a0c19,0x6300362b0c19,0x5d00342c0c18,0x5800312d0c17,0x5f00372e0c17,0x4b00282e0b16,0x4600252f0b15,0x4f002c300b15,0x4a002a310b14,0x450028320b13,0x410026330b12,0x3c0024340b11,0x36001d340a11,0x32001c350a10,0x2e001a360a0f,0x2b0019370a0e,0x290018380a0d,0xf0005380a0c,0x270018390a0c,0xc0004390a0b,0x3a090a,0x3b0909,0x3b0908,0x3c0907,0x3c0906,0x3d0906,0x3d0905,0x3d0804,0x3e0803,0x3e0802,0x3f0801,0xd000c400701,0x160015400702,0x1f001d400703,0x270023400704,0x2f0029400705,0x37002e400706,0x35002b400606,0x3c002f400607,0x38002a3f0608,0x40002e3f0609,0x4700313f060a,0x4e00343f060b,0x4d00313e060c,0x48002b3e050c,0x4f002d3e050d,0x4e002b3d050e,0x55002d3d050f,0x55002b3c0510,0x5c002d3c0511]
  | 59 => #[0x5400243c0411,0x5400233b0412,0x5300213a0413,0x5a00233a0414,0x530020390414,0x5a0022390415,0x53001f380415,0x5a0021380416,0x460013360317,0x4d0015360318,0x460012350318,0x4d0014350319,0x460011340319,0x2d0007340219,0x2b000633021a,0x1d000332021a,0x2a000532021b,0x1b000231021b,0x29000531021c,0x1a000230021c,0x2f021c,0x1900022f021d,0x2e011d,0x2d011d,0x2c011e,0x2b011e,0x2a011e,0x2a001f,0x29001f,0x28001f,0x27001f,0x26001f,0x25001f,0x24001f,0x24001e,0x24001d,0x24001c,0x24001b,0x25001a,0x2e0211,0x2e0210,0x2f020f,0x30020f,0x30020e,0x31020d,0x34030a,0x35030a,0x350309,0x360308,0x370307,0x380306,0x380406,0x3f0500,0x400500,0x240024410501,0x330033420502,0x360033420503,0x3f003e430503,0x4a0048440504,0x5f0058460606,0x630058460607,0x6c005f470608,0x70005f470609,0x8a00724a070c]
  | 60 => #[0x8e00724a070d,0x9600784b070e,0xa1007d4c0710,0xa6007d4c0711,0xa9007d4c0811,0xb000824d0812,0xb400824d0813,0xb900824d0814,0xc000874e0815,0xc300874e0915,0xc800874e0916,0xcc00874e0917,0xd100874e0918,0xd500874e0919,0xda00874e0a19,0xdf00874e0a1a,0xdc00824d0a1a,0xe100824d0a1b,0xe600824d0a1c,0xe4007d4c0a1c,0xe9007d4c0a1d,0xee007d4c0b1d,0xec00784b0b1d,0xf100784b0b1e,0xef00724a0b1e,0xed0070490b1e,0xf20070490b1f,0xf50078480c1f,0xf30078470c1f,0xf10078460c1f,0xf40080450d1f,0xf20080440d1f,0xf0007f430d1f,0xed007f420d1f,0xeb007e410d1f,0xe5007e410d1e,0xea0085410e1e,0xe70085400e1e,0xe500843f0e1e,0xdb00823e0e1d,0xd800803d0e1d,0xd1007f3d0e1c,0xd200843c0f1c,0xc800803b0f1b,0xbd007c3a0f1a,0xb6007a3a0f19,0xb20077390f19,0xae0079391018,0xa20073381017,0x9a006f381016,0x92006a381015,0x840061371014,0x7e005f371113,0x740059371112,0x6a0052371111,0x60004a371110,0x54004137110f,0x50003f38110e,0x43003438110d,0x34002838110c,0x24001a38120b,0x1f001639120a,0x391209,0x3a1208]
  | 61 => #[0x3a1207,0x3a1206,0x3b1206,0x3b1305,0x3c1304,0x3c1303,0x3d1303,0x3d1302,0x3e1301,0x3e1300,0x440042431403,0x790071471408,0x8e008249150a,0xaa00974c150d,0xbc00a24e150f,0xce00ae501611,0xe000b6521613,0x14400d35c181f,0x14300d85a191f,0x13900d758191e,0x13b00dd581a1e,0x13000da561a1d,0x12600d8541a1c,0x11d00d5531a1b,0x11400d3521a1a,0x10900ce501a19,0x10200ce4f1b18,0xf900ca4e1b17,0xef00c54d1b16,0xe600c04c1b15,0xdd00ba4b1b14,0xd300b44a1b13,0xc900ae491b12,0xbf00a7481b11,0xb500a0471b10,0x9a008c451c0d,0x8f0083441c0c,0x6f0068421c09,0x660061421c08,0x6e0066401d0a,0x77006e401d0b,0x840079411d0c,0x8c007f411d0d,0x950086411d0e,0xa0008f421d0f,0xa80095421d10,0xb3009e431d11,0xbe00a6441d12,0xc600ab441d13,0xdb00b9461d15,0xe500bf471d16,0xec00c3471d17,0xee00c5481d17,0xf600c9481d18,0xf800ca491d18,0x10200d04a1d19,0x10c00d44b1d1a,0x10f00d94c1e1a,0x11700dc4c1e1b,0x11900dd4d1e1b,0x12200e14e1e1c,0x12e00e6501e1d,0x13000e7511e1d,0x13b00eb531e1e]
  | 62 => #[0x14b00f1581e1f,0x14500f0591e1e,0x13e00ef591e1d,0x13700ed591e1c,0x12700e9581e1a,0x10e00df561e17,0x10500da551e16,0xe300c7521e12,0x371d09,0x351d0b,0x36002c341d0d,0x4e0040331c0f,0x560046321c10,0x640052321c11,0x6b0057311c12,0x780062311c13,0x7f0066301c14,0x8a0070301c15,0x960078301c16,0xa00080301c17,0xab0088301c18,0xb5008f301c19,0xbf0095301c1a,0xcd009e311c1b,0xca009b311b1b,0xd400a1311b1c,0xe000a9321b1d,0xe300ab331b1d,0xef00b2341b1e,0xf200b4351b1e,0xfe00ba361b1f,0x10100bc371b1f,0x10b00c23c1a1f,0x10e00c33d1a1f,0x10800c23e1a1e,0x10b00c43f1a1e,0x10800c03f191e,0x10300bf40191d,0x10500c041191d,0x10000bf42191c,0x10200c043191c,0xfa00bd43191b,0xf500bc44191a,0xf000ba451919,0xe600b4451818,0xe800b6461818,0xda00af461816,0xd500ae471815,0xce00aa471814,0xc700a7471813,0xc000a3471812,0xb7009c471711,0xb10098471710,0xaa009447170f,0xa3009047170e,0x8b007e46170b,0x790070451709,0x72006b451708,0x4b0049431604,0x3b1503,0x381506,0x32140c,0x2f140f,0x2e1310]
  | 63 => #[0x840049210f1f,0x830047220e1f,0x820048240e1e,0x7b0045250e1d,0x7a0042260d1d,0x7a0044280d1c,0x740041290d1b,0x6f003f2a0d1a,0x69003b2c0c19,0x6400392d0c18,0x6a003e2e0c18,0x65003c2f0c17,0x5b0034300b16,0x560032310b15,0x520030320b14,0x4e002f330b13,0x4a002d340b12,0x46002c350b11,0x410026350a11,0x3d0025360a10,0x3b0024370a0f,0x380024380a0e,0x2600183a0a0b,0x2100153b090a,0xb00053c0908,0x3e0804,0x3f0802,0x1f00193f0705,0x2900213f0706,0x27001e3f0606,0x3000253f0607,0x3d002a3e060a,0x45002e3e060b,0x3f00253d050c,0x4700283d050d,0x4e00283c050f,0x4d00263b0510,0x5500293b0511,0x45001c3a0411,0x4c001f3a0412,0x44001b390412,0x4c001e390413,0x4c001c380414,0x4c001b370415,0x3d000f350317,0x3d000f340318,0x3d000e330319,0x320219,0x31021a,0x30021b,0x2e021c,0x2d021d,0x2c011d,0x2b011d,0x29011e,0x23001f,0x23001e,0x23001d,0x43003e430504,0x670058460608,0x7e006648070b,0xad007d4c0812,0xb2007d4c0813,0xb6007d4c0814]
  | 64 => #[0xbd00824d0815,0xc100824d0915,0xca00824d0917,0xcf00824d0918,0xd1007d4c0919,0xd5007d4c0a19,0xda007d4c0a1a,0xdf007d4c0a1b,0xdd00784b0a1b,0xe200784b0a1c,0xe500724a0a1d,0xea00724a0b1d,0xe80070490b1d,0xeb0070480b1e,0xe9006f470b1e,0xee0070470b1f,0xef0078450c1f,0xed0078440c1f,0xe9007e400d1f,0xe6007d3f0d1f,0xe0007d3f0d1e,0xe200833e0e1e,0xdf00823d0e1e,0xd5007f3c0e1d,0xd2007e3b0e1d,0xcb007c3b0e1c,0xcc00813a0f1c,0xc1007d390f1b,0xba007a390f1a,0xb60078380f1a,0xaf0075380f19,0xa60074371018,0x9e0070371017,0x96006b371016,0x880062361015,0x7f005d361014,0x79005a361113,0x6f0054361112,0x64004c361111,0x590043361110,0x4c003a36110f,0x47003737110e,0x39002b37110d,0x26001a37110c,0x2a001e37120c,0x38120a,0x391208,0x3b1304]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (575/1000) (600/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 4144 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOK phase a i) := by
  unfold refOK
  infer_instance
theorem bin_eq (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0 : ∀ i : Fin 32, validPacked (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32 : ∀ i : Fin 32, validPacked (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64 : ∀ i : Fin 32, validPacked (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96 : ∀ i : Fin 32, validPacked (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128 : ∀ i : Fin 32, validPacked (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160 : ∀ i : Fin 32, validPacked (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192 : ∀ i : Fin 32, validPacked (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224 : ∀ i : Fin 32, validPacked (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256 : ∀ i : Fin 32, validPacked (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288 : ∀ i : Fin 32, validPacked (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320 : ∀ i : Fin 32, validPacked (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352 : ∀ i : Fin 32, validPacked (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384 : ∀ i : Fin 32, validPacked (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416 : ∀ i : Fin 32, validPacked (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448 : ∀ i : Fin 32, validPacked (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480 : ∀ i : Fin 32, validPacked (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512 : ∀ i : Fin 32, validPacked (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544 : ∀ i : Fin 32, validPacked (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576 : ∀ i : Fin 32, validPacked (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608 : ∀ i : Fin 32, validPacked (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640 : ∀ i : Fin 32, validPacked (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672 : ∀ i : Fin 32, validPacked (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704 : ∀ i : Fin 32, validPacked (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736 : ∀ i : Fin 32, validPacked (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768 : ∀ i : Fin 32, validPacked (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800 : ∀ i : Fin 32, validPacked (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832 : ∀ i : Fin 32, validPacked (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864 : ∀ i : Fin 32, validPacked (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896 : ∀ i : Fin 32, validPacked (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928 : ∀ i : Fin 32, validPacked (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960 : ∀ i : Fin 32, validPacked (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992 : ∀ i : Fin 32, validPacked (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024 : ∀ i : Fin 32, validPacked (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056 : ∀ i : Fin 32, validPacked (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088 : ∀ i : Fin 32, validPacked (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120 : ∀ i : Fin 32, validPacked (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152 : ∀ i : Fin 32, validPacked (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184 : ∀ i : Fin 32, validPacked (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216 : ∀ i : Fin 32, validPacked (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248 : ∀ i : Fin 32, validPacked (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280 : ∀ i : Fin 32, validPacked (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312 : ∀ i : Fin 32, validPacked (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344 : ∀ i : Fin 32, validPacked (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376 : ∀ i : Fin 32, validPacked (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408 : ∀ i : Fin 32, validPacked (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440 : ∀ i : Fin 32, validPacked (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472 : ∀ i : Fin 32, validPacked (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504 : ∀ i : Fin 32, validPacked (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536 : ∀ i : Fin 32, validPacked (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568 : ∀ i : Fin 32, validPacked (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600 : ∀ i : Fin 32, validPacked (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632 : ∀ i : Fin 32, validPacked (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664 : ∀ i : Fin 32, validPacked (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696 : ∀ i : Fin 32, validPacked (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728 : ∀ i : Fin 32, validPacked (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760 : ∀ i : Fin 32, validPacked (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792 : ∀ i : Fin 32, validPacked (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824 : ∀ i : Fin 32, validPacked (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856 : ∀ i : Fin 32, validPacked (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888 : ∀ i : Fin 32, validPacked (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920 : ∀ i : Fin 32, validPacked (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952 : ∀ i : Fin 32, validPacked (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984 : ∀ i : Fin 32, validPacked (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016 : ∀ i : Fin 32, validPacked (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048 : ∀ i : Fin 32, validPacked (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080 : ∀ i : Fin 32, validPacked (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112 : ∀ i : Fin 32, validPacked (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144 : ∀ i : Fin 32, validPacked (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176 : ∀ i : Fin 32, validPacked (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208 : ∀ i : Fin 32, validPacked (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240 : ∀ i : Fin 32, validPacked (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272 : ∀ i : Fin 32, validPacked (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304 : ∀ i : Fin 32, validPacked (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336 : ∀ i : Fin 32, validPacked (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368 : ∀ i : Fin 32, validPacked (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400 : ∀ i : Fin 32, validPacked (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432 : ∀ i : Fin 32, validPacked (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464 : ∀ i : Fin 32, validPacked (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496 : ∀ i : Fin 32, validPacked (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528 : ∀ i : Fin 32, validPacked (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560 : ∀ i : Fin 32, validPacked (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592 : ∀ i : Fin 32, validPacked (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624 : ∀ i : Fin 32, validPacked (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656 : ∀ i : Fin 32, validPacked (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688 : ∀ i : Fin 32, validPacked (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720 : ∀ i : Fin 32, validPacked (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752 : ∀ i : Fin 32, validPacked (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784 : ∀ i : Fin 32, validPacked (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816 : ∀ i : Fin 32, validPacked (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848 : ∀ i : Fin 32, validPacked (2848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2880 : ∀ i : Fin 32, validPacked (2880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2912 : ∀ i : Fin 32, validPacked (2912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2944 : ∀ i : Fin 32, validPacked (2944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2976 : ∀ i : Fin 32, validPacked (2976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3008 : ∀ i : Fin 32, validPacked (3008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3040 : ∀ i : Fin 32, validPacked (3040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3072 : ∀ i : Fin 32, validPacked (3072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3104 : ∀ i : Fin 32, validPacked (3104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3136 : ∀ i : Fin 32, validPacked (3136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3168 : ∀ i : Fin 32, validPacked (3168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3200 : ∀ i : Fin 32, validPacked (3200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3232 : ∀ i : Fin 32, validPacked (3232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3264 : ∀ i : Fin 32, validPacked (3264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3296 : ∀ i : Fin 32, validPacked (3296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3328 : ∀ i : Fin 32, validPacked (3328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3360 : ∀ i : Fin 32, validPacked (3360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3392 : ∀ i : Fin 32, validPacked (3392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3424 : ∀ i : Fin 32, validPacked (3424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3456 : ∀ i : Fin 32, validPacked (3456+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3488 : ∀ i : Fin 32, validPacked (3488+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3520 : ∀ i : Fin 32, validPacked (3520+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3552 : ∀ i : Fin 32, validPacked (3552+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3584 : ∀ i : Fin 32, validPacked (3584+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3616 : ∀ i : Fin 32, validPacked (3616+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3648 : ∀ i : Fin 32, validPacked (3648+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3680 : ∀ i : Fin 32, validPacked (3680+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3712 : ∀ i : Fin 32, validPacked (3712+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3744 : ∀ i : Fin 32, validPacked (3744+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3776 : ∀ i : Fin 32, validPacked (3776+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3808 : ∀ i : Fin 32, validPacked (3808+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3840 : ∀ i : Fin 32, validPacked (3840+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3872 : ∀ i : Fin 32, validPacked (3872+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3904 : ∀ i : Fin 32, validPacked (3904+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3936 : ∀ i : Fin 32, validPacked (3936+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3968 : ∀ i : Fin 32, validPacked (3968+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4000 : ∀ i : Fin 32, validPacked (4000+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4032 : ∀ i : Fin 32, validPacked (4032+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4064 : ∀ i : Fin 32, validPacked (4064+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4096 : ∀ i : Fin 32, validPacked (4096+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4128 : ∀ i : Fin 16, validPacked (4128+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4144) : validPacked i := by
  by_cases h0 : i < 32
  · have hh := validCert_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016 ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048 ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080 ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112 ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144 ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176 ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208 ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240 ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272 ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304 ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336 ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368 ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400 ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432 ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464 ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496 ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528 ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560 ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592 ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624 ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656 ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688 ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720 ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752 ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784 ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816 ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2848 : i < 2880
  · have hh := validCert_2848 ⟨i-2848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2880 : i < 2912
  · have hh := validCert_2880 ⟨i-2880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2912 : i < 2944
  · have hh := validCert_2912 ⟨i-2912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2944 : i < 2976
  · have hh := validCert_2944 ⟨i-2944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2976 : i < 3008
  · have hh := validCert_2976 ⟨i-2976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3008 : i < 3040
  · have hh := validCert_3008 ⟨i-3008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3040 : i < 3072
  · have hh := validCert_3040 ⟨i-3040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3072 : i < 3104
  · have hh := validCert_3072 ⟨i-3072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3104 : i < 3136
  · have hh := validCert_3104 ⟨i-3104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3136 : i < 3168
  · have hh := validCert_3136 ⟨i-3136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3168 : i < 3200
  · have hh := validCert_3168 ⟨i-3168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3200 : i < 3232
  · have hh := validCert_3200 ⟨i-3200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3232 : i < 3264
  · have hh := validCert_3232 ⟨i-3232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3264 : i < 3296
  · have hh := validCert_3264 ⟨i-3264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3296 : i < 3328
  · have hh := validCert_3296 ⟨i-3296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3328 : i < 3360
  · have hh := validCert_3328 ⟨i-3328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3360 : i < 3392
  · have hh := validCert_3360 ⟨i-3360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3392 : i < 3424
  · have hh := validCert_3392 ⟨i-3392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3424 : i < 3456
  · have hh := validCert_3424 ⟨i-3424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3456 : i < 3488
  · have hh := validCert_3456 ⟨i-3456,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3488 : i < 3520
  · have hh := validCert_3488 ⟨i-3488,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3520 : i < 3552
  · have hh := validCert_3520 ⟨i-3520,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3552 : i < 3584
  · have hh := validCert_3552 ⟨i-3552,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3584 : i < 3616
  · have hh := validCert_3584 ⟨i-3584,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3616 : i < 3648
  · have hh := validCert_3616 ⟨i-3616,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3648 : i < 3680
  · have hh := validCert_3648 ⟨i-3648,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3680 : i < 3712
  · have hh := validCert_3680 ⟨i-3680,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3712 : i < 3744
  · have hh := validCert_3712 ⟨i-3712,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3744 : i < 3776
  · have hh := validCert_3744 ⟨i-3744,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3776 : i < 3808
  · have hh := validCert_3776 ⟨i-3776,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3808 : i < 3840
  · have hh := validCert_3808 ⟨i-3808,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3840 : i < 3872
  · have hh := validCert_3840 ⟨i-3840,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3872 : i < 3904
  · have hh := validCert_3872 ⟨i-3872,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3904 : i < 3936
  · have hh := validCert_3904 ⟨i-3904,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3936 : i < 3968
  · have hh := validCert_3936 ⟨i-3936,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3968 : i < 4000
  · have hh := validCert_3968 ⟨i-3968,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4000 : i < 4032
  · have hh := validCert_4000 ⟨i-4000,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4032 : i < 4064
  · have hh := validCert_4032 ⟨i-4032,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4064 : i < 4096
  · have hh := validCert_4064 ⟨i-4064,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4096 : i < 4128
  · have hh := validCert_4096 ⟨i-4096,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4128 ⟨i-4128,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,32,0,24⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180018001700160016001500140013001200110010000f000e000e,0x240023002300220021002100200020001f001e001e001d001d001c001c001b,0x2a002a002a0029002900290029002900280027002600260026002500250025,0x34003300320031003000300030002f002e002d002c002c002c002b002b002b,0x3f003e003d003c003c003b003b003a00390039003800380037003700360035,0x4d004c004b004a004900490048004700460045004500440043004200410040,0x5a005900580057005600560055005400530053005200510050004f004f004e,0x650064006400630062006100600060005f005e005d005d005c005b005a005a,0x7500740073007200710070006f006e006d006c006b006a0069006800670066,0x810080007f007f007e007d007c007b007a0079007900780078007700770076,0x8b008a008a008a008900890088008800870087008600850084008300820082,0x9100900090008f008f008e008e008e008d008d008c008c008c008c008b008b,0x9b009a00990098009800970097009600950094009300930092009200920090,0xa800a800a700a600a500a400a300a200a100a0009f009e009d009d009c009c,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00aa00a9,0xc500c400c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b7,0xd200d200d100d100d000cf00cf00ce00cd00cc00cb00ca00c900c800c700c6,0xdd00dc00db00da00d900d900d800d700d600d600d600d500d500d400d400d3,0xe600e500e400e400e400e300e300e200e100e000e000df00df00de00dd00dd,0xef00ef00ee00ed00ed00ec00ec00eb00ea00e900e900e800e800e700e700e6,0xfa00f900f800f700f700f600f500f500f400f400f300f200f100f000f000ef,0x1050105010401030102010201010100010000ff00ff00fe00fd00fc00fb00fb,0x113011201110110010f010e010d010c010b010b010a01090108010701070106,0x12201210120011f011e011d011c011b011a0119011801170116011501140113,0x1300130012f012e012d012c012c012b012a0129012801270126012501240123,0x13c013b013b013a013901390138013801370137013601350134013301320131,0x1410141014101410141014001400140013f013f013f013f013e013d013d013d,0x146014601450144014301430142014201410141014101410141014101410141,0x15401530152015101510150014f014f014e014d014c014b014a014901480147,0x16201610160015f015e015e015d015c015c015b015a01590158015701560155,0x16f016f016e016d016c016c016b016a01690168016701660165016401640163,0x17b017a017a017901780177017601760175017401730173017201710170016f,0x18901890188018701860185018401830182018101800180017f017e017d017c,0x1960195019501940193019201910190018f018f018e018d018d018c018b018a,0x1a001a0019f019f019e019e019e019d019c019b019b019a0199019801970197,0x1a501a501a501a401a401a401a301a301a201a201a201a201a101a101a101a0,0x1af01ae01ad01ac01ab01aa01a901a901a801a801a701a701a601a601a601a5,0x1bc01bc01bb01ba01b901b801b701b601b501b401b401b301b201b101b001b0,0x1cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf01be01bd,0x1db01da01d901d801d701d601d501d501d401d301d201d101d001cf01ce01cd,0x1e601e601e501e501e401e301e301e201e201e101e001df01de01dd01dc01dc,0x1f101f001f001f001ef01ee01ed01ed01ec01ec01ec01eb01ea01e901e801e7,0x1fb01fa01f901f901f801f801f801f701f601f501f501f401f401f301f201f1,0x2050204020402030203020202020201020001ff01ff01fe01fd01fd01fc01fc,0x210020f020f020e020e020d020c020c020b020a020902090208020802070206,0x21b021b021a0219021802170216021502150214021402130212021202110211,0x227022602250224022402230222022102210220021f021e021d021d021c]
def localHeights0 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs0 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0 : ∀ i : Fin 32, refOK localPhase0 refs0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32 : ∀ i : Fin 32, refOK localPhase0 refs0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64 : ∀ i : Fin 32, refOK localPhase0 refs0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96 : ∀ i : Fin 32, refOK localPhase0 refs0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128 : ∀ i : Fin 32, refOK localPhase0 refs0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160 : ∀ i : Fin 32, refOK localPhase0 refs0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192 : ∀ i : Fin 32, refOK localPhase0 refs0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224 : ∀ i : Fin 32, refOK localPhase0 refs0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256 : ∀ i : Fin 32, refOK localPhase0 refs0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288 : ∀ i : Fin 32, refOK localPhase0 refs0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320 : ∀ i : Fin 32, refOK localPhase0 refs0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352 : ∀ i : Fin 32, refOK localPhase0 refs0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384 : ∀ i : Fin 32, refOK localPhase0 refs0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416 : ∀ i : Fin 32, refOK localPhase0 refs0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448 : ∀ i : Fin 32, refOK localPhase0 refs0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480 : ∀ i : Fin 32, refOK localPhase0 refs0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512 : ∀ i : Fin 32, refOK localPhase0 refs0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544 : ∀ i : Fin 32, refOK localPhase0 refs0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576 : ∀ i : Fin 32, refOK localPhase0 refs0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608 : ∀ i : Fin 32, refOK localPhase0 refs0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640 : ∀ i : Fin 32, refOK localPhase0 refs0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672 : ∀ i : Fin 32, refOK localPhase0 refs0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704 : ∀ i : Fin 32, refOK localPhase0 refs0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736 : ∀ i : Fin 32, refOK localPhase0 refs0 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 768) : refOK localPhase0 refs0 i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨192,32,24,24⟩
def refs1 : Array ℕ := #[0x235023402340233023202310230022f022e022d022c022c022b022a02290228,0x242024102400240023f023e023e023d023c023b023a02390238023702360236,0x24c024b024b024a024902490248024802470246024602450245024402440243,0x25202520252025102510251025102510250024f024e024e024e024d024d024d,0x25a025a02590258025702570257025602550255025402540254025302530253,0x2650264026302620262026102610260025f025f025e025e025d025d025c025b,0x27202710270026f026e026d026c026b026b026a026a02690268026702660266,0x27f027e027d027c027b027b027a027902780278027702760275027402740273,0x28a0289028902880287028602850285028402830282028202810280027f027f,0x29a0299029802970296029502940293029202910290028f028e028d028c028b,0x2a602a502a402a402a302a202a102a0029f029e029e029d029d029c029c029b,0x2af02ae02ae02ae02ad02ad02ac02ac02ab02ab02aa02aa02a902a802a702a7,0x2b502b402b402b302b302b302b302b302b202b202b102b102b102b102b002af,0x2bf02be02bd02bc02bb02ba02ba02ba02b902b802b702b702b602b602b602b4,0x2cc02cc02cb02ca02c902c802c702c602c502c402c302c202c102c102c002c0,0x2db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02ce02cd,0x2e902e802e802e702e602e502e402e302e202e102e002df02de02dd02dc02db,0x2f602f602f502f502f402f302f302f202f102f002ef02ee02ed02ec02eb02ea,0xdd00dc00db00db02fd02fd02fc02fb02fa02fa02fa02f902f902f802f802f7,0x301030002ff02ff02ff02fe02fe00e200e100e000e000df00df00de00dd00dd,0x30a030a03090308030803070307030603050304030403030303030203020301,0xfa00f900f800f700f700f600f500f500f400f400f300f200f100f000f0030a,0x1050105010401030102010201010100010000ff00ff00fe00fd00fc00fb00fb,0x30b011201110110010f010e010d010c010b010b010a01090108010701070106,0x31a0319031803170316031503140313031203110310030f030e030d030c030b,0x1300130012f012e012d012c012c012b012a03210320031f031e031d031c031b,0x32a032903290328032703270326032603250325032403230322013301320131,0x32d032d032d032d032d014101410141032c032c032c032c0142032b032b032b,0x332033203310330032f032f032e032e032d032d032d032d032d032d032d032d,0x340033f033e033d033c033b033a033a03390338033703360335033503340333,0x34f034e034d034c034b034a0349034803480347034603450344034303420341,0x35c035c035b035a035903590358035703560355035403530352035103510350,0x36903680368036703660365036403640363036203610360035f035e035d035c,0x37603760375037503740373037203710370036f036e036e036d036c036b036a,0x382038103810380037f037e037d037d037c037c037b037a037a037903780377,0x38c038c038b038b038a038a038a038903880387038703860385038403830383,0x39103910391039003900390038f038f038e038e038e038e038d038d038d038c,0x39b039a03990398039703960395039503940394039303930392039203920391,0x3a903a803a703a603a503a403a303a203a103a003a0039f039e039d039c039c,0x3b803b703b603b503b403b303b203b103b003b003af03ae03ad03ac03ab03aa,0x3c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba03b903b8,0x3d203d203d103d103d003cf03cf03ce03ce03cd03cc03cb03ca03c903c803c8,0x3dd03dc03dc03dc03db03da03d903d903d803d803d803d703d603d503d403d3,0x3e703e603e503e503e403e403e403e303e203e103e103e003e003df03de03dd,0x3f003f003f003ef03ef03ee03ee03ed03ec03eb03eb03ea03e903e903e803e8,0x3fb03fa03fa03f903f903f803f703f703f603f503f403f403f303f303f203f1,0x21b021b021a0219021802170216021502150214021402130212021202110211,0x228040704060405040404040403040204010401040003ff03fe03fd03fd03fc]
def localHeights1 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs1 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0 : ∀ i : Fin 32, refOK localPhase1 refs1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32 : ∀ i : Fin 32, refOK localPhase1 refs1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64 : ∀ i : Fin 32, refOK localPhase1 refs1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96 : ∀ i : Fin 32, refOK localPhase1 refs1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128 : ∀ i : Fin 32, refOK localPhase1 refs1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160 : ∀ i : Fin 32, refOK localPhase1 refs1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192 : ∀ i : Fin 32, refOK localPhase1 refs1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224 : ∀ i : Fin 32, refOK localPhase1 refs1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256 : ∀ i : Fin 32, refOK localPhase1 refs1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288 : ∀ i : Fin 32, refOK localPhase1 refs1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320 : ∀ i : Fin 32, refOK localPhase1 refs1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352 : ∀ i : Fin 32, refOK localPhase1 refs1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384 : ∀ i : Fin 32, refOK localPhase1 refs1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416 : ∀ i : Fin 32, refOK localPhase1 refs1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448 : ∀ i : Fin 32, refOK localPhase1 refs1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480 : ∀ i : Fin 32, refOK localPhase1 refs1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512 : ∀ i : Fin 32, refOK localPhase1 refs1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544 : ∀ i : Fin 32, refOK localPhase1 refs1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576 : ∀ i : Fin 32, refOK localPhase1 refs1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608 : ∀ i : Fin 32, refOK localPhase1 refs1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640 : ∀ i : Fin 32, refOK localPhase1 refs1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672 : ∀ i : Fin 32, refOK localPhase1 refs1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704 : ∀ i : Fin 32, refOK localPhase1 refs1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736 : ∀ i : Fin 32, refOK localPhase1 refs1 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 768) : refOK localPhase1 refs1 i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨192,32,48,12⟩
def refs2 : Array ℕ := #[0x415041404140413041204110410040f040e040d040c040c040b040a04090408,0x422042104200420041f041e041e041d041c041b041a04190418041704160416,0x42c042b042b042a042904290428042804270426042604250425042404240423,0x43204320432043104310431043104310430042f042e042e042e042d042d042d,0x43a043a04390438043704370437043604350435043404340434043304330433,0x4450444044304420442044104410440043f043f043e043e043d043d043c043b,0x4510450044f044e044d044d044c044b044b044a044a04490448044704460446,0x45e045d045c045b045a045a0459045804570457045604550454045304530452,0x46a046904680467046604650464046404630462046104610460045f045e045e,0x47a0479047804770476047504740473047204710470046f046e046d046c046b,0x4860485048404840483048204810480047f047e047e047d047d047c047c047b,0x490048f048e048e048d048d048c048c048b048b048a048a0489048804870487,0x495049404940493049304930493049304920492049104910491049104900490,0x49e049d049c049b049b049a049a049a04990498049704970496049604960494,0x4ab04ab04aa04a904a804a704a604a504a404a304a204a104a004a0049f049f,0x30b04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ad04ac,0x12201200120011f011e04bd011c031304bc04bb0310030f04ba030d030c030b,0x4c904c904c804c804c704c604c604c504c404c304c204c104c004bf012304be,0x4d304d204d104d104d004d004cf04ce04cd04cd04cd04cc04cc04cb04cb04ca,0x4de04dd04dc04dc04dc04db04db04da04d904d804d704d604d504d404d304d3,0x4e704e704e604e504e504e404e404e304e204e104e104e004e004df04df04de,0xfa00f904ef00f700f704ee04ed04ed04ec04ec04eb04ea04e904e804e804e7,0x1050105010401030102010201010100010000ff00ff00fe00fd00fc00fb04f0,0x113011201110110010f010e010d010c010b010b010a01090108010701070106,0x31a0319031803170316011d011c011b011a0119011801170116011501140113,0x1300130012f012e012d012c012c012b012a03210320031f031e031d031c031b,0x32a032903290328032703270326032603250325032403230322013301320131,0x32d032d032d032d032d032d032d032d04f1032c032c032c0142032b032b032b,0x3320332033104f504f404f404f304f304f2032d032d032d032d032d032d032d,0x340033f033e033d033d04f904f804f804f704f6033703360335033503340333,0x34f034e034d034c034b034b04fe04fd04fd04fc04fb04fa0344034303420341,0x50605060505050403590359035803570356050305020501050004ff04ff0350,0x50c050b050b046704660465046404640463050a036103610509050805070506,0x51805180517051705160515051405130512051105100510050f050e036b050d,0x52405230523052205210520051f051f051e051e051d051c051c051b051a0519,0x52e052e052d052d052c052c052c052b052a0529052905280527052605250525,0x5350535053505340534053305320532053105310531053105300530052f052e,0x53f053e053d053c053b053a0539053905380538053705370536053605360535,0x54c054c054b054a054905480547054605450544054405430542054105400540,0x55b055a05590558055705560555055405530553055205510550054f054e054d,0x5640563056204130412041104100410040e05610560055f055e055d055c055b,0x56f056f056e056e056d056c056c056b056b056a056905680567056605650565,0x57a057905790579057805770576057605750575057505740573057205710570,0x5840583058205820581058105810580057f057e057e057d057c057b057a057a,0x3f003f003f003ef03ef03ee03ee03ed05880587058705860585058505840584,0x210020f020f020e020e020d020c020c03f603f503f403f403f303f303f203f1,0x5940593059205910590058f058e058d058d058c058c058b058a058a05890589,0x40805a0059f059e059d059d059c059b059a059a059905980597059605960595]
def localHeights2 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs2 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0 : ∀ i : Fin 32, refOK localPhase2 refs2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32 : ∀ i : Fin 32, refOK localPhase2 refs2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64 : ∀ i : Fin 32, refOK localPhase2 refs2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96 : ∀ i : Fin 32, refOK localPhase2 refs2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128 : ∀ i : Fin 32, refOK localPhase2 refs2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160 : ∀ i : Fin 32, refOK localPhase2 refs2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192 : ∀ i : Fin 32, refOK localPhase2 refs2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224 : ∀ i : Fin 32, refOK localPhase2 refs2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256 : ∀ i : Fin 32, refOK localPhase2 refs2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288 : ∀ i : Fin 32, refOK localPhase2 refs2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320 : ∀ i : Fin 32, refOK localPhase2 refs2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352 : ∀ i : Fin 32, refOK localPhase2 refs2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384 : ∀ i : Fin 32, refOK localPhase2 refs2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416 : ∀ i : Fin 32, refOK localPhase2 refs2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448 : ∀ i : Fin 32, refOK localPhase2 refs2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480 : ∀ i : Fin 32, refOK localPhase2 refs2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512 : ∀ i : Fin 32, refOK localPhase2 refs2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544 : ∀ i : Fin 32, refOK localPhase2 refs2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576 : ∀ i : Fin 32, refOK localPhase2 refs2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608 : ∀ i : Fin 32, refOK localPhase2 refs2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640 : ∀ i : Fin 32, refOK localPhase2 refs2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672 : ∀ i : Fin 32, refOK localPhase2 refs2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704 : ∀ i : Fin 32, refOK localPhase2 refs2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736 : ∀ i : Fin 32, refOK localPhase2 refs2 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 768) : refOK localPhase2 refs2 i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨192,32,60,12⟩
def refs3 : Array ℕ := #[0x5ac05ab05ab05aa05a903c203c105a805a705a605a505a505a405a305a205a1,0x5b805b805b705b705b605b505b505b405b305b205b105b005af05ae05ad05ad,0x5c305c205c205c105c005bf05be05be05bd05bc05bc05bb05bb05ba05ba05b9,0x5c905c905c905c805c805c805c805c805c705c705c605c605c505c405c405c4,0x5d105d005cf05ce05cd05cd05cd05cc05cb05cb05ca05ca05ca05c905c905c9,0x5dc05db05da05d905d905d805d805d705d605d605d505d505d405d405d305d2,0x5e805e705e605e505e405e405e305e205e205e105e105e005df05de05dd05dd,0x5f505f405f305f205f105f105f005ef05ee05ee05ed05ec05eb05ea05ea05e9,0x5fb05fa05fa05f90366036503640364036305f805f705f705f6050505f505f5,0x60b060a060906080607060606050604060306020601060005ff05fe05fd05fc,0x61706160615061506140613061206110610060f060f060e047d060d060d060c,0x490048f048f048f061d061d061c061c061b061b061a061a0619061804870487,0x495049404940621062106210621062106200620061f061f061f061f061e0490,0x49e049d049c0627062706260626062606250624062306230622062206220494,0x63106310630062f062e062d062c062b062a0629062804a104a004a0049f049f,0x1130112011104b704b604b504b404b304b204b104b004af04ae04ad04ad0632,0x12201200120011f011e04bd011c011b06350634011801170633011501140113,0x4c904c904c804c804c704c604c604c504c404c304c204c104c004bf012304be,0x63a0639063804d104d0063704cf04ce063604cd04cd04cc04cc04cb04cb04ca,0x4de04dd04dc04dc04dc04db04db063d063c04d804d804d504d5063b063a063a,0x30a04e704e604e504e504e404e404e304e204e104e104e004e004df04df04de,0xfa00f900f800f700f700f600f500f500f400f400f304ea00f100f004e8030a,0x1050105010401030102010201010100010000ff00ff00fe00fd00fc00fb00fb,0x30b011201110110010f010e010d010c010b010b010a01090108010701070106,0x31a0319031803170316031503140313031203110310030f030e030d030c030b,0x644064406430642064106400640063f063e03210320031f031e031d031c031b,0x64b064a064a0649064803270326032603250325032403230322064706460645,0x4f204f204f204f204f2032d032d032d04f104f104f104f1032e064c064c064c,0x6500650064f064e064d064d04f304f304f204f204f204f204f204f204f204f2,0x65b065a06590658065806570656065604f704f6065506540653065306520651,0x668066706660665066406640663066206620661066004fa065f065e065d065c,0x5f505f5045f06730672067206710670066f066e066d066c066b066a066a0669,0x67b067a067a067906780677067606760675067405f105f105f205f305f405f5,0x68806880687068706860685068406830682068106800680067f067e067d067c,0x6950694069406930692069106900690068f068f068e068d068c068b068a0689,0x6a106a0069f069f069e069e069e069d069c069b069a06990698069706960696,0x6a606a606a606a506a506a506a406a406a306a306a306a306a206a206a206a1,0x6b106b006af06ae06ad06ac06ab06aa06a906a906a806a806a706a706a706a6,0x6be06be06bd06bc06bb06ba06b906b806b706b606b606b506b406b306b206b2,0x5a106cc06cb06ca06c906c806c706c606c506c506c406c306c206c106c006bf,0x6d606d506d406d306d206d106d006cf06ce040d06cd040c040b040a040905a1,0x6e206e106e006e006df06de06de06dd06dd06dc06db06da06d906d806d706d7,0x6ed06ec06ec06ec06eb06ea06e906e906e806e806e806e706e606e506e406e3,0x58405830582058206f406f406f406f306f206f106f106f006f006ef06ee06ee,0x6f606f606f606f503ef03ee03ee03ed05880587058705860585058505840584,0x6fe06fd06fd06fc06fc06fb06fa06fa020b020a0209020906f906f906f806f7,0x70a070a07090708070707060705070407040703070307020701070006ff06ff,0x5a106cc0715071406c907130712071107100710070f070e070d070c070c070b]
def localHeights3 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs3 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0 : ∀ i : Fin 32, refOK localPhase3 refs3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32 : ∀ i : Fin 32, refOK localPhase3 refs3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64 : ∀ i : Fin 32, refOK localPhase3 refs3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96 : ∀ i : Fin 32, refOK localPhase3 refs3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128 : ∀ i : Fin 32, refOK localPhase3 refs3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160 : ∀ i : Fin 32, refOK localPhase3 refs3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192 : ∀ i : Fin 32, refOK localPhase3 refs3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224 : ∀ i : Fin 32, refOK localPhase3 refs3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256 : ∀ i : Fin 32, refOK localPhase3 refs3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288 : ∀ i : Fin 32, refOK localPhase3 refs3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320 : ∀ i : Fin 32, refOK localPhase3 refs3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352 : ∀ i : Fin 32, refOK localPhase3 refs3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384 : ∀ i : Fin 32, refOK localPhase3 refs3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416 : ∀ i : Fin 32, refOK localPhase3 refs3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448 : ∀ i : Fin 32, refOK localPhase3 refs3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480 : ∀ i : Fin 32, refOK localPhase3 refs3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512 : ∀ i : Fin 32, refOK localPhase3 refs3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544 : ∀ i : Fin 32, refOK localPhase3 refs3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576 : ∀ i : Fin 32, refOK localPhase3 refs3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608 : ∀ i : Fin 32, refOK localPhase3 refs3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640 : ∀ i : Fin 32, refOK localPhase3 refs3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672 : ∀ i : Fin 32, refOK localPhase3 refs3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704 : ∀ i : Fin 32, refOK localPhase3 refs3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736 : ∀ i : Fin 32, refOK localPhase3 refs3 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 768) : refOK localPhase3 refs3 i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨192,32,72,24⟩
def refs4 : Array ℕ := #[0x71e071d071d071c071b071a07190718071703be03bc03bc03bb03ba03b90716,0x72a072a072907290728072707270726072507240723072207210720071f071f,0x7350734073407330732073207310730072f072e072e072d072d072c072c072b,0x73c073c073c073b073b073a073a073a07390739073807380738073707360736,0x74405d1074307420741074107410740073f073f073e073e073d073c073c073c,0x74f074e074d074c074c074b074b074a07490749074807480747074707460745,0x75b075a07590758075707570756075507550754075407530752075107500750,0x5060507050805090361036107630762076105ee0760075f075e075d075d075c,0x5fb05fa05fa05f9076a07690768076807670766076507650764050505060506,0x773077207710608060706060605060406030770076f076e076d076c076b05fc,0x77807770776077606140613061206110610060f060f060e060e077507750774,0x61e077b077b077b077a061d061c061c061b061b061a061a0619061807790779,0x77d077c077c0621062106210621062106200620061f061f061f061f061e061e,0x49e049d049c062706270626062606260625062406230623062206220622077c,0x63106310630062f062e062d062c062b062a0629062804a104a004a0049f049f,0x30b04b904b804b704b604b504b404b304b204b104b004af04ae04ad04ad0632,0x12201200120011f011e04bd011c031304bc04bb0310030f04ba030d030c030b,0x4c904c904c804c804c704c604c604c504c404c304c204c104c004bf012304be,0x4d304d204d104d104d004d004cf04ce04cd04cd04cd04cc04cc04cb04cb04ca,0x301030002ff02ff02ff02fe02fe04da04d904d704d704d604d604d404d304d3,0xef030a03090308030803070307030603050304030403030303030203020301,0x78807870786078507850784078307830782078207810780077f077e077e00ef,0x79307930792079107900790078f078e078e078d078d078c078b078a07890789,0x2db02da02d9079e079d079c079b079a07990799079807970796079507950794,0xc507a300c400c300c207a202e402e307a107a002e002df079f02dd02dc02db,0x7b007b007af07ae07ad07ac07ac07ab07aa07a907a807a707a607a507a400c7,0x7bc07bb07bb07ba07b907b907b807b807b707b707b607b507b407b307b207b1,0x7c107c107c107c107c107c007c007c007bf07bf07bf07bf07be07bd07bd07bd,0x7c707c707c607c507c407c407c307c307c207c107c107c107c107c107c107c1,0x7d407d307d207d107d107d007cf07cf07ce07cd07cc07cb07ca07ca07c907c8,0x7e307e207e107e007df07de07dd07dc07dc07db07da07d907d807d707d607d5,0x7f007f007ef07ee07ed07ed07ec07eb07ea07e907e807e707e607e507e507e4,0x7fb07fa07fa006307f907f807f707f6028407f507f407f407f307f207f1027f,0x8090809080808070806080508040803080208010800080007ff07fe07fd07fc,0x8150814081408130812081108100810080f080f080e080d080d080c080b080a,0x820081f081e081e081d081d081d081c081b081a081a08190818081708160816,0x825082508250824082408240823082308220822082208220821082108210820,0x830082f082e082d082c082b082a082908280828082708270826082608260825,0x83d083d083c083b083a08390838083708360835083508340833083208310831,0x84c084b084a08490848084708460845084408440843084208410840083f083e,0x85508540853085208510850084f084f084e022d084d022c022b022a0229084c,0x861086108600860085f085e085e085d085c085b085a08590858085708560856,0x6ee086b086b086b086a08690868086808670867086708660865086408630862,0x58405830582058206f406f406f406f306f206f106f106f006f006ef06ee06ee,0x20502050205086e086e086d086d086c03ec03eb03eb03ea03e903e903e803e8,0x8780877087708760876087508740874087308720871087108700870086f0206,0x8840883088208810880087f087e087d087d087c087c087b087a087a08790879,0x716055a088f088e088d088d088c088b088a088a088908880887088608860885]
def localHeights4 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs4 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0 : ∀ i : Fin 32, refOK localPhase4 refs4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32 : ∀ i : Fin 32, refOK localPhase4 refs4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64 : ∀ i : Fin 32, refOK localPhase4 refs4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96 : ∀ i : Fin 32, refOK localPhase4 refs4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128 : ∀ i : Fin 32, refOK localPhase4 refs4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160 : ∀ i : Fin 32, refOK localPhase4 refs4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192 : ∀ i : Fin 32, refOK localPhase4 refs4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224 : ∀ i : Fin 32, refOK localPhase4 refs4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256 : ∀ i : Fin 32, refOK localPhase4 refs4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288 : ∀ i : Fin 32, refOK localPhase4 refs4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320 : ∀ i : Fin 32, refOK localPhase4 refs4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352 : ∀ i : Fin 32, refOK localPhase4 refs4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384 : ∀ i : Fin 32, refOK localPhase4 refs4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416 : ∀ i : Fin 32, refOK localPhase4 refs4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448 : ∀ i : Fin 32, refOK localPhase4 refs4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480 : ∀ i : Fin 32, refOK localPhase4 refs4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512 : ∀ i : Fin 32, refOK localPhase4 refs4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544 : ∀ i : Fin 32, refOK localPhase4 refs4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576 : ∀ i : Fin 32, refOK localPhase4 refs4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608 : ∀ i : Fin 32, refOK localPhase4 refs4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640 : ∀ i : Fin 32, refOK localPhase4 refs4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672 : ∀ i : Fin 32, refOK localPhase4 refs4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704 : ∀ i : Fin 32, refOK localPhase4 refs4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736 : ∀ i : Fin 32, refOK localPhase4 refs4 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 768) : refOK localPhase4 refs4 i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨192,32,96,24⟩
def refs5 : Array ℕ := #[0x8980897089708960895089408930892089101d301d101d101d001cf01ce0890,0x8a608a608a508a508a408a308a208a108a0089f089e089d089c089b089a0899,0x8b008af08af08ae08ad08ad08ac08ac08ab08aa08aa08a908a908a808a808a7,0x8b608b608b608b508b508b508b508b508b408b308b208b208b208b108b108b1,0x8bf08bf08be08bd08bc08bc08bb08ba08b908b908b808b808b808b708b708b7,0x8cb08ca08c908c808c808c708c708c608c508c508c408c308c208c208c108c0,0x8d808d708d608d508d408d308d208d108d108d008d008cf08ce08cd08cc08cc,0x8e308e208e101720173017308e008df08de08de08dd08dc08db08da08da08d9,0x8ef08ee08ee08ed08ec08eb08ea08ea08e908e808e708e608e508e408e308e3,0x8ff08fe08fd08fc08fb08fa08f908f808f708f608f508f408f308f208f108f0,0x90b090a09090909090809070906090509040903090309020902090109010900,0x9150914091409140913091309120912091109110910090f090e090d090c090c,0x91a091909190918091809180918091809170917091609160916091609150915,0x9230922092109200920091f091f091f091e091d091c091c091b091b091b0919,0x63106310630062f062e062d062c062b062a0629062809260925092509240924,0x113011201110930010e092f092e092d092c092b092a09290928092709270632,0x12201200120011f011e04bd011c011b06350634011801170633011501140113,0x4c904c904c804c804c704c604c604c504c404c304c204c104c004bf012304be,0x4d304d204d104d104d004d004cf04ce04cd04cd04cd04cc04cc04cb04cb04ca,0xe600e500e400e400e400e300e300e200e104d704d704d604d604d404d304d3,0xef00ef00ee00ed00ed00ec00ec00eb00ea00e900e900e800e800e700e700e6,0x93409330932093109310784078307830782078207810780077f077e077e00ef,0x93f093f093e093d093c093c093b093a093a0939093909380937093609350935,0x94c094b094a0949094802d70947094609450945094409430942094109410940,0x95a095909580957095609550954095309520951095000bb094f094e094d094c,0x9680968096709660965096409640963096209610960095f095e095d095c095b,0x9740973097309720971097109700970096f096f096e096d096c096b096a0969,0x9770977097707c207c207c207c207c2097609760976097607c3097509750975,0x97d097d097c097b097a097a0979097809770977097709770977097709770977,0x98b098a098909880988098709860986098509840983098209810980097f097e,0x99a09990998099709960996099509940993099209910990098f098e098d098c,0x9a709a709a609a509a409a409a309a209a109a0099f099e099d099c099c099b,0x9b409b309b209b109b009af09ae09ae09ad09ac005609ab09aa09a909a809a7,0x9c109c109c009c009bf09be09bd09bc09bb09ba09b909b909b809b709b609b5,0x9ce09cd09cd09cc09cb09ca09c909c909c809c709c609c509c509c409c309c2,0x9d809d809d709d709d609d609d609d509d409d309d309d209d109d009cf09cf,0x9dd09dd09dd09dc09dc09dc09db09db09da09da09da09da09d909d909d909d8,0x9e809e709e609e509e409e309e209e109e009e009df09df09de09de09de09dd,0x9f609f509f409f309f209f109f009ef09ee09ed09ed09ec09eb09ea09e909e9,0xa050a040a030a020a010a0009ff09fe09fd09fd09fc09fb09fa09f909f809f7,0xa0d0a0c0a0b0a0a0a090a080a070a07000600050a0600040003000200010000,0x861086108600860085f085e085e085d085d0a130a120a110a100a0f0a0e0a0e,0x6ed06ec06ec06ec06eb06ea06e906e908670867086708660865086408630862,0x1fc0a170a160a160a150a150a1503e303e20a140a14057c057c057b057a057a,0xa1c0a1b0a1b0a1a0a1a0a190a190a18020001ff01ff01fe01fd01fd01fc01fc,0xa270a260a260a250a250a240a230a230a220a210a200a200a1f0a1f0a1e0a1d,0xa330a320a310a300a2f0a2e0a2d0a2c0a2c0a2b0a2b0a2a0a290a290a280a28,0x8900a3f0a3e0a3d0a3c0a3c0a3b0a3a0a390a390a380a370a360a350a350a34]
def localHeights5 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs5 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0 : ∀ i : Fin 32, refOK localPhase5 refs5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32 : ∀ i : Fin 32, refOK localPhase5 refs5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64 : ∀ i : Fin 32, refOK localPhase5 refs5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96 : ∀ i : Fin 32, refOK localPhase5 refs5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128 : ∀ i : Fin 32, refOK localPhase5 refs5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160 : ∀ i : Fin 32, refOK localPhase5 refs5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192 : ∀ i : Fin 32, refOK localPhase5 refs5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224 : ∀ i : Fin 32, refOK localPhase5 refs5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256 : ∀ i : Fin 32, refOK localPhase5 refs5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288 : ∀ i : Fin 32, refOK localPhase5 refs5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320 : ∀ i : Fin 32, refOK localPhase5 refs5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352 : ∀ i : Fin 32, refOK localPhase5 refs5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384 : ∀ i : Fin 32, refOK localPhase5 refs5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416 : ∀ i : Fin 32, refOK localPhase5 refs5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448 : ∀ i : Fin 32, refOK localPhase5 refs5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480 : ∀ i : Fin 32, refOK localPhase5 refs5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512 : ∀ i : Fin 32, refOK localPhase5 refs5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544 : ∀ i : Fin 32, refOK localPhase5 refs5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576 : ∀ i : Fin 32, refOK localPhase5 refs5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608 : ∀ i : Fin 32, refOK localPhase5 refs5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640 : ∀ i : Fin 32, refOK localPhase5 refs5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672 : ∀ i : Fin 32, refOK localPhase5 refs5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704 : ∀ i : Fin 32, refOK localPhase5 refs5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736 : ∀ i : Fin 32, refOK localPhase5 refs5 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 768) : refOK localPhase5 refs5 i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨192,32,120,24⟩
def refs6 : Array ℕ := #[0xa4d0a4c0a4c0a4b0a4a0a490a480a470a460a450a440a440a430a420a410a40,0xa5a0a590a580a580a570a560a560a550a540a530a520a510a500a4f0a4e0a4e,0xa640a630a630a620a610a610a600a600a5f0a5e0a5e0a5d0a5d0a5c0a5c0a5b,0xa6a0a6a0a6a0a690a690a690a690a690a680a680a670a670a670a660a650a65,0xa710a710a70008e0a6f0a6f0a6f0a6e0a6d0a6c0a6b0a6b0a6b0a6a0a6a0a6a,0xa7d0a7c0a7b0a7a0a7a0a790a790a780a770a770a760a760a750a740a730a72,0xa8a0a890a880a870a860a860a850a840a840a830a830a820a810a800a7f0a7e,0xb700b60a950a940a930a930a920a910a900a900a8f0a8e0a8d0a8c0a8c0a8b,0xaa00a9f0a9f0a9e0a9d0a9c0a9b0a9b0a9a0a990a980a980a970a9600b700b7,0x9350aaf0aae0aad0aac0aab0aaa0aa90aa80aa70aa60aa50aa40aa30aa20aa1,0xaba0ab90ab80ab80ab70ab60ab50ab40ab30ab20ab20ab10ab10ab00ab00934,0xac30ac20ac20ac20ac10ac10ac00ac00abf0abf0abe09100abd0abc0abb0abb,0x91a091909190ac60ac60ac60ac60ac60ac50ac50ac40ac40ac40ac40ac30ac3,0xacb0aca0ac90ac80ac80ac70ac7091f091e091d091c091c091b091b091b0919,0xad80ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acd0acc0acc,0x113011201110930010e092f092e092d092c092b092a09290928092709270ad9,0x12201200120011f011e04bd011c011b06350634011801170633011501140113,0x2f604c904c804c804c704c604c604c504c404c304c204c104c004bf012304be,0xdd00dc00db00db02fd02fd02fc02fb02fa02fa02fa02f902f902f802f802f7,0xe600e500e400e400e400e300e300e200e100e000e000df00df00de00dd00dd,0xae10ae10ae00adf0adf0ade0ade0add0adc0adb0adb0ada0ada00e700e700e6,0xaec0aeb0aea0ae90ae90ae80ae70ae70ae60ae60ae50ae40ae30ae20ae20ae1,0xaf70af70af60af50af40af40af30af20af20af10af10af00aef0aee0aed0aed,0x16f01700b020b010b0000b30aff0afe0afd0afd0afc0afb0afa0af90af90af8,0xb110b100b0f0b0e0b0d0b0c0b0b0b0a0b090b080b070b060b050b040b03016f,0xb1f0b1f0b1e0b1d0b1c0b1b0b1b0b1a0b190b180b170b160b150b140b130b12,0xb2b0b2a0b2a0b290b280b280b270b270b260b260b250b240b230b220b210b20,0xb300b300b300b300b300b2f0b2f0b2f0b2e0b2e0b2e0b2e09790b2d0b2d0b2c,0xb360b360b350b340b330b330b320b320b310b310b300b300b300b300b300b30,0xb440b430b420b410b410b400b3f0b3e0b3d0b3c0b3b0b3a0b390b390b380b37,0xb520b510b500b4f0b4e0b4e0b4d0b4c0b4c0b4b0b4a0b490b480b470b460b45,0x1cc0a400b5e0b5d0b5c0b5c0b5b0b5a0b590b580b570b560b550b540b540b53,0xb6a0b690b690b680b670b660b650b650b640b630b620b620b610b600b5f01cc,0xb770b770b760b760b750b740b730b720b710b700b6f0b6f0b6e0b6d0b6c0b6b,0xb840b830b830b820b810b800b7f0b7e0b7d0b7d0b7c0b7b0b7b0b7a0b790b78,0xb8e0b8e0b8d0b8d0b8c0b8c0b8c0b8b0b8a0b890b890b880b870b860b850b85,0xb930b930b930b920b920b920b910b910b900b900b900b900b8f0b8f0b8f0b8e,0xb9e0b9d0b9c0b9b0b9a0b990b980b980b970b960b950b950b940b940b940b93,0xbab0bab0baa0ba90ba80ba70ba60ba50ba40ba30ba30ba20ba10ba00b9f0b9f,0x2270bb70bb602240bb50bb40bb30bb20bb20bb10bb00baf0bae0bad0bac,0xa0d0a0c0a0b0a0a0a090a080a070a07000600050a0600040003000200010000,0x6e206e20bbb0bbb0bba0bb90bb90bb8085c085b085a08590858085708560856,0x3dd03dc03dc03dc03db03da03d903d90bc0057505750bbf0bbe0bbd0bbc06e3,0xbc80bc70bc60bc60bc50bc50bc501f701f60bc40bc40bc30bc30bc20bc10bc1,0xbd10bd00bd00bcf0bcf0bce0bce0bcd0bcc0bcb0bcb0bca0bc90bc90bc80bc8,0xb780bdb0bdb0bda0bda0bd90bd80bd80bd70bd60bd50bd50bd40bd40bd30bd2,0xbe60be60be50be40be30be20be10be00be00bdf0bdf0bde0bdd0bdd0bdc0bdc,0xa400bf20bf10bf00bef0bef0bee0bed0bec0bec0beb0bea0be90be80be80be7]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 768) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨192,32,144,24⟩
def refs7 : Array ℕ := #[0xbff0bfe0bfe0bfd0bfc0bfb0bfa0bf90bf80bf70bf60bf60bf50bf4027e0bf3,0xc0c0c0c0c0b0c0b0c0a0c090c080c070c060c050c040c030c020c010c000c00,0xc160c150c150c140c130c130c120c120c110c100c100c0f0c0f0c0e0c0e0c0d,0xc1c0c1c0c1c0c1b0c1b0c1a0c1a0c1a0c190c190c180c180c180c170c170c17,0xc220c220c2102b30c200c200c200c1f0c1e0c1e0c1d0c1d0c1d0c1c0c1c0c1c,0xc2e0c2d0c2c0c2b0c2b0c2a0c2a0c290c280c280c270c260c250c250c240c23,0xc390af70c380c370c360c360c350c340c340c330c330c320c310c300c2f0c2f,0x94c094b0c440c430c420c420c410c400c3f0c3f0c3e0c3d0c3c0c3b0c3b0c3a,0xc500c4f0c4f0c4e0c4d0c4c0c4b0c4b0c4a0c490c480c470c460c45094c094c,0x7890c5f0c5e0c5d0c5c0c5b0c5a0c590c580c570c560c550c540c530c520c51,0xc6a0c690c680c680c670c660c650c640c630c620c620c610c610c600c600788,0xac30ac20ac20ac20ac10ac10ac00ac00abf0abf0abe0abe0c6d0c6c0c6b0c6b,0xc730c720c720c710c710c710c710c710c700c700c6f0c6f0c6f0c6f0c6e0ac3,0xacb0aca0ac90ac80ac80ac70ac70ac70c770c760c750c750c740c740c740c72,0xad80ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acd0acc0acc,0x113011201110930010e092f092e092d092c092b092a09290928092709270ad9,0x31a03180318031703160c780314031304bc0634011801170633011501140113,0x2f602f602f502f502f402f302f302f202f102f002ef0c7c0c7b0c7a031b0c79,0xc7e0c7d00da00da00d902fd02fc02fb02fa02fa02fa02f902f902f802f802f7,0xc870c860c850c850c850c840c840c830c820c810c810c800c800c7f0c7e0c7e,0xc900c900c8f0c8e0c8e0c8d0c8d0c8c0c8b0c8a0c8a0c890c890c880c880c87,0x9000c9a0c990c980c980c970c960c960c950c950c940c930c920c910c910c90,0xa890a890ca30ca20ca10ca10ca00c9f0c9f0c9e0c9e0c9d0c9c0c9b08ff08ff,0x35c08e20caf0cae0cad0cac0cab0caa0ca90ca90ca80ca70ca60ca50ca50ca4,0xcbe0cbd0cbc0cbb0cba0cb90cb80cb70cb60cb50cb40cb30cb20cb10cb0035c,0xccc0ccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc30cc20cc10cc00cbf,0xcd90cd80cd70cd60cd50cd50cd40cd40cd30cd30cd20cd10cd00ccf0cce0ccd,0xcdc0cdc0cdc0cdc0cdc0cdc0cdc0cdc0cdb0cdb0cdb0cdb0b320cda0cda0cda,0xce10ce10ce0038f0cdf0cdf0cde0cde0cdd0cdd0cdd0cdd0cdd0cdd0cdd0cdc,0xcee0ced0cec0ceb0ceb0cea0ce90ce90ce80ce70ce60ce50ce40ce40ce30ce2,0xcfc0cfb0cfa0cf90cf80cf80cf70cf60cf60cf50cf40cf30cf20cf10cf00cef,0x89008900d080d070d060d060d050d040d030d020d010d000cff0cfe0cfe0cfd,0xd150d140d140d130d120d110d100d0f0d0e0d0d0d0c0d0c0d0b0d0a0d0903b8,0xd220d220d210d210d200d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d180d170d16,0xd2e0d2d0d2d0d2c0d2b0d2a0d290d280d270d270d260d250d250d240d230a27,0xd390d380d370d370d360d360d360d350d340d330d330d320d310d300d2f0d2f,0xd3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3b0d3b0d3b0d3b0d3a0d3a0d3a0d39,0xd490d480d470d460d450d440d430d430d420d420d410d410d400d400d400d3f,0xbab0bab0baa0ba90ba80ba70ba60ba50d4f0d4e0d4e0d4d0d4c0d4b0d4a0d4a,0xa050a040a030a020a010a0009ff09fe0bb20bb20bb10bb00baf0bae0bad0bac,0xd5c0d5b0d5a0d590d580d570d56084f084e0d550d540d530d520d510d500228,0x3d20d5e0d5d0d5d056d056c056c056b06dd06dc06db06da06d906d806d706d7,0x1f101f001f001f001ef01ee01ed01ed0d640d630d630d620d610d600d5f03d3,0xd6e0d6d0d6c0d6c0d6b0d6b0d6b0d6a0d690d680d680d670d670d660d650d65,0xd760d760d760d750d750d740d740d730d720d710d710d700d6f0d6f0d6e0d6e,0xd810d800d800d7f0d7f0d7e0d7d0d7d0d7c0d7b0d7a0d7a0d790d790d780d77,0xd8d0d8d0d8c0d8b0d8a0d890d880d870d870d860d860d850d840d840d830d82,0xbf30d990d980d970d960d960d950d940d930d930d920d910d900d8f0d8f0d8e]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 768) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨192,16,168,24⟩
def refs8 : Array ℕ := #[0xda60da50da50da40da30da20da10da00d9f0d9e0d9d0d9d0d9c0d9b0d9a07f0,0xdb40db30db20db10db00daf0dae0dad0dad0dac0dab0dab0daa0da90da80da7,0xdc00dbf0dbf0dbe0dbd0dbd0dbc0dbc0dbb0dbb0dba0db90db80db70db60db5,0xdc70dc60dc60dc50dc50dc50dc50dc50dc40dc40dc40dc30dc30dc20dc20dc1,0xdcd0dcc0dcc0dcb0dca0dc90dc90dc90dc80dc80dc80dc70dc70dc70dc70dc7,0xdd90dd80dd80dd70dd60dd50dd40dd40dd30dd20dd10dd00dcf0dce0dce0dcd,0x93f093f093e0af50de00de00ddf0dde0dde0ddd0ddd0ddc0ddb0ddb0dda0dda,0x2db02da0ded0dec0deb079d0dea0de90de80de70de60de50de40de30de20de1,0xdf80df70df70df60df50df40df30df30df20df10df00c480def0dee02db02db,0x7890c5f0c5e0e050e040e030e020e010e000dff0dfe0dfd0dfc0dfb0dfa0df9,0xe0a0e090e080e080e070e070e060c650c630c620c620c610c610c600c600788,0xc6e0c6e0e120e120e110e110e110e100e0f0e0e0e0e0e0d0e0d0e0c0e0c0e0b,0xc730c730c730e130e130e130e130e130c700c700c700c700c6f0c6f0c6f0c6e,0xacb0ac90ac90e170e170ac70e160e160c760c760c750e150e140e140e140c73,0x6310e1c0e1b0ad60ad40e1a0ad30ad10ad10acf0acf0ace0e190e190e180e18,0x30b04b904b804b704b604b504b40e1f04b204b104b00e1e04ae04ad0e1d0632,0x31a03180e2003170316031503140313031204bb0310030f04ba030d030c030b,0xd200d200d100d10e2200cf00cf00ce00cd00cc02ee02ee0e210c7a031b0c79,0xe290e280e270e270e2600d900d800d80e250e250e2500d50e240e230e2300d3,0xe320e310e310e300e300e2f0e2f0e2e0e2d0e2c0e2c0e2c0e2b0e2a0e2a0e29,0xe3c0e3b0e3b0e3a0e390e380e380e370e360e350e350e340e340e330e330e32,0x60c0e450e440e430e430e420e420e420e410e410e400e3f0e3e0e3d0e3d0e3c,0x8d70e4d0e4c08d508d408d40e4b0e4a0e4a0e490e490e480e470e46060b060b,0x50605070e5a0e590e580e570e560e550e540e530e520e510e500e4f0e4f0e4e,0xe670e660e650e640e630e620e610e610e600e5f0e5e0e5e0e5d0e5c0e5b0506,0xe740e740e730e720e710e700e6f0e6e0e6d0e6c0e6b0e6b0e6a0e690e680e68,0xe7e0e7d0e7d01a601a701a701a80e7c0e7b0e7b0e7a0e790e780e770e760e75,0xe820e820e820e810e810e810e810e810e800e800e800e800cde0e7f0e7f0e7f,0xe870e860e860e850e85053405340e840e830e830e820e820e820e820e820e82,0xe930e920e910e900e900e8f0e8e0e8e0e8d0e8d0e8c0e8b0e8a0e890e890e88,0xea00e9f0e9e0e9d0e9c0e9c0e9b0e9a0e990e980e980e970e960e960e950e94,0x55b055b0eac0eab0eaa0eaa0ea90ea80ea70ea60ea50ea40ea30ea20ea20ea1,0xeb80eb70eb70eb60eb50eb40eb30eb20eb10eb00eaf0eaf0eae0ead05a205a1,0xec60ec50ec40ec30ec20ec10ec10ec00ebf0ebe0ebd0ebd0ebc0ebb0eba0eb9,0xed50ed40ed30ed20ed10ed00ecf0ece0ecd0ecc0ecb0eca0ec90ec806fd0ec7,0xede0ede0edd0edd0edd0edc0edc0edb0eda0ed90ed90ed80ed80ed70ed70ed6,0xee30ee30ee30ee20ee20ee20ee20ee20ee10ee00ee00ee00edf0edf0edf0ede,0xd490d480d470d460d450d440d440d430ee60ee60ee50ee50ee40ee40ee40ee3,0x9f609f60eec0eeb0eea0ee90ee80ee70ba40ba30ba30ba20ba10ba00b9f0b9f,0x84c084b084a084908480847084608450ef30ef20ef10ef00eef0eee0eed09f7,0x415056305630efe0efd0efc0efb06cf06ce0efa0ef90ef80ef70ef60ef50ef4,0xf090f080f070f070f060f050f050f040f030f0203cc03cc0f010f000eff03c8,0xf140f130f120f120f110f110f100f0f0f0e0f0d0f0d0f0c0f0c0f0b0f0b0f0a,0xf1d0f1d0f1c0f1c0f1c0f1b0f1b0f1a0f190f180f180f170f170f160f150f15,0xf270f270f270f260f260f250f240f230f220f210f200f200f1f0f1f0f1f0f1e,0xf310f300f300f2f0f2f0f2e0f2e0f2d0f2c0f2c0f2b0f2b0f2a0f2a0f290f28,0x9990f3b0f3a0f390f380f380f370f360f360f350f350f340f330f330f320f32,0x7f00f490f480f470f460f450f440f430f420f410f400f3f0f3e0f3d0f3d0f3c]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 768) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨208,16,168,24⟩
def refs9 : Array ℕ := #[0xda60f4c0da50da40f4b0da20da10da10d9f0d9e0f4a0d9d0d9c0d9b0d9a07f0,0xdb40db40db20db10f500daf0dae0f4f0dad0dac0f4e0dab0daa0f4d0da80da7,0xdc00dbf0dbf0dbe0dbd0dbd0dbc0dbc0dbb0dbb0dba0db90db80db70db60db5,0xdc70dc70dc70f510f510f510f510f510dc30dc30dc30dc30dc30dc20dc20dc0,0xf550dcd0dcd0f540f530f530dca0dca0f520f520f520dc80dc80dc80dc80dc7,0xf5c0f5b0f5b0f5a0f5a0f590dd50dd50f580f580f570dd10f560dcf0dcf0f55,0xf64093f0f630af50af40de00f620f610f610f600f600f5f0f5e0f5e0f5d0f5d,0x2db02da0ded0dec0deb0deb0dea0de90de80de80de60f660f650de30de30de1,0xf680f670f670df60df50df40df30df30df20df10df00c480def0dee02db02db,0xf710f71078a078a0f700f6f0e030f6e0f6e0f6d0f6c0dfe0f6b0f6a0f690dfa,0xe0c0f7c0f7c0e090f7b0f7a0f790f780f770f770c630f760f750f740f730f72,0xc6f0c6f0c6f0c6e0c6e0e120e120e120f7f0f7f0e0f0e0f0e0e0f7e0f7d0f7d,0xf820f820f820f810f810f810f810f810f800f800f800f800f800c700c700c70,0xf860ac90f850e170e170e160e160e160f840f840e150e150e140f830f830f82,0x6310e1c0e1b0ad60ad40e1a0ad30ad10ad10acf0f870ace0e190e190e180e18,0x30b04b904b804b704b604b504b40e1f04b204b104b00e1e04ae04ad0e1d0632,0xf8903180e200f880316031503140313031204bb0310030f030e030d030c030b,0xf910f910f900f900f8f0f8e0f8e00cd0f8d0f8c02ee0f8b0e210f8a0c790c79,0xf9a0f990f990f990f980f970f960f960f950f950f950f940f940f930f930f92,0xe340e330e330f9f0f9f0f9e0f9e0e300f9d0f9c0f9c0e2d0e2d0f9b0f9a0f9a,0xfa60fa50fa50fa40fa30fa20fa20e390fa10fa00fa00e360e360e350e350e34,0xfae060d060d0fad0fac0fab0fab0fab0faa0faa0fa90fa90fa80fa70fa70fa6,0xe4d0e4d0e4c0fb60fb50fb50fb40fb30fb30fb20fb20fb10fb00fb00faf0faf,0x50605070e5a0e590e570e570fba0e550e540e530e520fb90fb80e4f0e4f0fb7,0xe670e660e660e640e630e620fbc0e610e600e5f0fbb0e5e0e5d0e5c0e5b0506,0xe740e740e730e720e710e700e700e6e0e6d0fbf0fbe0e6b0e6a0e690fbd0e68,0xe7e0e7d0e7d01a601a701a701a80e7c0e7b0e7b0e7a0e790e780e770e760e75,0xe820e820e820e810e810e810e810e810e800e800e800e800cde0e7f0e7f0e7f,0xfc40fc30fc30fc20fc20e850e8505340fc10fc10fc00fc00fc00fc00e820e82,0xfcc0fcb0e920fca0fc90fc80fc80e8f0fc70fc70fc60e8c0fc50e8a0e8a0fc4,0xea00ea00e9e0fd50fd40fd40fd30fd20fd10fd00fd00fcf0fce0fce0fcd0e95,0x55b055b0eac0fda0eaa0eaa0fd90ea80ea70ea70ea50fd80ea30fd70fd70fd6,0xfe00fdf0fdf0eb60eb50fde0fdd0fdc0fdb0eb00eaf0eaf0eae0ead05a205a1,0xfeb0feb0fea0fea0fe90fe80fe70fe60fe50fe40fe30fe30ebc0fe20fe10eb9,0xff30ff20ff20ed40ff10ff10ff00ff00fef0fee0fee0fed0fed0fec0fec0878,0xedf0edf0edf0ede0ede0ede0edd0edd0ff60ff60eda0eda0ed90ff50ff40ff4,0xff90ff90ff90ff80ff80ff80ff80ff80ff70ff70ee10ee10ee10ee00ee00ee0,0xd490d480d470d460d450d440d430d430d420d420ee50ee50d400d400d400ff9,0x9f609f60eec0eeb0eea0ee90ee80ee70ba40ba30ba30ba20ba10ba00b9f0b9f,0x84c084b084a084908480847084608450ef30ef20ef10ef00eef0eee0eed09f7,0xffc056305620efe0ffb0efc06cf06cf06ce0ffa0ef90ef80ef70ef60ef50ef4,0x100110000fff0fff0ffe0ffd0ffd0f0403ce03cd03cc03cb03ca0f0003c803c8,0x100a1009100910091008100710061006100510041004100310031002100201e7,0x10111011101110100f1d0f1d0f1c100f100e100d100d0f190f19100c100b100b,0x10181017101710161016101510151014101310120f220f220f220f210f200f20,0x102110201020101f101f101e101e101e101d101c101b101b101a101a10191018,0x102c102b102a10290f3810281027102610261025102510241023102310221022,0x7f00f490f480f470f450f45102f0f430f410f410f40102e0f3e102d102d0f3c]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 768) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c3]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((575/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c4]
  have hsmall : ((600/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> linarith only [c2]
  by_cases hcut0 : γ ≤ ((96:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((48:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((24:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((60:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((72:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((144:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((120:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((168:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
          182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((208:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
