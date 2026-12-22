import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x2d002d401b04,0x370036401b05,0x40003e401b06,0x490047401b07,0x570054411b08,0x5f005b411b09,0x660062411a0a,0x72006d421a0b,0x790074421a0c,0x81007b421a0d,0x84007e431a0d,0x8c0085431a0e,0x93008b431a0f,0x96008e441a0f,0x9e0094441a10,0xa8009d451a11,0xaf00a3451a12,0xb900ab461a13,0xc000b1461a14,0xc200b3471a14,0xc900b8471a15,0xca00b9481915,0xd100be481916,0xdb00c5491917,0xe400cc4a1918,0xed00d24b1919,0xf600d94c191a,0xff00df4d191b,0x10000e04e191b,0x10700e44e191c,0x10800e34f181c,0x10f00e74f181d,0x11000e850181d,0x11700ec50181e,0x11900ed51181e,0x11a00ee52181e,0x12100f152181f,0x12300f253181f,0x12100ef53171f,0x12300f054171f,0x12400f155171f,0x11c00ed54171e,0x11d00ee55171e,0x11a00e954161e,0x11300e654161d,0x10d00e354161c,0x10b00e253161c,0x10400df53161b,0xfc00da52161a,0xf400d3521519,0xf200d2511519,0xec00ce511518,0xea00cc501518,0xe300c9501517,0xdb00c34f1516,0xd400bf4f1515,0xd200bd4e1515,0xcc00b94e1514,0xca00b74d1514]
  | 1 => #[0xc300b24d1513,0xc200b04d1413,0xba00aa4c1412,0xb100a34b1411,0xa8009c4a1410,0xa200974a140f,0x9f009449140f,0x99008f49140e,0x93008a49140d,0x90008748140d,0x89008248140c,0x86007f47140c,0x80007a47140b,0x75007046130a,0x6b0067451309,0x650062451308,0x61005d441308,0x5a0058441307,0x540052441306,0x4f004d431306,0x480047431305,0x3c003b421304,0x2c002c411303,0x260025411202,0xd000d401201,0x401200,0x3f1200,0x3e1201,0x3e1202,0x3d1203,0x3d1204,0x3c1205,0x3c1105,0x3c1106,0x3b1107,0x3b1108,0x1400103b1109,0x3a1109,0x1400103a110a,0x2b00253a110b,0x3a00333a110c,0x46003f3a110d,0x3a003339100d,0x47003e39100e,0x53004839100f,0x5d0052391010,0x67005a391011,0x710062391012,0x7a0069391013,0x830070391014,0x80006d390f14,0x890073390f15,0x96007e3a0f16,0x9e00833a0f17,0xa600883a0f18,0xaa008c3b0f18,0xb100913b0f19,0xaf008c3b0e19,0xb600913b0e1a,0xba00943c0e1a,0xc100973c0e1b,0xc4009a3d0e1b,0xcc009d3d0e1c,0xcf00a03e0e1c]
  | 2 => #[0xd600a33e0e1d,0xd6009f3f0d1d,0xe000a3400d1e,0xe200a4410d1e,0xe800a6410d1f,0xea00a7420d1f,0xe6009f420c1f,0xe800a0430c1f,0xea00a1440c1f,0xec00a1450c1f,0xee00a2460c1f,0xec009a470b1f,0xe60099470b1e,0xe8009a480b1e,0xea009a490b1e,0xe40099490b1d,0xe00090490a1d,0xe200904a0a1d,0xdd00904a0a1c,0xd7008f4a0a1b,0xd900904b0a1b,0xd3008f4b0a1a,0xcb00854b0919,0xc500844b0918,0xc000844b0917,0xbb00844b0916,0xb500834b0915,0xb300784b0815,0xad00784b0814,0xa600774a0813,0xa100774a0812,0x9c00764a0811,0x990075490811,0x940074490810,0x8f007349080f,0x85006848070e,0x80006748070d,0x78006447070c,0x73006247070b,0x6a005d46070a,0x65005a460709,0x610056450709,0x5b0051450608,0x56004e450607,0x51004a440607,0x4d0047440606,0x42003e430605,0x3e003b430604,0x320030420603,0x230022410602,0x200020410501,0x400500,0x3f0500,0x3e0500,0x3e0501,0x3d0502,0x3c0503,0x3c0404,0x3b0405,0x3a0406,0x390407,0x390408,0x380409,0x37040a]
  | 3 => #[0x36040b,0x36030c,0x35030c,0x35030d,0x34030e,0x33030f,0x320310,0x320311,0x310212,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0216,0x2e0117,0x2d0118,0x2d0119,0x2d011a,0x2d011b,0x2d001b,0x2c001b,0x2c001c,0x2d001d,0x2c001d,0x2d001e,0x2e001e,0x2e001f,0x2f001f,0x30001f,0x31001f,0x32001f,0x33001f,0x33001e,0x34001e,0x43000a35011e,0x3d000935011d,0x45000b36011d,0x4b000d37011d,0x46000c37011c,0x4d000d38011c,0x48000d38011b,0x68001e39021b,0x68001f3a021a,0x6900203b0219,0x64001f3b0218,0x6900203c0218,0x6500203c0217,0x7600303d0317,0x7100303d0316,0x7100303e0315,0x6c00303e0314,0x7100313f0314,0x6c00313f0313,0x6700313f0312,0x6e003e3f0412,0x6e003f400411,0x69003f400410,0x63003e40040f,0x62003f41040e,0x5d003e41040d,0x57003d41040c,0x52003c41040b,0x55004341050b,0x4f004041050a]
  | 4 => #[0x49003d410509,0x44003a410508,0x3e0036410507,0x380032410506,0x32002e410505,0x2e002b410604,0x1c001a400603,0x130013400602,0xb000b400601,0x400600,0x3f0600,0x3f0701,0x3e0702,0x3d0703,0x3d0704,0x3c0705,0x3c0706,0x3b0707,0x3b0808,0x3a0808,0x3a0809,0x39080a,0x38080b,0x38080c,0x37080d,0x36080e,0x36080f,0x35090f,0x100006350910,0x340910,0x16000b340911,0x1c000f330912,0x220013320913,0x280017310914,0x370023300a15,0x3c00272f0a16,0x42002a2e0a17,0x47002e2d0a18,0x4d00312c0a19,0x5300352b0a1a,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x650043290b1c,0x71004c290b1d,0x770052290c1d,0x7d0056280c1e,0x88005d280c1f,0x8d0064280d1f,0x92006a280e1f,0x870062280e1e,0x81005f290e1d,0x860064290f1d,0x7b005c290f1c,0x8000612a0f1c,0x7400582a0f1b,0x7a005d2b0f1b,0x6e00542b0f1a,0x7400592c0f1a,0x6f00562d0f19,0x73005a2d1019,0x6d00562e1018,0x6700532f1017,0x62004f301016]
  | 5 => #[0x5c004b311015,0x570047321014,0x550047331113,0x500044341112,0x4c0040351111,0x3d0033351110,0x47003d361110,0x38002f36110f,0x43003a37110f,0x34002c37110e,0x20001937110d,0x30002938110d,0x1f001938120c,0x2f002939120c,0x1b001639120b,0x1800143a120a,0x1700133b1209,0x3b1208,0x3c1207,0x3c1206,0x3d1205,0x3e1204,0x3e1303,0x3e1302,0x3f1301,0x3f1300,0x401300,0xd000d401301,0x180017401302,0x210021401303,0x220021401403,0x2b002a401404,0x340033401405,0x3d003b401406,0x450043401407,0x4d004a401408,0x550052401409,0x5d005940140a,0x65006040140b,0x6d006740140c,0x76006e40150d,0x7800703f150e,0x8000773f150f,0x88007d3f1510,0x8300783e1510,0x8b007f3e1511,0x9300863e1512,0x8e00813d1512,0x9600883d1513,0x9e008e3d1514,0xa400933c1615,0xac00993c1616,0xa800953b1616,0xb0009c3b1617,0xac00983a1617,0xb5009e3a1618,0xb1009b391618,0xb900a1391619,0xbe00a438161a,0xba00a037161a,0xc300a737161b,0xc100a636171b,0xca00ad36171c,0xc700aa35171c]
  | 6 => #[0xd000b035171d,0xcc00ad34171d,0xc900aa33171d,0xd200b033171e,0xce00ad32171e,0xcb00aa31171e,0xd400b031171f,0xd100ad30171f,0xd300b130181f,0xd000ae2f181f,0xcc00ab2e181f,0xc900a72d181f,0xc500a42c181f,0xbd00a02c191e,0xba009c2b191e,0xaf00942b191d,0xa4008c2b191c,0x9900832b191b,0x93007e2c191a,0x9500812c1a1a,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x6200552e1a15,0x69005c2f1a15,0x5b004f2f1a14,0x620056301a14,0x540049301a13,0x4d0043311a12,0x46003d321a11,0x35002e321b10,0x320026331b0f,0x2e0021341b0e,0x2b001f351b0d,0x27001c351b0c,0x27001c361b0c,0x220019361b0b,0x1e0015371b0a,0x180012381b09,0x12000d391b08,0xc0008391b07,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b02,0x3d1c02,0x3e1c01,0x3e1c00,0x3f1c00,0x401c00,0x200020411c01,0x270026411c02,0x370036421c03,0x3e003d421c04,0x4b004a431c05,0x570056441c06,0x5e005c441c07,0x690066451c08,0x70006d451c09,0x7a0077461c0a,0x81007d461c0b]
  | 7 => #[0x8b0086471c0c,0x92008c471c0d,0x9a0093471d0e,0x9d0096481d0e,0xa4009c481d0f,0xab00a2481d10,0xb400aa491d11,0xbb00b0491d12,0xc300b6491d13,0xca00bc491d14,0xd300c34a1d15,0xd100c1491d15,0xda00c94a1d16,0xe200ce4a1d17,0xe900d44a1d18,0xe700d2491d18,0xee00d7491d19,0xf600dd491d1a,0xfd00e2491d1b,0x10300e5481d1c,0x10500e8481e1c,0x10c00ed481e1d,0x10a00eb471e1d,0x11200f0471e1e,0x11100ef461e1e,0x10f00ed451e1e,0x11700f3451e1f,0x11500f1441e1f,0x11300f0431e1f,0x11200ee421e1f,0x11000ed411e1f,0x10e00eb401e1f,0x10c00e93f1e1f,0x10100e13e1e1e,0xfe00de3d1e1e,0xf500d93d1e1d,0xf300d63c1e1d,0xf000d33b1e1d,0xe700cd3b1e1c,0xdb00c43a1e1b,0xd300bd3a1e1a,0xcf00ba391e1a,0xc700b3391e19,0xba00a8381e18,0xb100a1381e17,0xa80099381e16,0x9e0091381e15,0x950089381e14,0x96008a381f14,0x8c0082381f13,0x820079381f12,0x78006f381f11,0x6d0066381f10,0x62005b381f0f,0x560050381f0e,0x480043381f0d,0x51004c391f0d,0x43003f391f0c,0x390030391f0b,0x350028391f0a,0x2f00243a1f09,0x2a00203a1f08,0x23001b3b1f07,0x1c00153b1f06]
  | 8 => #[0x13000e3c1f05,0x800063c1f04,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00,0x401f00,0xe000e401f01,0x270027411f02,0x370037421f03,0x3e003e421f04,0x4c004b431f05,0x530051431f06,0x580056441f06,0x5f005d441f07,0x6a0068451f08,0x750072461f09,0x7c0078461f0a,0x7f007c471f0a,0x860082471f0b,0x90008b481f0c,0x970091481f0d,0x990093491e0d,0xa00099491e0e,0xaa00a24a1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xbc00b24c1e11,0xc300b84c1e12,0xcc00c04d1e13,0xd600c74e1e14,0xdc00cd4e1e15,0xdf00cf4f1e15,0xe500d44f1e16,0xee00db501e17,0xf500e0501e18,0xf700e2511e18,0xfe00e7511e19,0x10000e8521e19,0x10700ed521e1a,0x11000f3531e1b,0x11700f8531e1c,0x11f00fd531e1d,0x12000fe541e1d,0x1270102541e1e,0x12f0106541e1f,0x12d0105531e1f,0x12c0104521e1f,0x12a0103511e1f,0x1290100511d1f,0x12000fa501d1e,0x11e00f94f1d1e,0x11700f54f1d1d,0x11500f34e1d1d,0x11300f24d1d1d,0x10c00ed4d1d1c,0x10a00ec4c1d1c,0x10300e74c1d1b,0x10100e54b1d1b,0xfa00e04b1d1a,0xf800de4a1d1a,0xf000d94a1d19,0xe500d0481d18,0xde00cb481d17]
  | 9 => #[0xdb00c9471d17,0xd400c3471d16,0xd200c1461d16,0xca00bb461d15,0xc100b3451d14,0xc000b1451c14,0xb800ab451c13,0xb600a9441c13,0xae00a3441c12,0xa4009a431c11,0x9d0094431c10,0x92008a421c0f,0x8a0083421c0e,0x83007d421c0d,0x7f0079411c0d,0x770072411c0c,0x6f006b411c0b,0x670064411c0a,0x63005f401c0a,0x5a0057401c09,0x52004f401c08,0x490047401c07,0x40003f401c06,0x370036401c05,0x1c001b3f1c04,0x1c001b3f1b04,0x3f1b03,0x3f1b02,0x3f1b01,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x230023401903,0x2d002c401904,0x360035401905,0x3f003d401906,0x480046401907,0x560053411908,0x5d005a411909,0x65006141180a,0x70006c42180b,0x78007242180c,0x7f007942180d,0x83007c43180d,0x8a008243180e,0x92008943180f,0x95008c44180f,0x9c0092441810,0xa6009a451811,0xad00a0451812,0xb600a8461813,0xbd00ad461814,0xbf00ae471714,0xc600b3471715,0xc800b5481715,0xcf00ba481716,0xd800c1491717,0xe100c74a1718,0xea00ce4b1719,0xf300d44c171a,0xfb00d94d171b,0xfa00d64d161b,0xfc00d84e161b]
  | 10 => #[0x10200db4e161c,0x10400dd4f161c,0x10b00e04f161d,0x10d00e150161d,0x11300e450161e,0x11500e551161e,0x11700e752161e,0x11d00e952161f,0x11b00e552151f,0x11d00e653151f,0x11e00e754151f,0x11c00e254141f,0x11e00e355141f,0x11600e054141e,0x11700e155141e,0x10f00de54141d,0x10900db54141c,0x10700d754131c,0x10500d653131c,0xff00d353131b,0xf700cf52131a,0xf100cc521319,0xef00cb511319,0xe800c8511318,0xe700c6501318,0xe000c3501317,0xdf00c0501217,0xd600bb4f1216,0xd000b74f1215,0xce00b54e1215,0xc800b24e1214,0xc600b04d1214,0xc000ac4d1213,0xb700a64c1212,0xaf009f4b1211,0xa600984a1210,0x9f00924a110f,0x9c009049110f,0x96008b49110e,0x90008749110d,0x8d008448110d,0x87007f48110c,0x84007c47110c,0x7e007747110b,0x74006e46110a,0x6a0065451109,0x640060451108,0x5f005b441008,0x590056441007,0x530050441006,0x4d004b431006,0x470046431005,0x3b003a421004,0x2c002b411003,0x250025411002,0xd000d401001,0x401000,0x400f00,0x3f0f00,0x3e0f01,0x3e0f02,0x3d0f03,0x3d0f04,0x3c0f05]
  | 11 => #[0x3c0f06,0x3b0e07,0x3b0e08,0x3b0e09,0x3a0e09,0x3a0e0a,0x23001d3a0e0b,0x33002c3a0e0c,0x4000383a0e0d,0x35002d390e0d,0x430039390e0e,0x400036390d0e,0x4c0040390d0f,0x560049390d10,0x600051390d11,0x6a0059390d12,0x730060390d13,0x7b0066390d14,0x84006c390d15,0x810068390c15,0x8e00723a0c16,0x9600773a0c17,0x9d007b3a0c18,0xa1007e3b0c18,0xa900823b0c19,0xb000863b0c1a,0xb000833c0b1a,0xb700863c0b1b,0xbb00883d0b1b,0xc2008b3d0b1c,0xc5008d3e0b1c,0xcc008f3e0b1d,0xcb00883f0a1d,0xd4008b400a1e,0xd6008c410a1e,0xdc008c410a1f,0xde008d420a1f,0xe0008e430a1f,0xdc008343091f,0xdd008444091f,0xdf008445091f,0xe1008446091f,0xde007947081f,0xd9007947081e,0xdb007948081e,0xdd007949081e,0xd7007949081d,0xd2006c49071d,0xd4006c4a071d,0xcf006c4a071c,0xca006c4a071b,0xcc006c4b071b,0xc8006c4b071a,0xbe006a4b0619,0xb9006a4b0618,0xb5006a4b0617,0xb0006a4b0616,0xab006a4b0615,0xa7006a4b0515,0xa3006a4b0514,0x9c00654a0513,0x9700654a0512,0x9300654a0511,0x900060490511]
  | 12 => #[0x8c0060490510,0x880060490410,0x84006049040f,0x7d005b48040e,0x79005b48040d,0x71005547040c,0x6d005547040b,0x65004f46040a,0x5e004f460309,0x5a0048450309,0x560048450308,0x520048450307,0x4d0040440307,0x490040440306,0x3f0037430305,0x3b0037430304,0x30002d420303,0x220021410302,0x200020410201,0x400200,0x3f0200,0x3e0200,0x3e0201,0x3d0202,0x3c0203,0x3c0104,0x3b0105,0x3a0106,0x390107,0x390108,0x380109,0x37010a,0x37000a,0x36000b,0x36000c,0x35000c,0x35000d,0x34000e,0x33000f,0x320010,0x320011,0x310012,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0016,0x2e0017,0x2d0018,0x2d0019,0x2d001a,0x2f011f,0xf000030011f,0x23000331011f,0x30000632011f,0x5d001833021f,0x56001733021e,0x5d001934021e,0x63001b35021e,0x5c001a35021d,0x62001b36021d,0x74002a36031d,0x79002c37031d,0x73002b37031c]
  | 13 => #[0x78002d38031c,0x72002c38031b,0x78002d39031b,0x77002e3a031a,0x77002f3b0319,0x81003d3b0419,0x7b003c3b0418,0x80003e3c0418,0x7a003d3c0417,0x7f003e3d0417,0x79003e3d0416,0x79003f3e0415,0x79004a3e0514,0x7e004c3f0514,0x79004b3f0513,0x73004a3f0512,0x73004b400511,0x6d004a400510,0x67004840050f,0x6b005040060f,0x69005141060e,0x63004e41060d,0x5d004c41060c,0x57004841060b,0x51004541060a,0x4b0041410609,0x470040410708,0x41003b410707,0x3b0036410706,0x340031410705,0x2e002c410704,0x1c001b400703,0x140013400702,0xb000b400701,0x400800,0x3f0800,0x3f0801,0x3e0802,0x3d0803,0x3d0804,0x3c0905,0x3c0906,0x3b0907,0x3b0908,0x3a0908,0x3a0909,0x39090a,0x38090b,0x380a0c,0x370a0d,0x360a0e,0x17000d360a0f,0x350a0f,0x1c0010350a10,0x340a10,0x210014340a11,0x260018330a12,0x330023320b13,0x380026310b14,0x3d002a300b15,0x43002e2f0b16,0x4900312e0b17,0x54003c2d0c18,0x5a003f2c0c19]
  | 14 => #[0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x97006f280f1f,0x8c0068280f1e,0x8a006929101d,0x7f006129101c,0x8400662a101c,0x79005d2a101b,0x7e00622b101b,0x7300592b101a,0x78005e2c101a,0x7c00622c111a,0x76005e2d1119,0x70005a2e1118,0x6b00572f1117,0x650053301116,0x60004f311115,0x5d004e321214,0x58004a331213,0x530047341212,0x4e0043351211,0x400036351210,0x4a0040361210,0x3b003236120f,0x46003d37120f,0x37002f37120e,0x24001d37120d,0x33002c38120d,0x22001c38130c,0x32002c39130c,0x1e001939130b,0x1b00173a130a,0x1900163b1309,0x3b1308,0x3c1307,0x3c1306,0x3d1305,0x3d1304,0x3e1304,0x3e1403,0x3e1402,0x3f1401,0x3f1400,0x401400,0xd000d401401,0x180018401402,0x340033401505,0x3d003b401506,0x460043401507,0x4e004b401508,0x560052401509,0x5e005a40150a,0x66006140150b,0x6e006840150c,0x7900713f160e,0x8100783f160f,0x89007f3f1610,0x84007a3e1610,0x8c00813e1611]
  | 15 => #[0x9400873e1612,0x9000833d1612,0x98008a3d1613,0xa000903d1614,0xb2009e3b1717,0xae009a3a1717,0xb600a13a1718,0xb3009d391718,0xbb00a4391719,0xc000a738171a,0xbc00a337171a,0xc500aa37171b,0xd200b335181d,0xce00b034181d,0xcb00ad33181d,0xd400b333181e,0xd100b032181e,0xcd00ad31181e,0xd600b431181f,0xce00ae2e191f,0xcb00ab2d191f,0xc700a72c191f,0xa7008f2b1a1c,0x9c00862b1a1b,0x5d00522f1b14,0x640059301b14,0x56004c301b13,0x4f0046311b12,0x48003f321b11,0x100013b1c05,0x3c1c04,0x3c1c03,0x10b00ea481d1d,0x10900e9471d1d,0x11100ee471d1e,0x10f00ec461d1e,0x10d00eb451d1e,0x11500f0451d1f,0x11300ee441d1f,0x11200ed431d1f,0x8b0080381e13,0x810077381e12,0x77006e381e11,0x6c0064381e10,0x61005a381e0f,0x54004f381e0e,0x470042381e0d,0x50004b391e0d,0x42003e391e0c,0x34002f391e0b,0x2f0024391e0a,0x2a00203a1e09,0x24001b3a1e08,0x1e00163b1e07,0x1600113b1e06,0xd000a3c1e05,0x200013c1e04,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x401e00,0xe000e401e01,0x270027411e02]
  | 16 => #[0x370037421e03,0x3e003d421e04,0x4b004a431e05,0x530051431e06,0x580056441e06,0x5f005d441e07,0x6a0067451e08,0x750072461e09,0x7b0078461e0a,0x7f007b471e0a,0x850081471d0b,0x8f008a481d0c,0x960090481d0d,0x990093491d0d,0xa00099491d0e,0xa900a14a1d0f,0xb200a94b1d10,0xb900af4b1d11,0xbc00b14c1d11,0xc200b74c1d12,0xcc00be4d1d13,0xd500c64e1d14,0xdb00cb4e1d15,0xde00cd4f1d15,0xe400d24f1d16,0xed00d9501d17,0xf400de501d18,0xf600e0511d18,0xfd00e5511d19,0xff00e6521d19,0x10600eb521d1a,0x10f00f1531d1b,0x11600f6531d1c,0x11d00fa531d1d,0x11f00fb541d1d,0x1260100541d1e,0x12d0104541d1f,0x12c0101541c1f,0x12a0100531c1f,0x12800fe521c1f,0x12700fd511c1f,0x11e00f8501c1e,0x11c00f64f1c1e,0x11500f24f1c1d,0x11300f14e1c1d,0x11200ef4d1c1d,0x10a00eb4d1c1c,0x10900e94c1c1c,0x10000e24c1b1b,0xfe00e14b1b1b,0xf700dc4b1b1a,0xf500da4a1b1a,0xee00d54a1b19,0xec00d3491b19,0xe400ce491b18,0xe200cc481b18,0xdb00c7481b17,0xd900c5471b17,0xd200c0471b16,0xd000be461b16,0xc800b8461b15,0xbf00b0451b14,0xb700aa451b13,0xb500a8441b13]
  | 17 => #[0xad00a2441b12,0xa30099431b11,0x9c0092431b10,0x900088421a0f,0x890081421a0e,0x7e0077411a0d,0x760070411a0c,0x6e0069411a0b,0x62005e401a0a,0x590056401a09,0x51004e401a08,0x480046401a07,0x3f003e401a06,0x360035401a05,0x1b001a3f1a04,0x3f1a03,0x3f1902,0x3f1901,0x460045411b06,0x4e004c411b07,0x630060421b09,0x6a0066421a0a,0x760071431a0b,0x7d0077431a0c,0x880081441a0d,0x8f0088441a0e,0x990091451a0f,0xa00097451a10,0xa30099461a10,0xaa009f461a11,0xb100a5461a12,0xb400a8471a12,0xbb00ad471a13,0xc400b5481a14,0xce00bd491a15,0xcd00bb491915,0xd400c0491916,0xd600c24a1916,0xdd00c74a1917,0xdf00c94b1917,0xe600ce4b1918,0xe800cf4c1918,0xef00d44c1919,0xf100d64d1919,0xf800da4d191a,0xf900dc4e191a,0x10200e24f191b,0x10900e64f191c,0x10b00e750191c,0x10900e450181c,0x11200e951181d,0x11c00ef53181e,0x12400f354181f,0x11b00ea55161e,0xe100c74f1517,0xc100b04c1513,0xc000ae4c1413,0xb700a74b1412,0xae00a04a1411,0x7c007746140b,0x72006d45130a,0x420041421305,0x3e1203,0x3c1107]
  | 18 => #[0x1500123c1108,0x2900253b110a,0x3800323b110b,0x44003e3b110c,0x4f00483b110d,0x4e00463b100d,0x5000473a100e,0x5a00503a100f,0x6400583a1010,0x6d00603a1011,0x7c006d3b1012,0x8400733b1013,0x8c00793b1014,0x8a00763b0f14,0x92007c3b0f15,0x9a00823b0f16,0x9f00853c0f16,0xa6008a3c0f17,0xae008f3c0f18,0xb100933d0f18,0xb900973d0f19,0xb600933d0e19,0xc100993e0e1a,0xc8009d3e0e1b,0xcb009f3f0e1b,0xd200a23f0e1c,0xd500a4400e1c,0xdc00a7400e1d,0xde00a8410e1d,0xdb00a2410d1d,0xdd00a3420d1d,0xe400a5420d1e,0xe500a6430d1e,0xee00a9440d1f,0xf000a9450d1f,0xf000a3470c1f,0xf200a3480c1f,0xf300a4490c1f,0xf0009b490b1f,0xf1009b4a0b1f,0xec009b4a0b1e,0xed009b4b0b1e,0xe8009b4b0b1d,0xe400904b0a1d,0xe600914c0a1d,0xe000904c0a1c,0xdb00904c0a1b,0xd500904c0a1a,0xcf00854d0919,0xcd00854c0919,0xc700854c0918,0xc200844c0917,0xbd00844c0916,0xb800844c0915,0xb500794c0815,0xb000794c0814,0xa800784b0813,0xa300784b0812,0x9700754a0810,0x88006a49070e,0x7b006648070c,0x480044440605,0x310213,0x300215]
  | 19 => #[0x2f0216,0x2f0117,0x2f0118,0x2e0118,0x2e0119,0x2e011a,0x2e011b,0x2e001b,0x2e001c,0x2e001d,0x2f001e,0x30001e,0x34001f,0x35001f,0x36001e,0x37001e,0x50000d37011e,0x52000e38011d,0x57000f39011d,0x59000f3a011c,0x5a00103b011b,0x7300203b021b,0x7700213c021b,0x7300213c021a,0x7800213d021a,0x7300213d0219,0x7400213e0218,0x7000213e0217,0x8000313f0317,0x7b00313f0316,0x7b0032400315,0x770032400314,0x760032410313,0x710032410312,0x770041410412,0x720040410411,0x6d0040410410,0x6b004142040f,0x66004042040e,0x61004042040d,0x5c003f42040c,0x57003e42040b,0x5a004742050b,0x54004542050a,0x4f0042420509,0x4a003f420508,0x44003c420507,0x280027410603,0x3e0701,0x3c0704,0x3b0706,0x390809,0x38080a,0x37080c,0x36080d,0x35080e,0x35080f,0x34090f,0x330910,0x330911,0x320912,0x310913,0x120006300914,0x2900172f0a15]
  | 20 => #[0x30001c2e0a16,0x3700212d0a17,0x3d00252c0a18,0x8c0067290e1e,0x8b00692a0f1d,0x8500652b0f1c,0x8000622c0f1b,0x7a005f2d0f1a,0x75005b2e0f19,0x7800602e1019,0x73005c2f1018,0x790061301018,0x6e0058301017,0x74005e311017,0x690055311016,0x640052321015,0x5f004e331014,0x5d004e341113,0x58004b351112,0x540048361111,0x500045371110,0x4c004338110f,0x40003738110e,0x3c003539110d,0x3c00363a120c,0x2d00283a120b,0x2b00273b120a,0x1800153c1208,0x3d1206,0x3f1302,0x4d004a3f1409,0x5600523f140a,0x5f00593f140b,0x6700603f140c,0x7000693f150d,0x6a00633e150d,0x72006a3e150e,0x7b00713e150f,0x7e00733d1510,0x86007a3d1511,0x8100753c1511,0x89007c3c1512,0x8d007f3b1513,0x9600863b1514,0x9b008b3a1615,0xa400913a1616,0xa0008d391616,0xa80094391617,0xa40090381617,0xad0097381618,0xa90093371618,0xb2009a371619,0xb7009d36161a,0xb3009a35161a,0xbc00a035161b,0xb8009d34161b,0xba00a034171b,0xc000a333171c,0xc500a632171d,0xc100a331171d,0xc700a730171e,0xc400a42f171e,0xca00a72e171f,0xc100a12b181f]
  | 21 => #[0xbe009d2a181f,0xb600992a191e,0xab00902a191d,0xa000882a191c,0x95007e2a191b,0x8e00792b191a,0x90007c2b1a1a,0x8400722b1a19,0x2e002e411c03,0x520050431c06,0x650062441c08,0x770073451c0a,0x880083461c0c,0xa10099471d0f,0xa8009f471d10,0xb200a8481d11,0xb900ae481d12,0xc000b4481d13,0xc800b9481d14,0xcf00bf481d15,0xd600c5481d16,0xec00d6481d19,0xea00d4471d19,0xf200d9471d1a,0xfa00df471d1b,0xf800dd461d1b,0xff00e2461d1c,0x10100e4461e1c,0x10700e8451e1d,0x10500e7441e1d,0x10d00ec441e1e,0x10b00ea431e1e,0x10900e73e1e1f,0x10600e43d1e1f,0x10300e23c1e1f,0xfb00dc3c1e1e,0xf800d93b1e1e,0xf500d73a1e1e,0xed00d13a1e1d,0xea00ce391e1d,0xe100c7391e1c,0xde00c4381e1c,0xd500be381e1b,0xd200bb371e1b,0xc900b3371e1a,0xbf00ac371e19,0xb200a1361e18,0xa90099361e17,0x9f0091361e16,0x950088361e15,0x8b0080361e14,0x8d0081361f14,0x820078361f13,0x77006e361f12,0x6c0064361f11,0x67005f371f10,0x5b0054371f0f,0x4d0048371f0e,0x410039371f0d,0x3d0035381f0c,0x39002b381f0b,0x2f0024391f09,0x23001b3a1f07,0x13000e3b1f05]
  | 22 => #[0x3c1f03,0x450044431f04,0x630061451f07,0x9a0094491f0d,0xa3009c4a1e0e,0xac00a44b1e0f,0xc600ba4d1e12,0x10e00f2521e1b,0x11600f7521e1c,0x1260101531e1e,0x1290101501e1f,0x12701004f1e1f,0x12500fd4f1d1f,0x11c00f84e1d1e,0x11b00f64d1d1e,0x11200f04c1d1d,0x10800ea4b1d1c,0x10700e94a1d1c,0xff00e34a1d1b,0xf400db481d1a,0xe300ce471d18,0xe100cc461d18,0xd900c7461d17,0xd000bf451d16,0xc600b7441d15,0xbe00b1441d14,0xbb00ad431c14,0xb300a7431c13,0xa9009e421c12,0xa10097421c11,0x9a0091421c10,0x97008e411c10,0x8f0087411c0f,0x870080411c0e,0x7c0076401c0d,0x73006e401c0c,0x6b0067401c0b,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3f1c07,0x3500343f1c06,0x2a00293f1c05,0x450044411906,0x4e004b411907,0x62005f421909,0x69006542180a,0x74006f43180b,0x7c007643180c,0x86007f44180d,0x8d008544180e,0x97008e45180f,0x9f0094451810,0xa10097461810,0xa8009d461811,0xaf00a2461812,0xb200a5471812,0xb900aa471813,0xc200b2481814,0xc100b0481714,0xca00b7491715,0xd100bc491716,0xd300be4a1716,0xda00c34a1717]
  | 23 => #[0xdc00c54b1717,0xe300c94b1718,0xe500cb4c1718,0xec00cf4c1719,0xee00d14d1719,0xf500d54d171a,0xf600d74e171a,0xfd00db4e171b,0xfd00d94f161b,0x10600de50161c,0x10e00e251161d,0x11800e853161e,0x11f00ea53161f,0x12000e855151f,0xdd00be4f1217,0xbd00aa4c1213,0xb500a34b1212,0xac009d4a1211,0x7a007346110b,0x70006b45110a,0x5f005c441108,0x41003f421005,0x3e0f03,0x3d0f05,0x3c0e07,0xa00073c0e08,0x22001d3b0e0a,0x32002c3b0e0b,0x3f00373b0e0c,0x4a00413b0e0d,0x4c00423a0e0e,0x4a003f3a0d0e,0x5400483a0d0f,0x5e00503a0d10,0x6700583a0d11,0x7600643b0d12,0x7e006a3b0d13,0x8600703b0d14,0x8e00753b0d15,0x8b00713b0c15,0x9200763b0c16,0x97007a3c0c16,0x9e007e3c0c17,0xa500823c0c18,0xa900853d0c18,0xb000883d0c19,0xbb008e3e0c1a,0xb800883e0b1a,0xbe008b3e0b1b,0xc2008d3f0b1b,0xc8008f3f0b1c,0xcc0091400b1c,0xd20092400b1d,0xd40093410b1d,0xd0008b410a1d,0xd2008b420a1d,0xd8008c420a1e,0xda008d430a1e,0xe2008e440a1f,0xe4008f450a1f,0xe3008547091f,0xe5008548091f,0xe7008549091f,0xe2007949081f]
  | 24 => #[0xe400794a081f,0xde00794a081e,0xe000794b081e,0xdb00794b081d,0xd6006c4b071d,0xd8006f4c071d,0xd3006f4c071c,0xce006f4c071b,0xca006f4c071a,0xc200744d0619,0xc0006f4c0619,0xbc006f4c0618,0xb7006f4c0617,0xb2006f4c0616,0xae006f4c0615,0xaa006f4c0515,0xa5006f4c0514,0x9f006a4b0513,0x9a006a4b0512,0x8f00654a0510,0x8b00654a0410,0x80006049040e,0x75005b48040c,0x460040440305,0x310013,0x300015,0x2f0016,0x2f0017,0x2f0018,0x2e0018,0x2e0019,0x2e001a,0x3a000833011f,0x42000a34011f,0x49000b35011f,0x68001c35021f,0x68001c36021e,0x6d001e37021e,0x6d001e38021d,0x83002f39031d,0x82002f3a031c,0x8100303b031b,0x8600303c031b,0x8100303c031a,0x8500313d031a,0x8000313d0319,0x8a003f3d0419,0x8900403e0418,0x84003f3e0417,0x8800403f0417,0x8300403f0416,0x830041400415,0x83004e400514,0x81004e410513,0x7c004d410512,0x76004d410511,0x71004c410510,0x6f004d42050f,0x72005642060f,0x6d005442060e,0x67005242060d,0x62004f42060c,0x5c004c42060b,0x57004942060a]
  | 25 => #[0x510046420609,0x4d0045420708,0x470041420707,0x290027410703,0x3e0801,0x3c0804,0x3b0906,0x390909,0x38090a,0x370a0c,0x360a0d,0x350a0e,0x340a0f,0x330a10,0x330a11,0xc0003320a12,0x230015310b13,0x2a001a300b14,0x31001f2f0b15,0x3800242e0b16,0x3f00292d0b17,0x4c00342c0c18,0x91006c290f1e,0x8f006e2a101d,0x89006a2b101c,0x8400672c101b,0x7e00632d101a,0x8200672d111a,0x7c00642e1119,0x7600602f1118,0x7c0065301118,0x71005c301117,0x770062311117,0x6c0059311116,0x670055321115,0x640055331214,0x5f0051341213,0x5b004e351212,0x56004b361211,0x520048371210,0x4e004538120f,0x42003a38120e,0x3e003739120d,0x3d00373a130c,0x2f002a3a130b,0x2d00293b130a,0x1a00173c1308,0x3d1306,0x3f1402,0x4e004b3f1509,0x5700523f150a,0x5f005a3f150b,0x6800623f150c,0x73006c3e160e,0x7c00733e160f,0x7f00753d1610,0x87007c3d1611,0x8200773c1611,0x8b007e3c1612,0x8f00813b1613,0x9700883b1614,0xaa0096391717,0xa60093381717,0xaf009a381718]
  | 26 => #[0xab0096371718,0xb4009d371719,0xb900a036171a,0xb5009c35171a,0xbe00a335171b,0xc700aa32181d,0xc400a631181d,0xca00aa30181e,0xc600a72f181e,0xc400a42b191f,0xc000a12a191f,0xa2008b2a1a1c,0x9700812a1a1b,0x10500e6451d1d,0x10400e4441d1d,0x10b00e9441d1e,0x10a00e8431d1e,0x11000ec421d1f,0x10e00ea411d1f,0x810076361e13,0x76006d361e12,0x6b0062361e11,0x66005e371e10,0x590053371e0f,0x4c0046371e0e,0x3d0038371e0d,0x380033381e0c,0x340027381e0b,0x2a0020391e09,0x1e00163a1e07,0xd000a3b1e05,0x3c1e03,0x450044431e04,0x630061451e07,0xa2009b4a1d0e,0xac00a44b1d0f,0xc500b94d1d12,0x10d00f0521d1b,0x11400f4521d1c,0x12400fe531d1e,0x12a0101521d1f,0x12500fc501c1f,0x12400fb4f1c1f,0x11b00f54e1c1e,0x11900f44d1c1e,0x11000ee4c1c1d,0x10700e84b1c1c,0x10500e64a1c1c,0xfc00df4a1b1b,0xfa00dd491b1b,0xf300d8491b1a,0xf100d7481b1a,0xea00d2481b19,0xe800d0471b19,0xe000cb471b18,0xde00c9461b18,0xd700c3461b17,0xcd00bc451b16,0xc400b4441b15,0xbc00ae441b14,0xba00ab431b14,0xb200a5431b13,0xa8009d421b12,0xa00096421b11]
  | 27 => #[0x990090421b10,0x96008d411b10,0x8d0085411a0f,0x85007e411a0e,0x7a0074401a0d,0x72006d401a0c,0x6a0065401a0b,0x5b00573f1a0a,0x52004e3f1a09,0x4800463f1a08,0x3f003d3f1a07,0x3400333f1a06,0x2900283f1a05,0x3f1800,0x401700,0xe000d401701,0x190018401702,0x230022401703,0x2c002b401704,0x350034401705,0x3e003c401706,0x470045401707,0x540052411708,0x5c0059411709,0x64006041170a,0x6f006a42160b,0x76007042160c,0x7e007742160d,0x81007a43160d,0x88008043160e,0x90008643160f,0x93008944160f,0x9a008f441610,0xa40097451611,0xab009d451612,0xb400a4461613,0xbb00aa461614,0xbc00aa471514,0xc300af471515,0xcc00b6481516,0xd500bc491517,0xdc00c0491518,0xde00c24a1518,0xe700c84b1519,0xed00cc4b151a,0xef00ce4c151a,0xee00ca4c141a,0xf400ce4c141b,0xf600cf4d141b,0xff00d44e141c,0x10700d84f141d,0x10900d950141d,0x10f00dc50141e,0x10f00d851131e,0x11500da51131f,0x11700db52131f,0x11800dc53131f,0x11600d753121f,0x11800d754121f,0x11000d553121e,0x10900d353121d,0x10700ce53111d,0xff00cb52111c,0xf900c952111b]
  | 28 => #[0xf100c551111a,0xe700bd501019,0xdf00b94f1018,0xd900b74f1017,0xd100b24e1016,0xc900ad4d1015,0xc300aa4d1014,0xbf00a54c0f14,0xb900a24c0f13,0xb1009c4b0f12,0xa800964a0f11,0xa00090490f10,0x9a008c490f0f,0x970089480f0f,0x910085480f0e,0x8b0081480f0d,0x87007c470e0d,0x810077470e0c,0x7d0074460e0c,0x780070460e0b,0x72006b460e0a,0x6e0067450e0a,0x680062450e09,0x5e0059440e08,0x53004f430e07,0x4c004a430e06,0x40003e420d05,0x3a0038420d04,0x2b002a410d03,0x250024410d02,0xc000c400d01,0x400d00,0x3f0d00,0x3e0d01,0x3e0c01,0x3e0c02,0x3d0c03,0x3d0c04,0x3c0c05,0x3c0c06,0x3b0c07,0x3b0c08,0x3b0c09,0x3a0b09,0x3a0b0a,0x1700103a0b0b,0x2b00233a0b0c,0x2c0022390b0d,0x3a002f390b0e,0x460039390b0f,0x4e003e390a10,0x580046390a11,0x61004d390a12,0x6a0053390a13,0x720059390a14,0x7a005f390a15,0x8700683a0a16,0x8400623a0916,0x8b00663a0917,0x9200693a0918,0x97006d3b0918,0x9e00703b0919,0xa500723b091a,0xa4006c3c081a]
  | 29 => #[0xab006e3c081b,0xae00703d081b,0xb500713d081c,0xb800733e081c,0xbe00743e081d,0xc200753f081d,0xbc00693f071d,0xc5006a40071e,0xc7006b41071e,0xcd006b41071f,0xcf006b42071f,0xd1006b43071f,0xca005e43061f,0xcc005e44061f,0xce005e45061f,0xd0005e46061f,0xc8005046051f,0xca005547051f,0xc6005547051e,0xc8005b48051e,0xc9006049051e,0xc5006049051d,0xbd006049041d,0xbf00654a041d,0xbb00654a041c,0xb700654a041b,0xac006a4b031a,0xa9006a4b0319,0xa5006a4b0318,0xa2006a4b0317,0x9e006a4b0316,0x9800654a0315,0x8f00654a0215,0x8c00654a0214,0x8900654a0213,0x8600654a0212,0x800060490211,0x7d0060490210,0x710060490110,0x6c005b48010f,0x6a005b48010e,0x68005b48010d,0x62005547010c,0x60005547010b,0x5b004f46010b,0x59004f46010a,0x4f004f460009,0x480048450009,0x480048450008,0x400040440007,0x400040440006,0x370037430005,0x2d002d420004,0x2d002d420003,0x200020410002,0x200020410001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3b0005]
  | 30 => #[0x3a0006,0x390007,0x390008,0x380009,0x2e0015,0x2d0117,0x2c0119,0x2c011a,0x2c011b,0x2c021b,0x2c021c,0x2c021d,0x34000d2c031e,0x3f00122d031e,0x4a00162d031f,0x52001a2e031f,0x59001d2f031f,0x6a002b2f041f,0x70002e30041f,0x75003131041f,0x7b003332041f,0x86004032051f,0x8b004233051f,0x84004033051e,0x88004334051e,0x8d004535051e,0x86004335051d,0x8b004536051d,0x93005136061d,0x97005337061d,0x91005137061c,0x95005338061c,0x8e005138061b,0x93005439061b,0x9100543a061a,0x97005e3a071a,0x95005f3b0719,0x8e005d3b0718,0x92005f3c0718,0x8c005d3c0717,0x9100603d0717,0x8a005e3d0716,0x89005f3e0715,0x8600643e0814,0x8b00673f0814,0x8400643f0813,0x7e00613f0812,0x7d0062400811,0x77005f400810,0x70005c40080f,0x73006040090f,0x70006041090e,0x6a005b41090d,0x63005741090c,0x5d005341090b,0x57004e41090a,0x500049410909,0x4b0045410a08,0x440040410a07,0x3d003a410a06,0x370034410a05,0x30002f410a04,0x1e001d400a03,0x150015400a02]
  | 31 => #[0xc000c400a01,0x400b00,0x3f0b00,0x3e0b01,0x3e0b02,0x3d0b03,0x3d0b04,0x3c0b04,0x3b0c06,0x3a0c07,0x3a0c08,0x390c09,0x390c0a,0x380c0a,0x380c0b,0x370c0c,0x360d0d,0x350d0d,0x350d0e,0x340d0f,0x330d10,0x20000320d11,0x2b001e320d12,0x17000c310d12,0x320023310d13,0x210014300d13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15,0x4a00372e0e16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6800502c0f19,0x90006d28101e,0x9b007528101f,0x9f007a28111f,0xa3007f28121f,0x98007728121e,0x92007329121d,0x87006a29121c,0x8c006f2a121c,0x8f00732a131c,0x84006a2a131b,0x7d00652b131a,0x83006a2c131a,0x7700612c1319,0x7d00662d1319,0x71005c2d1318,0x7700622e1318,0x6b00582e1317,0x71005e2f1317,0x6700572f1416,0x6e005d301416,0x610052301415,0x680059311415,0x5b004d311414,0x630054321414,0x560049321413,0x5d0050331413,0x500044331412,0x58004c341412]
  | 32 => #[0x4a0040341411,0x45003c351410,0x40003836140f,0x42003a36150f,0x3e003637150e,0x2c002637150d,0x39003338150d,0x27002238150c,0x35003039150c,0x23001e39150b,0x20001c3a150a,0x3a1509,0x3b1508,0x3c1507,0x3c1506,0x3c1606,0x3d1605,0x3d1604,0x3e1603,0x3e1602,0x3f1601,0x3f1600,0x401600,0xd000d401601,0x180018401602,0x220022401603,0x4f004c401708,0x50004c3f1709,0x5800543f170a,0x61005c3f170b,0x6a00643f170c,0x72006b3f170d,0x6c00653e170d,0x75006e3e180e,0x7e00763e180f,0x8100783d1810,0x8a007f3d1811,0x85007a3c1811,0x8d00823c1812,0x9100843b1813,0x9a008c3b1814,0x9e008f3a1815,0xa700963a1816,0xa30092391816,0xac0099391817,0xa80095381817,0xa90097381917,0xb2009e381918,0xae009a371918,0xb700a2371919,0xb3009e361919,0xbd00a536191a,0xb900a235191a,0xc200a835191b,0xbe00a534191b,0xc400a933191c,0xc000a532191c,0xca00ac32191d,0xc600a931191d,0xcc00ad30191e,0xce00b0301a1e,0xcb00ad2f1a1e,0xc700aa2e1a1e,0xd100b12e1a1f]
  | 33 => #[0xcd00ae2d1a1f,0xca00aa2c1a1f,0xc600a72b1a1f,0xc300a42a1a1f,0xc500a72a1b1f,0xba009f2a1b1e,0xb7009b291b1e,0xac0092291b1d,0xa00089291b1c,0xa5008d2a1b1c,0x9900842a1b1b,0x9e00882b1b1b,0x93007f2b1b1a,0x8700752b1b19,0x8c00792c1b19,0x80006f2c1b18,0x8500742d1b18,0x7b006c2d1c17,0x7400662e1c16,0x67005a2e1c15,0x6d00612f1c15,0x5f00542f1c14,0x66005b301c14,0x58004e301c13,0x510048311c12,0x4a0042321c11,0x3b0031321c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021351c0c,0x2d0021361c0c,0x28001e361c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0xa00073a1c06,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x3f1d00,0x401d00,0x200020411d01,0x270027411d02,0x2e002e411d03,0x370036421d03,0x3e003d421d04,0x450044421d05,0x4b004a431d05,0x520051431d06,0x5e005c441d07,0x650063441d08,0x6c0069441d09,0x70006d451d09,0x770074451d0a,0x7e007a451d0b,0x82007d461d0b,0x890084461d0c,0x90008a461d0d]
  | 34 => #[0xaf00a5471d11,0xd700c6481e16,0xdf00cc481e17,0xe600d2481e18,0xec00d6471e19,0xf300db471e1a,0xfb00e1471e1b,0xf900df461e1b,0xff00e3451e1c,0xbc00a9361e19,0x5f0057361e10,0x25001b391d09,0x1f00173a1d08,0x1800123a1d07,0x11000c3b1d06,0x3d1d03,0xe000e401d01,0x570056441d06,0x690067451d08,0x7b0077461d0a,0x8c0087471d0c,0xa6009e491d0f,0xb000a74a1d10,0xc000b54b1d12,0xc900bc4c1d13,0xd200c44d1d14,0xd200c24d1c14,0xda00ca4e1c15,0xe100cf4e1c16,0xe300d14f1c16,0xea00d64f1c17,0xf100db4f1c18,0xf300dc501c18,0xfa00e1501c19,0x10300e8511c1a,0x10a00ec511c1b,0x11100f1511c1c,0x11300f2521c1c,0x11a00f6521c1d,0x12100fa521c1e,0x12000f8521b1e,0x12700fb521b1f,0x12500fa511b1f,0x12400f9501b1f,0x12200f84f1b1f,0x11900f24e1b1e,0x11700f14d1b1e,0x10e00eb4c1b1d,0x10d00e94c1a1d,0x10b00e74b1a1d,0x10400e34b1a1c,0x10200e14a1a1c,0xfb00dd4a1a1b,0xf900db491a1b,0xf200d6491a1a,0xf000d4481a1a,0xe800cf481a19,0xe600ce471a19,0xdf00c9471a18,0xdd00c7461a18,0xd600c1461a17,0xd400bf451a17,0xcc00ba451a16,0xcb00b8451916]
  | 35 => #[0xc100b0441915,0xba00ab441914,0xb700a8431914,0xb000a2431913,0xa6009a421912,0x9e0094421911,0x97008d421910,0x94008a411910,0x8c008441190f,0x85007d41190e,0x79007340190d,0x71006c40190c,0x69006440190b,0x60005c40180a,0x5900553f180a,0x50004d3f1809,0x4700443f1808,0x3d003b3f1807,0x3300313f1806,0x2800273f1805,0x1a00193f1804,0x3f1803,0x3f1802,0x3f1801,0x401500,0xd000d401501,0x180018401502,0x220022401503,0x2b002b401504,0x530050411508,0x5b0057411509,0x62005d41140a,0x6d006842140b,0x75006e42140c,0x7c007442140d,0x7f007843140d,0x86007e43140e,0x8e008343140f,0x91008644140f,0x98008c441410,0xa10094451411,0xa80099451412,0xa70097451312,0xb0009f461313,0xb700a3461314,0xb900a6471314,0xc000aa471315,0xc900b1481316,0xd200b7491317,0xd800bb491318,0xdb00bc4a1318,0xe100be4b1219,0xe800c24b121a,0xea00c34c121a,0xf000c64c121b,0xf200c74d121b,0xfa00cb4e121c,0x10300cf4f121d,0x10200cb50111d,0x10800cc50111e,0x10a00cd51111e,0x11000cf51111f,0x11200d052111f,0x11100ca53101f]
  | 36 => #[0x11200ca54101f,0x11000c3540f1f,0x10800c2530f1e,0x10200c1530f1d,0xfb00bf520f1c,0xf800b8520e1c,0xf200b7520e1b,0xeb00b5510e1a,0xe300b2500e19,0xdb00af4f0e18,0xd900a94f0d18,0xd300a84f0d17,0xcb00a54e0d16,0xc300a14d0d15,0xbe009f4d0d14,0xbb009d4c0d14,0xb6009b4c0d13,0xae00964b0d12,0xac00924b0c12,0xa4008d4a0c11,0x9b0088490c10,0x960084490c0f,0x930082480c0f,0x8d007e480c0e,0x88007b480c0d,0x840078470c0d,0x7f0074470c0c,0x7b0071460c0c,0x76006c460c0b,0x6f0067460b0a,0x6b0063450b0a,0x65005f450b09,0x5b0056440b08,0x51004c430b07,0x4b0048430b06,0x3f003c420b05,0x390037420b04,0x380037420a04,0x2a0029410a03,0x240024410a02,0x400a00,0x3f0a00,0x3e0a01,0x3e0a02,0x3d0903,0x3d0904,0x3b0909,0x3a080a,0x3a080b,0x1d00143a080c,0x1c001239080d,0x2e002139080e,0x3b002c39080f,0x41002f390710,0x4c0037390711,0x55003d390712,0x5e0043390713,0x660048390714,0x6e004c390715,0x7b00543a0716,0x76004b3a0616,0x7d004e3a0617,0x8400503a0618,0x8900533b0618]
  | 37 => #[0x8f00553b0619,0x9500563b061a,0x93004c3c051a,0x99004d3c051b,0x9d004e3d051b,0xa2004e3d051c,0xa6004f3e051c,0xab004f3e051d,0xaf004f3f051d,0xa600413f041d,0xae004140041e,0xb0004141041e,0xb4004141041f,0xb7004142041f,0xaa003242031f,0xac003743031f,0xae004044031f,0xb0004845031f,0xb2004f46031f,0xa0004f46021f,0xa2005547021f,0xa0005547021e,0xa1005b48021e,0xa3006049021e,0xa1006049021d,0x81006049011d,0x8200654a011d,0x8200654a011c,0x8100654a011b,0x6a006a4b001a,0x6a006a4b0019,0x6a006a4b0018,0x6a006a4b0017,0x6a006a4b0016,0x6500654a0015,0x6500654a0014,0x6500654a0013,0x6500654a0012,0x600060490011,0x600060490010,0x5b005b48000f,0x5b005b48000e,0x5b005b48000d,0x55005547000c,0x55005547000b,0x4f004f46000b,0x4f004f46000a,0x37020a,0x36020b,0x36020c,0x35020c,0x35020d,0x34020e,0x33020f,0x320210,0x310312,0x300313,0x300314,0x2f0314,0x2f0315,0x2e0315,0x2e0316,0x2d0417,0x2d0418]
  | 38 => #[0x2d0419,0x2c0419,0x2c041a,0x1800042c041b,0x3300132c051b,0x43001b2c051c,0x4f00222c051d,0x6700342c061e,0x6d00382d061e,0x76003d2d061f,0x7c00402e061f,0x8a004e2f071f,0x8e005130071f,0x93005431071f,0x97005632071f,0x9e006032081f,0xa3006333081f,0x9b006033081e,0x9f006234081e,0xa3006535081e,0x9c006235081d,0xa0006536081d,0xa6006d36091d,0xaa007037091d,0xa2006d37091c,0xa6007038091c,0x9f006d38091b,0xa3007039091b,0xa100703a091a,0xa500773a0a1a,0xa200773b0a19,0x9b00733b0a18,0x9f00763c0a18,0x9800733c0a17,0x9c00763d0a17,0x9500733d0a16,0x9300733e0a15,0x8f00743e0b14,0x9400783f0b14,0x8d00743f0b13,0x8600703f0b12,0x840070400b11,0x7e006c400b10,0x770067400b0f,0x79006a400c0f,0x760069410c0e,0x6f0064410c0d,0x68005e410c0c,0x610059410c0b,0x5a0054410c0a,0x54004e410c09,0x4d0048410c08,0x460042410c07,0x470043410d07,0x40003d410d06,0x390037410d05,0x320030410d04,0x1f001f400d03,0x160016400d02,0x3f0e00,0x3e0e01,0x3e0e02,0x3d0e03,0x3d0e04]
  | 39 => #[0x3c0e04,0x3c0e05,0x3b0e06,0x3a0e07,0x3a0f08,0x390f09,0x390f0a,0x380f0a,0x380f0b,0x370f0c,0x360f0d,0x350f0d,0x350f0e,0x340f0f,0xf000834100f,0x1b0012331010,0x24001a321011,0x3a002d321012,0x2d0021311012,0x400032311013,0x340027301013,0x460037301014,0x3c002d2f1014,0x4c003c2f1015,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x8000662a121b,0x9c007b28131e,0xa6008328131f,0xaa008728141f,0x9f007f28141e,0x99007b29141d,0x9c007f29151d,0x90007629151c,0x95007a2a151c,0x8a00712a151b,0x83006d2b151a,0x8900722c151a,0x7d00682c1519,0x82006d2d1519,0x7700632d1518,0x7900662d1618,0x7f006c2e1618,0x7300622e1617,0x7900672f1617,0x6d005d2f1616,0x730063301616,0x660058301615,0x6d005e311615,0x600053311614,0x67005a321614,0x5a004e321613,0x620055331613,0x55004a331612,0x5c0051341612,0x4f0045341611,0x4a0041351610,0x4c0043351710,0x46003f36170f]
  | 40 => #[0x41003b37170e,0x31002b37170d,0x3d003738170d,0x2c002738170c,0x39003439170c,0x27002339170b,0x2400203a170a,0x3a1709,0x3b1708,0x3c1707,0x3c1706,0x3c1806,0x3d1805,0x3d1804,0x3e1803,0x3e1802,0x401800,0xe000e401801,0x190018401802,0x230022401803,0x2c002c401804,0x50004e401908,0x51004e3f1909,0x5a00563f190a,0x63005e3f190b,0x6b00663f190c,0x74006d3f190d,0x6e00683e190d,0x76006f3e190e,0x7f00773e190f,0x8200793d1910,0x8b00813d1911,0x87007d3c1a11,0x9000853c1a12,0x9400883b1a13,0x9d008f3b1a14,0xa100923a1a15,0xaa009a3a1a16,0xa60096391a16,0xaf009d391a17,0xab0099381a17,0xb400a0381a18,0xb0009d371a18,0xb900a4371a19,0xb500a0361a19,0xbe00a7361a1a,0xbb00a4351a1a,0xc600ad351b1b,0xc200aa341b1b,0xc800ae331b1c,0xc400ab321b1c,0xce00b2321b1d,0xca00af311b1d,0xd000b3301b1e,0xcd00b02f1b1e,0xc900ac2e1b1e,0xd300b42e1b1f,0xd000b12d1b1f,0xcc00ad2c1b1f,0xc900aa2b1b1f,0xcb00ad2b1c1f,0xc700aa2a1c1f,0xbd00a22a1c1e,0xb9009e291c1e]
  | 41 => #[0xae0095291c1d,0xa3008c291c1c,0xa700902a1c1c,0x9c00872a1c1b,0xa0008b2b1c1b,0x9500812b1c1a,0x8900772b1c19,0x8e007c2c1c19,0x8400742c1d18,0x8900792d1d18,0x7d006e2d1d17,0x7600682e1d16,0x69005d2e1d15,0x6f00632f1d15,0x6100562f1d14,0x68005d301d14,0x5a0050301d13,0x53004a311d12,0x4c0044321d11,0x400033321d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026351d0c,0x330026361d0c,0x2e0022361d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x450044421e05,0x660063441e08,0x6d006a441e09,0x71006e451e09,0x780074451e0a,0x7f007b451e0b,0x82007e461e0b,0x890084461e0c,0x91008b461e0d,0x9b0094471e0e,0xa2009a471e0f,0xa900a0471e10,0xb000a6471e11,0xba00af481e12,0xc100b5481e13,0xc900bb481e14,0xd000c1481e15,0xc700b1371d1a,0xbe00aa371d19,0xba00a7361d19,0xb1009f361d18,0xa70097361d17,0x9e008f361d16,0x940087361d15,0x8a007e361d14,0x800075361d13,0x75006b361d12,0x690061361d11,0x5d0056361d10,0x64005d371d10,0x580051371d0f,0x4b0045371d0e,0x3c0036371d0d,0x460041381d0d]
  | 42 => #[0x360032381d0c,0x2e0022381d0b,0x2a001f391d0a,0xe000e401c01,0x850080471c0b,0x8f0089481c0c,0x95008f481c0d,0x9f0098491c0e,0xa6009e491c0f,0xa800a04a1c0f,0xaf00a64a1c10,0xb800ae4b1c11,0xbf00b34b1c12,0xc200b64c1c12,0xc800bb4c1c13,0xca00bc4d1b13,0xd100c14d1b14,0xd900c84e1b15,0xe000cd4e1b16,0xe200cf4f1b16,0xe900d44f1b17,0xf000d94f1b18,0xf200da501b18,0xf900df501b19,0x10200e5511b1a,0x10900ea511b1b,0x11000ee511b1c,0x11100ef521b1c,0x11800f4521b1d,0x11700f1521a1d,0x11e00f5521a1e,0x12500f8521a1f,0x12300f7511a1f,0x12200f6501a1f,0x12000f250191f,0x11e00f14f191f,0x11600ec4e191e,0x11400eb4d191e,0x10b00e64c191d,0x10900e44b191d,0x10200e04b191c,0x10000df4a191c,0xf900da4a191b,0xf700d849191b,0xf600d649181b,0xef00d149181a,0xed00d048181a,0xe500cb481819,0xe300c9471819,0xdc00c4471818,0xda00c2461818,0xd300bd461817,0xd100bb451817,0xca00b6451816,0xc000ae441815,0xb900a9441814,0xb600a7431814,0xaf00a1431813,0xae009f431713,0xa40097421712,0x9c0091421711,0x95008b421710,0x920088411710,0x8a008141170f]
  | 43 => #[0x83007b41170e,0x78007140170d,0x70006a40170c,0x68006340170b,0x60005b40170a,0x4f004b3f1609,0x4600433f1608,0x3c003a3f1607,0x3200303f1606,0x2700253f1605,0x1900183f1604,0x3f1603,0x3f1602,0x2b002a401304,0x340032401305,0x3c003a401306,0x440041401207,0x51004e411208,0x590055411209,0x60005b41120a,0x6c006642120b,0x73006c42120c,0x7a007242120d,0x7e007543120d,0x84007b43120e,0x8b008043120f,0x8e008344120f,0x940087441110,0x9d008e451111,0xa40093451112,0xad009a461113,0xb4009e461114,0xb600a1471114,0xbd00a5471115,0xbf00a7481115,0xc600ab481116,0xc400a7481016,0xcc00ad491017,0xd500b24a1018,0xdd00b64b1019,0xe600ba4c101a,0xee00be4d101b,0xeb00b84d0f1b,0xed00b94e0f1b,0xf300bb4e0f1c,0xf500bc4f0f1c,0xfb00be4f0f1d,0xfd00be500f1d,0x10300c0500f1e,0x10500c0510f1e,0x10200b9510e1e,0x10400b9520e1e,0x10900ba520e1f,0x10b00ba530e1f,0x10d00ba540e1f,0x10900b1540d1f,0x10b00b2550d1f,0x10400b1540d1e,0x10600b1550d1e,0x10100a7540c1e,0xfb00a7540c1d,0xf600a7540c1c,0xf400a7530c1c,0xef00a7530c1b]
  | 44 => #[0xec009c530b1b,0xe4009c520b1a,0xdf009c520b19,0xdd009c510b19,0xd8009b510b18,0xd6009b500b18,0xd0009a500b17,0xce0091500a17,0xc600904f0a16,0xc1008f4f0a15,0xbf008f4e0a15,0xba008e4e0a14,0xb8008d4d0a14,0xb2008c4d0a13,0xab00894c0a12,0xa300864b0a11,0xa100804b0911,0x99007d4a0910,0x94007b4a090f,0x91007949090f,0x8c007749090e,0x87007549090d,0x83007248090d,0x7e006f48090c,0x7b006c47090c,0x76006947090b,0x6b006046080a,0x620059450809,0x5d0056450808,0x580051440808,0x53004e440807,0x4e004a440806,0x490045430806,0x440041430805,0x370036420804,0x370035420704,0x230023410702,0x400700,0x3f0700,0x3d0603,0x3d0604,0x3c0605,0x3c0606,0x3b0607,0x3b0608,0x3b0609,0x3a0509,0x3a050a,0x3a050b,0x3a050c,0x19000d3a050d,0x39050d,0x15000a39050e,0x28001739050f,0x2c0017390410,0x38001f390411,0x420025390412,0x4b0029390413,0x53002d390414,0x5b0030390415,0x510024390315,0x5f002a3a0316,0x65002b3a0317,0x6b002c3a0318]
  | 45 => #[0x71002e3b0318,0x7c002f3b031a,0x7c00213d021b,0x8000213d021c,0x8400223e021c,0x8800223e021d,0x7100113f011d,0x76001140011e,0x78002041011e,0x79002041011f,0x7b002d42011f,0x2d002d42001f,0x37003743001f,0x40004044001f,0x48004845001f,0x4f004f46001f,0x55005547001f,0x55005547001e,0x5b005b48001e,0x60006049001e,0x60006049001d,0x6500654a001d,0x6500654a001c,0x6500654a001b,0x6a006a4b001b,0x6a006a4b0015,0x6a006a4b0014,0x6500654a0011,0x6f006049010f,0x5b004f460209,0x570048450209,0x530048450208,0x500048450207,0x4b0040440207,0x470040440206,0x3e0037430205,0x3a0037430204,0x2f002d420203,0x200020410301,0x400300,0x3f0300,0x3e0300,0x3e0301,0x3d0302,0x3c0303,0x37050a,0x36050b,0x36050c,0x35050c,0x35050d,0x34050e,0x33050f,0x320510,0x320611,0x310612,0x300613,0x300614,0x2f0614,0x2f0615,0x2e0716,0x21000d2e0717,0x2800112d0718,0x3b001e2d0719,0x4a00282d071a]
  | 46 => #[0x5700302d071b,0x5f003a2d081b,0x5800342c081b,0x64003b2c081c,0x7500472d081d,0x6f00422c081d,0x8500552d091e,0x8a00582e091e,0x93005d2e091f,0x9800602f091f,0x9e00682f0a1f,0xa2006b300a1f,0xa6006e310a1f,0xaa0071320a1f,0xb3007b330b1f,0xab0078330b1e,0xaf007a340b1e,0xb3007d350b1e,0xab007a350b1d,0xaf007c360b1d,0xb30083360c1d,0xb70086370c1d,0xaf0082370c1c,0xb30085380c1c,0xac0081380c1b,0xb00084390c1b,0xac00833a0c1a,0xac00883b0d19,0xa400833b0d18,0xa800873c0d18,0xa100823c0d17,0xa500863d0d17,0x9e00823d0d16,0x9b00813e0d15,0x94007c3e0d14,0x9800803f0d14,0x93007f3f0e13,0x8c007a3f0e12,0x8a0079400e11,0x830074400e10,0x7c006f400e0f,0x79006d410e0e,0x720068410e0d,0x6c0064410f0c,0x65005e410f0b,0x5e0058410f0a,0x560052410f09,0x4f004b410f08,0x480045410f07,0x41003e410f06,0x3a0038410f05,0x330032411004,0x210020401003,0x170017401002,0x3f1000,0x3f1001,0x3e1002,0x3e1102,0x3d1103,0x3d1104,0x3a1108,0x39110a,0x39120a,0x38120b]
  | 47 => #[0x29002236120e,0x2f002635120f,0x35002b341210,0x45003a341211,0x4b003e331212,0x530046321313,0x59004a311314,0x5f004f301315,0x6500532f1316,0x7a00652c1419,0x8000692b141a,0x87006e2a141b,0x9200772a141c,0x8d007229141c,0xa2008328151e,0xad008b28151f,0xb0008f28161f,0xa5008728161e,0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x94007d2b171b,0x8900732b171a,0x8e00782c171a,0x8800732d1719,0x81006f2e1718,0x8400712e1818,0x7d006d2f1817,0x770068301816,0x710063311815,0x6b005f321814,0x66005a331813,0x600056341812,0x5b0051351811,0x4e0045351810,0x56004d361810,0x48004136180f,0x52004b37190f,0x45003e37190e,0x35002f37190d,0x40003a38190d,0x30002b38190c,0x3c003739190c,0x2b002739190b,0x2700243a190a,0x2400213b1909,0x400033b1908,0x3c1907,0x3c1906,0x3d1905,0x3d1904,0x3e1904,0x3e1903,0x3e1902,0x3e1a02,0x3f1a01,0x3f1a00,0x401a00,0xe000e401a01,0x190019401a02,0x230023401a03,0x2d002c401a04,0x62005f401b0a]
  | 48 => #[0x6b0066401b0b,0x73006e401b0c,0x7b0075401b0d,0x7e00773f1b0e,0x86007e3f1b0f,0x8e00853f1b10,0x8900813e1b10,0x9200883e1b11,0x9a008f3e1b12,0x96008b3d1b12,0x9e00923d1b13,0xa700993d1b14,0xab009c3c1b15,0xb300a33c1b16,0xb0009f3b1b16,0xb800a63b1b17,0xb400a33a1b17,0xbd00a93a1b18,0xbb00a8391c18,0xc400af391c19,0xc900b3381c1a,0xc500af371c1a,0xce00b6371c1b,0xcb00b3361c1b,0xd400ba361c1c,0xd100b7351c1c,0xda00be351c1d,0xd600bb341c1d,0xd300b8331c1d,0xdc00bf331c1e,0xd900bc321c1e,0xd600b9311c1e,0xdf00c0311c1f,0xdc00bd301c1f,0xd900ba2f1c1f,0xd700b92e1d1f,0xd400b62d1d1f,0xd100b32c1d1f,0xc600ab2c1d1e,0xc300a82b1d1e,0xb8009f2b1d1d,0xad00972b1d1c,0xa2008d2b1d1b,0x9b00882c1d1a,0x90007e2c1d19,0x460035321e10,0x430032331e0f,0x400030341e0e,0x3c002d351e0d,0x38002a351e0c,0x38002a361e0c,0x340027361e0b,0x2f0024371e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1600113a1e06,0x3e1e00,0x200020411e01,0x8d0088471e0c,0x94008e471e0d,0x9e0097481e0e,0xa5009d481e0f,0xac00a3481e10]
  | 49 => #[0xb500ab491e11,0xbc00b1491e12,0xc400b7491e13,0xcb00bd491e14,0xd400c54a1e15,0xd200c3491e15,0xdb00ca4a1e16,0xe300d04a1e17,0xea00d54a1e18,0xe800d4491e18,0xf000d9491e19,0xf700df491e1a,0xff00e4491e1b,0x10c00e9401d1f,0x10a00e63f1d1f,0xff00df3e1d1e,0xfc00dc3d1d1e,0xf400d63d1d1d,0xf100d43c1d1d,0xee00d13b1d1d,0xe600cb3b1d1c,0xda00c23a1d1b,0xd100bb3a1d1a,0xce00b8391d1a,0xc500b1391d19,0xb900a6381d18,0xaf009f381d17,0xa60097381d16,0x9d008f381d15,0x930087381d14,0x8a007f381d13,0x7f0074381c12,0x74006b381c11,0x690062381c10,0x5e0057381c0f,0x52004c381c0e,0x44003f381c0d,0x4e0048391c0d,0x40003b391c0c,0x30002c391c0b,0x24001a391c0a,0x1f00163a1c09,0x1900123a1c08,0x12000d3b1c07,0xa00073b1c06,0x100013c1c05,0x3d1c03,0x270026411b02,0x370036421b03,0x3d003d421b04,0x4b004a431b05,0x520050431b06,0x570055441b06,0x5e005b441b07,0x690066451b08,0x730070461b09,0x7a0076461b0a,0x7e007a471b0a,0x84007f471b0b,0x8e0088481b0c,0x95008e481b0d,0x980091491b0d,0x9e0097491b0e,0xa8009f4a1b0f]
  | 50 => #[0xb000a64b1a10,0xb700ab4b1a11,0xb900ae4c1a11,0xc000b34c1a12,0xc900ba4d1a13,0xd200c24e1a14,0xd800c74e1a15,0xda00c84f1a15,0xe100cd4f1a16,0xea00d4501a17,0xf100d8501a18,0xf300da511a18,0xf900df511a19,0xfb00e0521a19,0x10100e252191a,0x10900e853191b,0x11000eb53191c,0x11700ef53191d,0x11900f054191d,0x11f00f454191e,0x12600f754191f,0x12000f051181f,0x11500e850171e,0x11400e74f171e,0x10d00e34f171d,0x10b00e24e171d,0x10900e14d171d,0x10200dd4d171c,0x10100dc4c171c,0xfa00d84c171b,0xf800d64b171b,0xf100d24b171a,0xed00cd4a161a,0xe600c94a1619,0xe400c8491619,0xdd00c3491618,0xdb00c1481618,0xd400bd481617,0xd200bb471617,0xcb00b6471616,0xc900b4461616,0xc200af461615,0xb900a7451614,0xb200a2451613,0xae009e441513,0xa70099441512,0x9d0090431511,0x96008b431510,0x8b008242150f,0x84007c42150e,0x7d007542150d,0x79007241150d,0x72006c41150c,0x6a006541150b,0x1800173f1404,0x3f1403,0x430041411306,0x4a0047411207,0x5e0059421209,0x65006042120a,0x70006a43120b,0x77006f43120c,0x81007844120d,0x88007e44120e]
  | 51 => #[0x91008645120f,0x970089451110,0x9a008c461110,0xa00091461111,0xa70096461112,0xa90098471112,0xb0009c471113,0xb900a3481114,0xc200a9491115,0xc800ad491116,0xc800ab4a1016,0xcf00af4a1017,0xd100b04b1017,0xd700b34b1018,0xd900b54c1018,0xdf00b84c1019,0xe100b94d1019,0xe800bc4d101a,0xe900bd4e101a,0xf000bf4e101b,0xef00bb4f0f1b,0xf700bd500f1c,0xff00bf510f1d,0x10600c1520f1e,0x10500ba530e1e,0x10e00bb550e1f,0x10200a8550c1e,0xcc00904f0a17,0xb0008b4c0a13,0xa800884b0a12,0x9e007e4a0911,0x72006646090b,0x67005c45080a,0x3d003a420805,0x3e0603,0x3d0605,0x3c0607,0x3c0608,0x3b0509,0x3b050a,0x3b050b,0x1e00123b050c,0x2c001d3b050d,0x2a001a3a050e,0x3600233a050f,0x3900213a0410,0x4200273a0411,0x5300303b0412,0x5a00333b0413,0x6100363b0414,0x6800383b0415,0x5f002b3b0315,0x65002c3b0316,0x6b002e3c0316,0x71002f3c0317,0x76002f3c0318,0x7b00303d0318,0x8a00313e031a,0x7c00213e021a,0x8000223e021b,0x8400223f021b,0x8800223f021c,0x8c002240021c,0x8f002240021d]
  | 52 => #[0x91002241021d,0x76002041011d,0x78002d42011d,0x79002d42011e,0x7b003743011e,0x7d004044011f,0x7f004845011f,0x5b005b48001f,0x60006049001f,0x6500654a001f,0x6500654a001e,0x6a006a4b001e,0x6a006a4b001d,0x6f006f4c001d,0x6f006f4c001c,0x6f006f4c001b,0x6f006f4c001a,0x7400744d0019,0x6f006f4c0019,0x6f006f4c0018,0x6f006f4c0017,0x6f006f4c0016,0x6f006f4c0015,0x6f006f4c0014,0x6a006a4b0013,0x6a006a4b0012,0x6500654a0010,0x7400654a0110,0x6d006049010e,0x66005b48010c,0x440040440205,0x310613,0x300615,0x1a00092f0716,0x3100192f0717,0x4100242f0718,0x36001b2e0718,0x4600262e0719,0x53002f2e071a,0x5e00362e071b,0x66003f2e081b,0x7100452e081c,0x7a004b2e081d,0x8f005c2f091e,0x94005f30091e,0x9c006330091f,0xa0006631091f,0xae0074330a1f,0xb20076340a1f,0xb60079350a1f,0xba0080350b1f,0xb70080360b1e,0xba0082370b1e,0xb70082380b1d,0xbe008b390c1d,0xbb008a3a0c1c,0xb7008a3b0c1b,0xbb008c3c0c1b,0xb400893c0c1a,0xb7008c3d0c1a,0xb3008e3d0d19,0xb0008d3e0d18,0xa900893e0d17,0xad008c3f0d17]
  | 53 => #[0xa600893f0d16,0xa30088400d15,0x9d0084400d14,0x9b0086410e13,0x940081410e12,0x8d007c410e11,0x860077410e10,0x830075420e0f,0x7c0070420e0e,0x75006b420e0d,0x700068420f0c,0x690062420f0b,0x62005c420f0a,0x5b0056420f09,0x550051420f08,0x4e004b420f07,0x3e1001,0x3c1104,0x3b1106,0x391109,0x38120a,0x37120c,0x36120d,0x13000d35120e,0x1d001634120f,0x26001d331210,0x3b0030331211,0x410035321212,0x4a003e311313,0x510043301314,0x5700482f1315,0x5d004d2e1316,0x6400522d1317,0x6a00562c1318,0xaa008b29161e,0xa6008a2a171d,0x9f00862b171c,0x9900812c171b,0x93007d2d171a,0x8d00782e1719,0x8700742f1718,0x8900762f1818,0x8e007b301818,0x830072301817,0x880077311817,0x7d006d311816,0x770069321815,0x720065331814,0x6c0060341813,0x67005c351812,0x620058361811,0x5d0055371810,0x51004937180f,0x5a005338190f,0x4e004738190e,0x4a004439190d,0x4600413a190c,0x3800343a190b,0x3500323b190a,0x2300213c1908,0x900083d1906,0x3f1a02,0x5b00583f1b0a,0x6400603f1b0b]
  | 54 => #[0x6d00683f1b0c,0x75006f3f1b0d,0x70006a3e1b0d,0x7800723e1b0e,0x8100793e1b0f,0x84007c3d1b10,0x8d00833d1b11,0x88007f3c1b11,0x9100863c1b12,0x9500893b1b13,0x9e00913b1b14,0xa300943a1b15,0xac009b3a1b16,0xa80098391b16,0xb0009f391b17,0xad009b381b17,0xb600a2381b18,0xb300a1371c18,0xbc00a8371c19,0xc200ac361c1a,0xbe00a9351c1a,0xc700b0351c1b,0xc400ac341c1b,0xca00b0331c1c,0xd000b4321c1d,0xcc00b1311c1d,0xd200b5301c1e,0xcf00b22f1c1e,0xd500b72e1c1f,0xd200b32d1c1f,0xce00b02c1c1f,0xcd00b02b1d1f,0xc900ad2a1d1f,0xbf00a42a1d1e,0xb4009c2a1d1d,0xa900932a1d1c,0x9e00892a1d1b,0x9700842b1d1a,0x8b007a2b1d19,0x2f002e411e03,0xb300a9481e11,0xee00d7481e19,0x10700e43e1d1f,0x10400e23d1d1f,0x10200df3c1d1f,0xf900da3c1d1e,0xf600d73b1d1e,0xf400d43a1d1e,0xeb00ce3a1d1d,0xe800cc391d1d,0xdf00c5391d1c,0xdc00c2381d1c,0xd300bc381d1b,0xd000b8371d1b,0x730069361c12,0x68005f361c11,0x63005b371c10,0x570050371c0f,0x490043371c0e,0x3a0035371c0d,0x350030381c0c,0x28001e381c0b,0x1f0016391c09,0x12000d3a1c07]
  | 55 => #[0x440043431b04,0x620060451b07,0xa1009a4a1b0e,0xaa00a24b1b0f,0xc200b54d1a12,0x10700e652191b,0x10e00ea52191c,0x11e00f353191e,0x12300f552191f,0x11e00ef50181f,0x11d00ee4f181f,0x11600ea4f181e,0x11200e64e171e,0x11000e44d171e,0x10800df4c171d,0xff00da4b171c,0xfd00d94a171c,0xf600d54a171b,0xf400d349171b,0xed00cf49171a,0xeb00cc49161a,0xe900ca48161a,0xe200c6481619,0xe000c4471619,0xd900bf471618,0xd700be461618,0xd000b9461617,0xc700b2451616,0xbd00ab441615,0xb600a5441614,0xb400a3431614,0xac009d431613,0xab009b431513,0xa10093421512,0x9a008e421511,0x930088421510,0x900085411510,0x88007f41150f,0x81007841150e,0x4400413f1408,0x3b00383f1407,0x31002f3f1406,0x2600243f1405]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3563 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3552 : ∀ i : Fin 11, validPacked (3552+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3563) : validPacked i := by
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
  have hh := validCert_3552 ⟨i-3552,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,36,656,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x16001600150015001400130013001200110010000f000e000d000d000c000b,0x1f001f001f001e001e001d001d001d001c001c001b001b001a001900180017,0x28002800270027002700260025002500240024002300220022002100200020,0x2c002c002c002c002c002c002c002c002c002b002b002a002a002a00290029,0x330033003200320031003100310031003000300030002e002f002e002d002c,0x3d003c003b003b003a003a0039003800370037003600350035003500340034,0x4b004a004900480047004600450044004300430042004200410040003f003e,0x580057005700560055005500540053005200510050004f004e004d004d004c,0x630062006200610060005f005e005d005d005c005b005b005a005a00590059,0x6f006e006e006d006d006c006b006b006a0069006800670067006600650064,0x7900780078007700760075007500750074007400730073007200710070006f,0x820082008200810081008000800080007f007e007e007d007c007c007b007a,0x8a008a00890089008900880088008700870087008600850085008400830083,0x920092009100900090008f008e008e008d008d008d008c008b008b008b008a,0x99009900980098009700970096009600960095009500940094009300920092,0xa400a300a300a200a100a100a0009f009e009e009d009d009c009c009b009a,0xb000b000af00ae00ae00ad00ac00ab00aa00a900a800a700a600a600a500a5,0xbb00bb00ba00ba00b900b800b700b700b600b500b400b400b300b300b200b1,0xc700c600c500c500c400c400c300c200c100c000bf00bf00be00be00bd00bc,0xd000cf00cf00ce00ce00cd00cd00cc00cc00cb00ca00c900c900c800c800c7,0xd800d600d600d700d600d500d500d500d500d400d300d200d100d100d000d0,0xdd00dc00dc00dc00db00db00db00db00da00da00da00d900d800d800d800d8,0xe400e400e400e300e200e100e100e100e000df00df00de00de00dd00dd00dd,0xef00ee00ed00ec00eb00eb00ea00ea00ea00e900e900e800e700e700e600e5,0xf900f900f800f800f700f700f600f500f400f300f200f100f100f000f000ef,0x105010401030103010201020101010000ff00ff00fe00fd00fc00fb00fb00fa,0x10f010e010e010d010c010c010b010a010a010a010901080108010701060106,0x11b011a01190118011801170117011601150115011401130112011101100110,0x1250124012401230123012201220121012101200120011f011f011e011d011c,0x12d012c012c012b012a012a0129012901290128012801270126012601250125,0x1300130013001300130012f012f012f012f012e012e012e012e012e012e012d,0x133013201320132013201320132013101310131013101300130013001300130,0x13d013d013c013b013a013a0139013801380137013601360135013401340133,0x1460145014401430143014201420141014101400140013f013f013e013e013d,0x15301530152015101510150014f014f014e014d014c014b014a014901480147,0x15e015d015c015b015b015a01590159015901580157015701560155005e0154,0x16901680168016701660166016501650164016301620162016101610160015f,0x1750174017301720172017101710170016f016e016d016d016c016b016a016a,0x180017f017f017e017d017c017c017b017a017a017901790178017701760175,0x189018901890188018801870186018501850184018401830182018201810181,0x18e018e018e018d018d018c018c018c018b018b018b018b018a018a018a0189,0x1940194019301920191019101910190019001900190018f018f018f018f018e,0x19f019e019e019d019d019c019b019a01990198019801970197019601950194,0x1aa01a901a801a801a701a701a601a501a401a301a201a201a101a101a0019f,0x1b601b501b401b401b301b301b201b101b001af01ae01ad01ac01ac01ab01ab,0x1c001c001bf01bf01be01bd01bd01bc01bb01bb01ba01b901b901b801b701b7,0x1cb01ca01c901c901c801c801c701c701c601c601c501c501c401c301c201c1,0x1d301d301d201d201d201d101d101d001d001d001cf01ce01cd01cd01cc01cc,0x1db01db01db01da01d901d901d801d801d801d701d601d601d601d501d401d3,0x1e101e101e001e001e001df01df01de01de01de01dd01dd01dd01dc01dc01dc,0x1e901e801e701e701e701e601e601e601e501e401e401e401e301e201e201e1,0x1f201f101f001ef01ee01ee01ed01ed01ec01ec01ec01eb01eb01ea01ea01ea,0x1fc01fc01fb01fa01fa01f901f801f701f601f601f501f401f401f301f301f2,0x2060206020502050204020402030202020202010200020001ff01fe01fe01fd,0x213021202110210020f020f020e020d020c020b020a020a0209020802080207,0x21e021e021d021d021c021c021b021a02190218021802170216021502140214,0x22802280227022702270226022502250224022302220222022102210220021f,0x22d022d022c022c022c022c022c022c022b022b022a022a0229022902290229,0x23102300230022f022f022f022f022f022e022e022e022e022e022e022e022d,0x23a023902390238023702370236023502350234023302330233023202320232,0x245024402430243024202410240023f023e023e01cf01d0023d023c023c023b,0x2510250024f024f024e024d024c024b024b024a024a02490248024802470246,0x25c025c025b025a0259025802570256025602550254025402530252]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,36,672,32⟩
def refs1 : Array ℕ := #[0x26802670266026602650264026402630262026202610260025f025f025e025d,0x273027302720272027102700270026f026e026d026c026b026a026a02690268,0x27c027c027c027b027b027a027a027a02790279027802780277027602750274,0x286028602850285028502840283028302820282028102800280027f027e027d,0x28b028a028a028a028a028a028a028a028a0289028902890289028902880287,0x292029202910290028f028f028f028f028d028d028d028d028e028d028c028b,0x29d029c029b029b029a02990298029702960296029502940294029402930293,0x2aa02a902a802a702a602a502a402a302a202a202a102a102a002a0029f029e,0x2b702b602b602b502b402b402b302b202b102b002af02ae02ad02ac02ac02ab,0x2c202c102c102c002bf02bf02be02bd02bd02bc02bb02bb02ba02ba02b902b8,0x2cf02ce02ce02cd02cd02cc02cb02ca02c902c802c702c602c602c502c402c3,0x2d802d802d802d702d602d502d502d502d402d402d302d202d102d102d002cf,0x2e102e102e102e002e002df02df02df02de02dd02dd02dc02db02db02da02d9,0x2e902e902e802e802e802e702e702e602e602e502e402e402e402e302e202e2,0x2f102f102f002ef02ef02ee02ed02ed02ec02ec02ec02eb02ea02ea02ea02e9,0x2f802f802f702f702f602f602f502f502f502f402f402f302f302f202f102f1,0x3040303030303020301030002ff02fe02fd02fd02fc02fc02fb02fb02fa02f9,0x3100310030f030e030e030d030c030b030a0309030803070306030603050305,0x31b031b031a031a031903180317031703160315031403140313031303120311,0x3280327032603260325032503240323032203210320031f031e031e031d031c,0x33103300330032f032f032e032e032d032d032c032b032a032a032903290328,0xd800d600d600d700d600d500d500d500d500d400d300d30332033203310331,0x335033403340334033300db00db00db00da00da00da00d900d800d800d800d8,0x33d033c033c033b033a03390339033903380337033703360336033503350335,0x3490348034703460345034403430343034303420342034103400340033f033e,0x35303520351035103500350034f034f034e034d034c034b034b034a034a0349,0x35e035d035c035c035b035b035a035903580358035703570356035503550354,0x3680367036703660365036503640363036303630362036103610360035f035f,0x374037303720371037103700370036f036e036e036d036c036b036a03690369,0x37e037d037d037c037c037b037b037a037a0379037903780378037703760375,0x38503850385038403830382038103810381038003800380037f037f037e037e,0x131013101310131013101310131013101310386038603860386038603860385,0x389038803880388038803880388038703870387038703870387013101310131,0x3920392039103910390038f038e038d038d038c038b038b038a038903890389,0x39b039a03990398039803970397039603960395039503940394039303930392,0x3a803a803a703a603a603a503a403a403a303a203a103a0039f039e039d039c,0x15e015e03b203b103b103b003af03af03af03ae03ad03ad03ac03ab03aa03a9,0x3bb0168016803ba03b903b903b803b803b703b603b503b503b403b403b3015f,0x3c4017401730172017203c303c303c203c103c003bf03bf03be03bd03bc03bc,0x3cc017f017f017e017d03cb03cb03ca03c903c903c803c803c703c603c503c4,0x1890189018901880188018803d203d103d103d003d003cf03ce03ce03cd03cd,0x18e018e018e018d018d03d503d503d503d403d403d403d403d303d303d30189,0x19401940193019303d703d703d703d603d603d603d6018f018f018f018f018e,0x3dc03db03db03da03da03d903d8019a01990198019801970197019601950194,0x1aa01a901a801a801a701a701a601a501a401a301a201a201a101a101a003dc,0x1b601b501b401b401b301b301b201b101b001b003df03de03dd01ac01ab01ab,0x1c001c001bf01bf01be01bd01bd01bc01bb01bb01ba01b901b901b801b701b7,0x1cb01ca01c901c901c801c801c701c701c601c601c501c501c401c301c201c1,0x1d301d301d201d201d201d101d101d001d001d001cf01ce01cd01cd01cc01cc,0x3e603e603e603e503e403e403e303e303e303e203e103e103e103e001d301d3,0x1e101e101e001e001e001df01df01de01de01de01dd01dd01dd01dc01dc03e7,0x1e901e801e701e701e701e601e601e601e501e401e401e401e301e201e201e1,0x3e903e801ef01ef01ee01ee01ed01ed01ec01ec01ec01eb01eb01ea01ea01ea,0x3f303f303f203f103f103f003ef03ee03ed03ed03ec03eb03eb03ea03ea03e9,0x3fd03fd03fc03fc03fb03fb03fa03f903f903f803f703f703f603f503f503f4,0x40a04090408040704060406040504040403040204010401040003ff03ff03fe,0x41504150414041404130413041204110410040f040f040e040d040c040b040b,0x41f041f041e041e041e041d041c041c041b041a041904190418041804170416,0x425042404230423042304230423042304220422042104210420042004200420,0x428042804280427042704270427042704260426042604260426042604260425,0x43104300430042f042e042e042d042c042c042b042a042a042a042904290429,0x43d043d043c043c043b043a0439043804370437043604350434043304330432,0xb0447044604460445000e04440443044304420442044104400440043f043e,0x25d025d045104510450044f044e044e044d044c044c044b044a044a04490448]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨36,37,656,16⟩
def refs2 : Array ℕ := #[0x455045400090009045304520452000600050005000400030002000200010000,0x4600460045f045e045d045c045b045a001204590458000f0457045704560455,0x46d046d046c046b046a04690469046804670466046504640463046204610461,0x47304730473002800280028047204720472002504710470046f046e046e0021,0x2d002d002d002d002d002d002d002d002d002c002c0474047404740474002a,0x330033003200320031003100310031047504750475002f002f002f002d002d,0x3d003d003b003b0476003a0039003900370037003700350035003500340034,0x4b004b004900490047004600460044047a00430479004204780477003f003f,0x5800570057005600550055047d00530053005100500050004e047c004d047b,0x480047f047f006100600154005e005d047e005c005b005b005a005a00590059,0x48a048904890488048804870486048604850484048304820482048100640064,0x49504940494049304920491049104910490048f048e048e048d048c048b048a,0x4a0049f049f049e049d049c049c049b049a049a049904980498049704960496,0x4a404a404a404a304a304a3008a008a008a0089008904a204a104a104a004a0,0x4ad04ad04ac04ab04ab04aa04a904a904a904a804a804a804a704a604a604a5,0x4b404b404b304b304b204b204b004b104b004af04af04ae04ae04ae04ad04ad,0xa404bb04bb00a204ba04ba009f009f04b904b904b804b804b704b704b604b5,0xb000b000af00ae04bd00ad00ac00ab00aa00a800a800a700a600a604bc04bc,0xbb00bb00ba00ba00b900b800b700b700b600b500b400b400b300b300b200b1,0xc700c600c500c500c400c400c300c200c100c000bf00bf00be00be00bd00bc,0x4c404c304c204c104c104c004c000cc04bf00ca00ca00c904be00c800c800c7,0x4ca04c904c904c904c904c804c804c804c804c704c704c604c504c504c404c4,0xdf00df00de00de00de00dd00dd00dd00dc00dc00dc04cb04ca04ca04ca04ca,0x4d204d104d104d104d004cf04ce04ce04ce04cd04cd04cd04cc04cc04cc00df,0x4dc04db04da04da04d904d904d804d704d704d604d504d404d304d304d304d2,0x4e504e504e404e404e304e304e204e104e004df04df04de04de04dd04dd04dc,0x10501040103010304ee04ee04ed04ec04eb04eb04ea04e904e804e704e704e6,0x10f04f1010e010d010c010c04f0010a010a010a010901080108010704ef04ef,0x4f904f804f704f604f604f504f5011604f4011504f301130113011104f204f2,0x125050101240500050004ff04ff04fe04fe04fd04fd04fc04fc04fb04fa011d,0x12d012c012c012b012a012a0129012901290128012801270126012605020502,0x1300130013001300130012f012f012f012f012e012e012e012e012e012e012d,0x133050301320132013201320132013101310131013101300130013001300130,0x50a050a05090508050705070507050605060138050505050136050405040133,0x51401460513051205120511051105100510050f050f050e050e050d050c050b,0x51c051c0152051b051b0150051a051a05190518014d0517014b051605150148,0x15e015d015c015b015b015a0159015901590158051d01570156015501550154,0x52405230522052105200520051f051f051e016301620162016101610160015f,0x52f052e052d052c052c052b052b052a05290529052805270526052605250525,0x53a053905390539053805370536053505340534053305330532053105300530,0x18b018b018b018b018a053e053e053d053d053d053c053c053b053b053a053a,0x541054105410541054105400540053f053f053f053f053f018c018c018c018c,0x194054705460545019105440544054305430543054305420542054205420541,0x19f019e019e019d019d019c019b019a01990198019801970197019601950194,0x1aa01a901a801a801a701a701a601a501a401a301a201a201a101a101a0019f,0x1b601b501b401b401b301b301b201b101b001af01ae01ad01ac01ac01ab01ab,0x54c054c01bf01bf054b01bd01bd054a01bb01bb054901b901b901b801b70548,0x5530553055205520551055105500550054f054f054e054e054d01c201c201c1,0x55a055a05590558055805570557055605550555023e023e023f023f05540554,0x1de01de01dd01dd055f055f055f055f055e055e055d055c055c055c055b055a,0x56405630562056205610561056005600560056001e001e001df01df01df01de,0x56c056c056b056a056a05690569056805670567056705660566056505640564,0x5750574057305720571057105700570056f056f056f056e056e056d056d056d,0x57d057d01fb057c057c057b01f7057a05790579057805770577057605760575,0x2060206020502050204020402030202058002010200057f01ff057e057e01fd,0x213021202110210020f020f0582020d020d020b0581020a0209020802080207,0x21e021e021d021d0586021c021b021a02190585021805840216058302140214,0x58705870227022702270225022502250224022302220222022102210220021f,0x22f022f058905890589058905890589022a022a022a022a0229022905880588,0x58c058b058a058a058a058a0230023002300230022f022f022f022f022f022f,0x1d205920592059105900590058f058f058f0236058e058e058d058d058d0233,0x59a059905980598059705970596059605950594059405560555059301d101d1,0x25205a405a305a305a205a205a105a005a0059f059e059d059c059c059b059b,0x25c025c025b025a0259025805aa05a905a905a805a705a705a605a5]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨36,37,672,32⟩
def refs3 : Array ℕ := #[0x5ae05ad0266026605ac05ab05ab02630262026202610260025f025f025e025d,0x5b905b905b805b705b605b505b405b3026f05b205b1026c05b005b005af05ae,0x5c605c605c505c405c305c205c205c105c005bf05be05bd05bc05bc05bb05ba,0x5cb05cb05cb02860286028605ca05ca05ca028305c905c9028105c805c805c7,0x28c05cd05cd05cd05cd05cd05cd05cd05cd028a028a028a028a028a028a05cc,0x292029202910290028f028f028f028f028e028e028e028e028e028e028c028c,0x29d029d029b029b05ce02990298029802960296029602940294029402930293,0x2aa02aa02a802a802a602a502a502a305d102a205d002a105cf05cf029f029f,0x2b702b602b602b502b402b405d502b202b202b002af05d402ad05d302ac05d2,0x5d905d805d802c002bf05d702be02bd05d602bc02bb02bb02ba02ba02b902b8,0x5e305e205e205e105e105e005df05de05dd05dd05dc05db05db05da02c302c3,0x5ed05ed05ed05ec05eb05ea05ea05ea05e905e805e705e605e505e505e405e3,0x5f905f805f805f705f605f505f505f405f305f305f205f105f105f005ef05ee,0x5fd05fd05fd05fc05fc05fc02e902e902e905fb05fb05fb05fa05fa05f905f9,0x60606060605060406040603060206020602060106010601060005ff05ff05fe,0x60d060d060c060c060b060b0609060a06090608060806070607060706060606,0x3040615061503020614061302fe02fe061206120611061106100610060f060e,0x3100310030f030e0617030d030c030b030a0308030803070306030606160616,0x31b031b031a031a031903180317031703160315031403140313031303120311,0x3280327032603260325032503240323032203210320031f031e031e031d031c,0x61e061d061c061b061b061a061a032d0619032b032b032a0618032903290328,0x4ca04c904c904c904c904c804c804c804c804c704c704c7061f061f061e061e,0x620062003360336033600dd00dd00dd00dc00dc00dc04cb04ca04ca04ca04ca,0x627062606260626062506250624062406240623062306220621062106210620,0x6310630062f062f062e062d062c062b062b062a062906290628062806280627,0x63a063906380638063706370636063606350634063406330633063206320631,0x35e035d035c035c0642064206410640063f063f063e063e063d063c063c063b,0x368064503670366036503650644036303630363036203610361036006430643,0x64c0374064b064a064a06490649036f0648036e0647036c036c036a06460646,0x37e0654037d06530653065206520651065106500650064f064f064e064d0376,0x38503850385038403830382038103810381038003800380037f037f06550655,0x131013101310131013101310131013101310386038603860386038603860385,0x389065603880388038803880388038703870387038703870387013101310131,0x65d065d065c065c065b065a065a06590659038d06580658038b065706570389,0x667039b066606650665066406640663066306620662066106610660065f065e,0x66f066f03a7066e066e03a5066d066d066c066b03a2066a03a006690668039d,0x15e015e03b203b103b103b003af03af03af03ae067003ad03ac03ab03ab03a9,0x6750523052206740673067306720672067103b603b503b503b403b403b3015f,0x67d052e052d052c052c067c067c067b067a067a067906780677067706760676,0x685053905390539053805380684068306820682068106810680067f067e067e,0x18b018b018b018b018a018a018a068806880688068706870686068606850685,0x5410541054105410541068a068a0689068906890689068903d503d503d5018c,0x19405470546054603d7068c068c068b068b068b068b05420542054205420541,0x3dc03db03db03da03da03d903d8019a01990198019801970197019601950194,0x1aa01a901a801a801a701a701a601a501a401a301a201a201a101a101a003dc,0x1b601b501b401b401b301b301b201b101b001b003df03de03dd01ac01ab01ab,0x54c054c01bf01bf054b01bd01bd054a01bb01bb054901b901b901b801b70548,0x5530553055205520551055105500550054f054f054e054e054d01c201c201c1,0x55a055a05590558055805570557055605550555023e023e023f023f05540554,0x6920692069106910690069006900690068f068f068e068d068d068d055a055a,0x56405630562056205610561056005600560056001e001e001df01df01df0692,0x56c056c056b056a056a05690569056805670567056705660566056505640564,0x6940693057205720571057105700570056f056f056f056e056e056d056d056d,0x69c069c03f2069b069b069a03ee069906980698069706960696069506950694,0x3fd03fd03fc03fc03fb03fb03fa03f9069f03f803f7069e03f6069d069d03f4,0x40a0409040804070406040606a104040404040206a00401040003ff03ff03fe,0x41504150414041406a4041304120411041006a3040f06a2040d040d040b040b,0x6a506a5041e041e041e041c041c041c041b041a041904190418041804170416,0x42706a806a706a706a706a706a706a704210421042104210420042006a606a6,0x6aa06aa06a906a906a906a90428042804280428042704270427042704270427,0x6b106b006b006af06ae06ae06ad06ad06ad042d06ac06ac06ab06ab06ab042a,0x6bc06bb06ba06ba06b906b906b806b806b706b606b606b506b406b306b206b2,0x44806c606c506c506c406c406c306c206c206c106c006bf06be06be06bd06bd,0x25d025d045104510450044f044e044e06cc06cb06cb06ca06c906c906c806c7]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,73,704,32⟩
def refs4 : Array ℕ := #[0x6d806d706d606d606d506d406d406d306d206d206d106d006cf06cf06ce06cd,0x6e306e306e206e206e106e006e006df06de06dd06dc06db06da06da06d906d8,0x6ee06ed06ec06eb06eb06ea06ea06e906e806e806e706e706e606e606e506e4,0x6f506f506f506f406f406f406f306f206f206f206f106f106f106f006f006ef,0x6fa06f906f906f906f906f806f806f806f806f806f806f706f706f706f706f6,0x6fe06fe06fe06fe06fd06fd06fd06fc06fb06fb06fb06fb06fb06fb06fa06f9,0x705070507040704070307030702070207010701070107000700070006ff06ff,0x71207110710070f070e070d070c070b070a070a070907090708070807070706,0x71e071d071d071c071b071b071a071907190718071707170716071507140713,0x7290728072807270726072607250724072407230722072107200720071f071f,0x7340733073307320732073107300730072f072f072e072d072d072c072b072a,0x73d073d073d073c073b073a073a073a07390738073707370736073607350734,0x7470747074707460746074507440744074307420742074107400740073f073e,0x74f074f074e074e074e074d074d074c074c074b074a074a074a074907480748,0x75807580757075607560755075407530753075307530752075107510750074f,0x75e075e075d075d075c075c075b075b075b075a075a07590759075907580758,0x76907680768076707660765076407640763076307620762076107610760075f,0x77507750774077307730772077107710770076f076e076d076c076b076a076a,0x7800780077f077f077e077d077c077c077b077a077907790778077807770776,0x328032703260326032503250324032303220321032003200783078307820781,0xd000cf00cf07850785032e032e0784032d032c032b032a032a032903290328,0x78c078b078b078b078b078a078a078a078a0789078907880787078707860786,0x792079207920791079107900790078f078f078f078e078d078d078d078d078d,0x79c079b079b079a079907980798079807970796079507940794079307930793,0x7a807a707a607a507a407a407a307a207a207a107a107a0079f079f079e079d,0x7b207b107b007b007af07af07ae07ae07ad07ac07ab07aa07aa07a907a907a8,0x7bd07bc07bb07bb07ba07ba07b907b807b707b707b607b607b507b407b407b3,0x72607c707c607c507c407c407c307c207c207c207c107c007c007bf07be07be,0x7d307d307d207d107d007cf07cf07ce07cd07cc07cb07ca07ca07c907c807c8,0x7e007df07de07dd07dd07dc07dc07db07da07d907d807d707d607d507d407d4,0x3890134013401350136013601370137013701390139013907e307e207e107e1,0x7e607e607e607e607e607e507e507e507e507e407e407e407e407e407e40389,0x7e907e807e807e807e807e807e807e707e707e607e607e607e607e607e607e6,0x7f207f207f107f007ef07ee07ee07ed07ed07ed07ec07eb07ea07e907e907e9,0x8010801080007ff07fe07fd07fc07fb07fa07f907f807f707f607f507f407f3,0x80f080e080d080c080c080b080a080a08090808080708060805080408030802,0x6d1081908180817081708160815081508150814081308130812081108110810,0x8210820081f081e081d081d081c081c081b081a06d506d506d406d406d306d2,0x82c082b082a0829082908280828082708260826082508240823082308220822,0x839083808370837083608360835083408330833083208310830082f082e082d,0x841084008400840083f083f083f083e083d083d083c083b083a083a083a0839,0x846084608460846084508440844084308430843084208420842084208410841,0x84e084d084c084c084b084a084a084908490848084808470847084708470846,0x8590858085808570857085608550854085308520852085108510850084f084e,0x864086308620862086108610860085f085e085d085c085c085b085b085a0859,0x870086f086e086e086d086d086c086b086a086a086908680867086708660865,0x87e087e087d087c087b087a0879087808770877087608750874087308720871,0x553055305520552055105510550055008800880054e054e054d01c201c2087f,0x55b055b08870887088608850885088408840884088308830882088208810554,0x1de01de01dd01dd055f055f055f055f055e055e055d055c055c055c0888055b,0x56405630562056205610561056005600560056001e001e001df01df01df01de,0x56c056c056b056a056a05690569056905670567056705660566056505640564,0x6940693057205720571057105700570056f056f056f056e056e0889056d056d,0x88b069c03f2069b069b069a03ee06990698069806970696088a069506950694,0x86e086e086d086d086b086b086a088f0869086808670867088e088d088d088c,0x40a08930893087a089208920877089108760875087308730872087008700890,0x89a08990414089804130897041104110896040f0895040e040c040c040b0894,0x8a308a308a208a208a208a108a108a108a0089f089e089e089d089c089b089b,0x8a908a908a808a708a708a708a708a708a608a608a608a608a508a508a508a4,0x8ac08ac08ac08ac08ab08ab08ab08ab08aa08aa08aa08aa08aa08aa08a908a9,0x8b508b508b408b308b208b208b108b008b008af08ae08ae08ae08ad08ad08ad,0x8c208c108c008c008bf08be08bd08bc08bb08bb08ba08b908b808b708b708b6,0x8cd08cc08cb08cb08ca08ca08c908c808c808c708c608c508c408c408c308c3,0x6cd06cd08d708d708d608d508d408d408d308d208d208d108d008d008cf08ce]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨0,73,736,32⟩
def refs5 : Array ℕ := #[0x8df08de08dd08dd03b503b403b403b308dc08dc08db08da08d908d908d80815,0x8eb08eb08ea08e908e808e708e708e608e508e408e308e208e108e108e008df,0x8f508f508f408f308f308f208f208f108f008f008ef08ef08ee08ee08ed08ec,0x8fc08fc08fc08fb08fb08fb08fa08f908f908f908f808f808f808f708f708f6,0x90008ff08ff08ff08ff08ff08ff08ff08ff08ff08ff08fe08fe08fe08fe08fd,0x9050905090509040903090309030903090209020902090209020902090108ff,0x90d090d090c090c090b090b090a090909080908090809070907090709060906,0x91b091a091909180917091609150914091309130912091109100910090f090e,0x7c009270927092609250924092309220922092109200920091f091e091d091c,0x36b036a036a036903680368092d092c092c092b092a092a0929092909280928,0x937093609360935093509340933093309320932093109300930092f0114092e,0x94009400940093f093e093d093d093d093c093b093a093a0939093909380937,0x94a094a094a0949094909480947094709460945094509440943094309420941,0x952095209510951095109500950094f094f094f094e094d094d094c094b094b,0x95b095b095a0959095909580957095609560956095609550954095409530952,0x961096109600960095f095f095e095e095e095d095d095c095c095c095b095b,0x96a096909690968096709670966096609650965096409640963096309620962,0x77507750774077307730772077107710770076f076e096e096d096c096b096b,0x31b031b031a031a0319077d077c077c077b077a077907790778077807770776,0xc7097609750975097409740973097209710970096f031f031e031e031d031c,0x980097f097f097e097e097d097d097c097b097a0979097809780977097700c7,0x987098609860986098609850985098509850984098409830982098209810981,0x98c098c098c098b098b098b098b098a098a098a098909880988098809880988,0x996099509950994099309920992099209910990098f098e098e098d098d098d,0x9a209a109a0099f099e099e099d099c099c099b099b099a0999099909980997,0x9ac09ab09aa09aa09a909a909a809a809a709a609a509a409a409a309a309a2,0x9b809b709b609b609b509b409b309b209b109b109b009b009af09ae09ae09ad,0x9c109c009bf09be09bd09bd09bc09bb09bb0720071f071e071e09ba09b909b9,0x9ce09cd09cc09cb09ca09c909c909c809c709c609c509c409c409c309c209c2,0x9db09da09d909d809d809d709d709d609d509d409d309d209d109d009cf09cf,0x7e907e907e907ea07eb07eb09df09df09df09de09de09de09dd09dd09dc09dc,0x9e109e109e109e109e109e109e109e109e109e009e007e807e807e807e807e9,0x9e409e309e309e309e309e309e309e209e209e209e209e209e209e109e109e1,0x9ee09ed09ec09eb09ea09e909e909e809e809e809e709e709e609e509e509e4,0x9fe09fd09fc09fb09fa09f909f809f709f609f509f409f309f209f109f009ef,0xa0b0a0a0a090a080a080a070a060a060a050a040a030a020a010a0009ff09ff,0xa130a130a120a110a110a1006cd06cd06cd08d70a0f0a0f0a0e0a0d0a0d0a0c,0xa1c0a1b0a1a0a190a180a180a170a170a160a15026502650264026402630a14,0xa270a260a250a240a240a230a230a220a210a210a200a1f0a1e0a1e0a1d0a1d,0xa330a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2a0a290a280a28,0xa3a0a390a390a390a380a380a380a370a360a360a350a350a340a340a340a33,0xa3f0a3f0a3f0a3f0a3e0a3d0a3d0a3d0a3d0a3d0a3c0a3c0a3c0a3b0a3a0a3a,0xa470a460a450a450a440a430a430a420a420a410a410a400a400a400a400a3f,0xa520a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4a0a4a0a490a480a47,0xa5d0a5c0a5b0a5b0a5a0a5a0a590a580a570a560a550a550a540a540a530a52,0x870086f086e086e086d086d086c086b086a086a086908680867086708660866,0xa650a650a640a630a620a610a600a5f04050405040304020a5e040104000871,0xa6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0a6a0a6a0a690a690a680a670a670a66,0x55b055b08870887088608850885088408840884088308830882088208810881,0x1de01de01dd01dd055f055f055f055f055e055e055d055c055c055c0888055b,0x56405630562056205610561056005600560056001e001e001df01df01df01de,0xa6f056c056b056a056a05690569056905670567056705660566056505640564,0xa780a770a760a760a750a750a740a740a730a730a730a720a720a710a700a70,0x88b088b0a820a810a810a800a7f0a7e0a7d0a7d0a7c0a7b0a7a0a790a790a78,0x1b4086e086d086d086b086b086a088f0869086808670867088e088d088d088c,0xa8401be01be01bd01bc01bc01bb01ba054901b901b801b801b701b601b60a83,0xa900a900a8f0a8e0a8d0a8c0a8b0a8b0a8a0a890a880a870a860a860a8501c0,0xa990a990a980a980a980a970a970a970a960a950a940a940a930a920a910a91,0xa9f0a9f0a9e0a9e0a9e0a9e0a9e0a9e0a9d0a9c0a9c0a9c0a9b0a9b0a9b0a9a,0xaa30aa30aa30aa30aa20aa10aa10aa10aa00aa00aa00aa00aa00aa00a9f0a9f,0xaac0aab0aaa0aa90aa80aa80aa70aa60aa60aa60aa50aa50aa50aa40aa40aa4,0xab80ab70ab60ab60ab50ab50ab40ab30ab20ab20ab10ab00aaf0aae0aae0aad,0xac40ac30ac20ac20ac10ac10ac00abf0abf0abe0abd0abc0abb0abb0aba0ab9,0x8150815081408140acc0acb0aca0aca0ac90ac80ac80ac70ac60ac60ac5081c]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,36,768,32⟩
def refs6 : Array ℕ := #[0xad30ad20ad10ad10ad00acf0acf0ace0acd0acd015d015c015b015b015a0159,0xade0ade0add0add0adc0adb0adb0ada0ad90ad80ad70ad60ad50ad50ad40ad3,0xae80ae80ae80ae70ae70ae60ae60ae60ae50ae50ae40ae30ae20ae10ae00adf,0xaf30af30af20af10af10af00aef0aef0aee0aee0aed0aec0aec0aeb0aea0ae9,0xaf70af70af70af70af70af70af70af60af60af50af50af50af50af50af40af4,0xafe0afe0afd0afd0afc0afc0afc0afc0afb0afb0afb0af90afa0af90af80af7,0xb0a0b090b080b080b070b060b050b040b030b030b020b010b010b010b000aff,0xb180b170b160b150b140b130b120b110b100b0f0b0e0b0e0b0d0b0d0b0c0b0b,0x3610b240b2406430b230b220b210b200b1f0b1e0b1d0b1c0b1b0b1a0b1a0b19,0xb2c0b2b0b2b0b2a0b290b290b280b270b27010c04f004f00b260b260b250b25,0xb380b370b370b360b360b350b340b340b330b320b310b300b300b2f0b2e0b2d,0x344034403440b400b3f0b3e0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b3a0b390b38,0xb470b470b470b460b460b450b450b450b440b430b430b4204d604d604d70b41,0xb4f0b4f0b4e0b4e0b4e0b4d0b4d0b4c0b4c0b4c0b4b0b4a0b4a0b490b480b48,0xb560b560b550b540b540b540b530b530b520b520b520b510b500b500b500b4f,0x961096109600960095f095f095e095e095e095d095d0b580b580b570b560b56,0x769076807680b5c0766096709660b5b09650965096409640b5a0b5a0b590b59,0x3100b650b640b630b630b620b610b600b5f0b5e0b5d076d076b076b076a076a,0xbb00bb00ba00ba00b90b6c0b6b0b6b0b6a0b690b680b680b670b670b660311,0xb750b740b730b730b720b720b710b700b6f0b6e0b6d00bf00be00be00bd00bc,0xb7e0b7d0b7d0b7c0b7c0b7b0b7b0b7a0b7a0b790b780b770b770b760b760b75,0xb860b840b840b850b840b830b830b830b830b820b810b800b7f0b7f0b7e0b7e,0xb8c0b8b0b8b0b8b0b8a0b8a0b8a0b890b880b880b880b870b860b860b860b86,0xb940b930b930b920b910b900b900b900b8f0b8e0b8e0b8d0b8d0b8c0b8c0b8c,0xb9f0b9e0b9d0b9c0b9b02d80b9a0b9a0b9a0b990b990b980b970b970b960b95,0xba80ba80ba70ba70ba60ba60ba50ba50ba40ba30ba20ba10ba10ba00ba00b9f,0xbb30bb20bb10bb10bb00bb00baf0bae0bad0bad0bac0bac0bab0baa0baa0ba9,0x600bbb0bbb0bba0bb90bb80bb70bb60bb60bb602b802b702b70bb50bb40bb4,0xbc1039c0bc0039f039f014c014c0bbf0bbe0bbd00650bbc0063006200610061,0x7f207f407f40bc80bc80bc70bc70bc60bc60bc50bc50bc40bc40bc30bc2039a,0x9e409e409e40bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bca0bc907f007f207f2,0xbd00bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bce0bce0bce0bce0bce0bce09e4,0xbd20bd10bd10bd10bd10bd10bd10bd00bd00bd00bd00bd00bd00bd00bd00bd0,0xbdb0bda0bd90bd90bd80bd80bd70bd60bd60bd50bd40bd40bd30bd20bd20bd2,0xbe40be30be20be10be10be00be00bdf0bdf0bde0bde0bdd0bdd0bdc0bdc0bdb,0xbf10bf10bf00bef0bef0bee0bed0bed0bec0beb0bea0be90be80be70be60be5,0xbfd0bfd0bfc0bfb0bfb0bfa0bf90bf90bf90bf80bf70bf60bf50bf40bf30bf2,0xc030c020c020c010c000c000bff04480449044a044b044b044c044c044d0bfe,0xc0f0c0e0c0d0c0c0c0c0c0b0c0b0c0a0c090c080c070c070c060c050c040c04,0xc1a0c190c190c180c170c160c160c150c140c140c130c130c120c110c100c0f,0xc220c220c220c210c210c210c200c1f0c1f0c1e0c1e0c1d0c1c0c1c0c1b0c1b,0xc270c270c270c260c260c250c250c250c240c240c240c240c230c230c230c22,0xc2c0c2c0c2b0c2b0c2a0c2a0c2a0c290c290c290c290c280c280c280c280c27,0xa520a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4a0a4a0a490a480c2c,0xc370c360c350c350c340c340c330c320c310c300c2f0c2f0c2e0c2e0c2d0a52,0x3ff0c3a03fd03fd03fc03fc0c3903fb03fa03fa069f03f8069e069e0c380c38,0xc3b0c3b0a640a6404080a610a61040604050405040404020402040104000400,0xc450c440c430c430c420c420c410c410c400c400c3f0c3f0c3e0c3d0a670c3c,0x1d401d40c4c0c4c0c4c0c4b0c4b0c4a0c4a0c4a0c490c480c470c470c460c46,0x3e601db01db01da01d901d901d801d801d801d701d601d601d601d501d401d4,0xc4f0c4f0c4e0c4e0c4e0c4d0c4d06920692069206910691069103e703e703e7,0xc570c560c550c550c550c540c540c540c530c520c520c520c510c500c500c4f,0xc5f0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c5a0c590c590c580c580c58,0xc690c690c680c670c670c660c650c640c630c630c620c610c610c600c600c5f,0x10001000001b301b101b101b00c6e0c6e03de0c6d0c6d0c6c0c6b0c6b0c6a,0xc7a0c790c780c770c760c760c750c740c730c720c710c710c700c6f0c6f0002,0xc850c850c840c840c830c830c820c810c800c7f0c7f0c7e0c7d0c7c0c7b0c7b,0xc8f0c8f0c8e0c8e0c8e0c8d0c8c0c8c0c8b0c8a0c890c890c880c880c870c86,0x4740c940c930c930c930c930c930c930c920c920c910c910c900c900c900c90,0xc950c950c9500290029002900290029002a002a002a002a002a002a002a0474,0xc9e0c9d0c9d0c9c0c9b0c9b0c9a0c990c990c980c970c970c970c960c960026,0xcaa0caa0ca90ca90ca80ca70ca60ca50ca40ca40ca30ca20ca10ca00ca00c9f,0x8df0cb50cb40cb40cb30cb20cb10cb00cb00caf0caf0cae0cad0cad0cac0cab,0x1590159015803ae06700cb70cb60cb601600161016101620163016301640165]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨36,37,768,32⟩
def refs7 : Array ℕ := #[0xcbb0cba0ad10ad10cb90cb80cb80ace0acd0acd015d015c015b015b015a0159,0xcc60cc60cc50cc40cc30cc20cc10cc00ada0cbf0cbe0ad70cbd0cbd0cbc0cbb,0xcd20cd20cd10cd00ccf0cce0cce0ccd0ccc0ccb0cca0cc90cc80cc80cc70cc7,0xcd80cd80cd80cd70cd70cd70cd60cd60cd60aef0cd50cd50aed0cd40cd40cd3,0xaf80af80af80af80af80af80af80cd90cd90af60af60af60af60af60af60af5,0xafe0afe0afd0afd0afc0afc0afc0afc0cda0cda0cda0afa0afa0afa0af80af8,0xb0a0b0a0b080b080cdb0b060b050b050b030b030b030b010b010b010b000aff,0xb180b180b160b160b140b130b130b110cde0b0f0cdd0b0e0cdc0cdc0b0c0b0c,0x3610b240b2406430b230b220ce10b200b200b1e0b1d0b1d0b1b0ce00b1a0cdf,0xce50ce40ce40b2a0b290ce30b280b270ce2010c04f004f00b260b260b250b25,0xcef0cee0cee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce80ce70ce60b2d,0x62d062d062d0cf80cf70cf60cf60cf60cf50cf40cf30cf20cf10cf10cf00cef,0xd040d030d030d020d010d000d000cff0cfe0cfe0cfd0cfc0cfc0cfb0cfa0cf9,0xd070d070d070b500b500b500b4f0b4f0b4f0b4e0b4e0d060d050d050d040d04,0xd0e0d0e0d0d0d0c0d0c0d0c0d0b0d0b0d0b0d0a0d0a0d0a0d090d080d080d08,0xd150d150d140d140d130d130d110d120d110d100d100d0f0d0f0d0f0d0e0d0e,0x7690d1c0d1c0b5c0d1b0d1a0b5b0b5b0d190d190d180d180d170d170d160d16,0x3100b650b640b630d1e0b620b610b600b5f0b5d0b5d076d076b076b0d1d0d1d,0xbb00bb00ba00ba00b90b6c0b6b0b6b0b6a0b690b680b680b670b670b660311,0xb750b740b730b730b720b720b710b700b6f0b6e0b6d00bf00be00be00bd00bc,0xd250d240d230d220d220d210d210b7a0d200b780b780b770d1f0b760b760b75,0xd2b0d2a0d2a0d2a0d2a0d290d290d290d290d280d280d270d260d260d250d25,0xd2f0d2f0b8d0b8d0b8d0b8c0b8c0d2e0d2d0d2d0d2d0d2c0d2b0d2b0d2b0d2b,0xd360d350d350d350d340d340d330d330d330d320d320d310d300d300d300d2f,0xd3f0d3e0d3d0d3d0d3c05ed0d3b0d3a0d3a0d390d380d380d370d370d370d36,0xd470d470d460d460d450d450d440d440d430d420d420d410d410d400d400d3f,0xbb30bb20bb10bb10d4f0d4f0d4e0d4d0d4c0d4c0d4b0d4b0d4a0d490d490d48,0x600d510bbb0bba0bb90bb80d500bb60bb60bb602b802b702b70bb502b502b5,0xd580bc10d570d560d560d550d550bbf0d540bbd0d530bbc0bbc00620d520d52,0x7f20d6007f40d5f0d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5a0d590bc2,0x9e409e409e40bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bca0bc907f00d610d61,0xbd00bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bce0bce0bce0bce0bce0bce09e4,0xbd20d620bd10bd10bd10bd10bd10bd00bd00bd00bd00bd00bd00bd00bd00bd0,0xd690d680d670d670d660d660d660d650d650bd60d640d640bd40d630d630bd2,0xd730be40d720d710d710d700d700d6f0d6f0d6e0d6e0d6d0d6d0d6c0d6b0d6a,0xd7c0d7c0bf00d7b0d7b0bee0d7a0d7a0d790d780beb0d770be90d760d750d74,0xbfd0bfd0bfc0bfb0bfb0bfa0bf90bf90bf90bf80d7d0bf60bf50bf40bf40bf2,0xd830d820d810d800d7f0d7f0d7e06c706c8044a044b044b044c044c044d0bfe,0xd8e0d8d0d8c0d8b0d8b0d8a0d8a0d890d880d880d870d860d850d850d840d84,0xd980d970d970d970d960d960d950d940d930d930d920d920d910d900d8f0d8f,0xd9d0d9d0d9d0d9d0d9c0d9c0d9c0d9b0d9b0d9b0d9a0d9a0d990d990d980d98,0xda10da10da10da10da10da00da00d9f0d9f0d9f0d9f0d9f0c250c250c250d9e,0xc2c0da60da50da50c2a0da40da40da30da30da30da30da20da20da20da20da1,0xa520a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4a0a4a0a490a480c2c,0xc370c360c350c350c340c340c330c320c310c300c2f0c2f0c2e0c2e0c2d0a52,0x3ff0c3a03fd03fd03fc03fc0c3903fb03fa03fa069f03f8069e069e0c380c38,0xa650a650a640a640a620a610a610a5f04050405040304020402040104000da7,0xa6e0a6e0a6d0a6d0a6c0a6c0a6b0a6b0da80da80a690a690a680a670a670c3c,0x55b055b0887088608860885088508840da90da9088308830882088208810881,0x69201de01dd01dd055f055f055f055f055e055e055d055c055c055c055b055b,0xdae0dad0dac0dac0dab0dab0daa0daa0daa0daa0c4e0c4e0c4d0c4d0c4d0692,0xa6f0a6f0db50db40db40db30db30db20db10db10db10db00db00daf0dae0dae,0xdb60a770a760a760a750a750a740a740a730a730a730a720a720a700a700a70,0xdbe0dbe0c680dbd0dbd0dbc0c640dbb0dba0dba0db90db80db80db70db70db6,0x10001000001b301b101b101b00c6e03df03de0c6d03dd0c6c0dbf0dbf0c6a,0xc7a0c790c780c770c760c760dc10c740c740c720dc00c710c700c6f0c6f0002,0xc850c850c840c840dc40c830c820c810c800dc30c7f0dc20c7d0c7d0c7b0c7b,0xdc50dc50c8e0c8e0c8e0c8c0c8c0c8c0c8b0c8a0c890c890c880c880c870c86,0x290dc80dc70dc70dc70dc70dc70dc70c910c910c910c910c900c900dc60dc6,0xdca0dca0dc90dc90dc90dc90c950c950c950c95002900290029002900290029,0xdd20dd10dd10dd00dcf0dcf0dce0dce0dce0c9a0dcd0dcd0dcc0dcc0dcc0dcb,0xdde0ddd0ddc0ddc0ddb0ddb0dda0dda0dd90dd80dd80dd70dd60dd50dd40dd3,0x16503b903ba03ba016801680de60de50de50de40de30de20de10de10de00ddf,0x1590159015803ae06700cb70cb60cb60dea0de90de90de80de70de7051e051f]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((704:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((768:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((736:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((736:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((768:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((36:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
