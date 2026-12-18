import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x240024410002,0x240024410003,0x330033420003,0x330033420004,0x3e003e430005,0x41003e430106,0x480048440106,0x4a0048440107,0x520050450108,0x540050450109,0x5a005846010a,0x5f005f47010a,0x5f005f47010b,0x70006648020c,0x76006c49020d,0x7b00724a020e,0x7d00724a020f,0x8000784b020f,0x85007d4c0210,0x86007d4c0211,0x8800824d0211,0x9900874e0312,0x9d008c4f0313,0xa10090500314,0xa50095510315,0xb00095510415,0xb40099520416,0xb8009d530417,0xbc00a1540418,0xbf00a5550419,0xc100a9560419,0xd000ad57051a,0xd400b158051b,0xd700b559051c,0xe600b85a061d,0xe700bc5b061d,0xe900bc5b061e,0xeb00bf5c061e,0xf500bf5c071e,0xf700bf5c071f,0xf900c25d071f,0x10200c25d081f,0x10000bf5c081f,0x10800bf5c091f,0x10300bc5b091e,0x10100b85a091e,0xfd00b85a091d,0x10100b5590a1d,0xfc00b1580a1c,0xfa00ad570a1c,0xf600ad570a1b,0xf400a9560a1b,0xef00a9560a1a,0xed00a5550a1a,0xed00a5550b19,0xeb00a1540b19,0xe4009d530b18,0xe20099520b18,0xdd0099520b17,0xdb0095510b17,0xd60095510b16]
  | 1 => #[0xcf0090500b15,0xd0008c4f0c15,0xcb008c4f0c14,0xc800874e0c14,0xc300874e0c13,0xbb00824d0c12,0xb8007d4c0c12,0xb3007d4c0c11,0xb2007f4b0d11,0xaa007e4a0d10,0xa5007d4a0d0f,0xa1007b490d0f,0x990078480d0e,0x930076480d0d,0x8a0072470d0c,0x80006c460d0b,0x7b006c460e0a,0x770068450e0a,0x710065450e09,0x66005c440e08,0x5b0053430e07,0x54004e430e06,0x470043420e05,0x40003d420e04,0x31002f410f03,0x1a0019400f02,0xf000f400f01,0x400f00,0x3f0f00,0x3e0f01,0x3e1002,0x3e1003,0x3d1003,0x3d1004,0x3d1005,0x12000e3d1006,0xe000a3c1007,0x2600203c1008,0x37002f3c1109,0x4400393c110a,0x4f00433c110b,0x59004b3c110c,0x6300523c110d,0x6c00593c110e,0x75005f3c110f,0x7a00643d110f,0x8200693d1110,0x8c00713d1211,0x9400763d1212,0x99007a3e1212,0xa0007e3e1213,0xa800823e1214,0xb300883f1215,0xbd008f3f1316,0xc80095401317,0xd1009a411318,0xd8009c411319,0xdb009e421319,0xe400a143131a,0xf000a944141b,0xf900ac45141c,0xfc00ad46141c,0x10300ae46141d,0x10500af47141d]
  | 2 => #[0x10700b048141d,0x10f00b249141e,0x11400b84a151e,0x11600b94b151e,0x11d00ba4b151f,0x11f00bb4c151f,0x12100bb4d151f,0x12300bc4e151f,0x12800c24f161f,0x12900c350161f,0x12b00c351161f,0x12d00c452161f,0x12600c352161e,0x12b00c953171e,0x12400c953171d,0x11d00c853171c,0x11f00c954171c,0x11900c854171b,0x11700c753171b,0x11000c653171a,0x10900c5531719,0x10b00ca531819,0x10500c8531818,0xfc00c5521817,0xf600c3521816,0xef00c1521815,0xed00c0511815,0xe600bd511814,0xde00b9501813,0xd900b9501912,0xd600b74f1912,0xd000b34f1911,0xcd00b14e1911,0xc700ae4e1910,0xbd00a84d190f,0xb400a14c190e,0xae009d4c190d,0xa400964b190c,0x9a008e4a190b,0x91008649190a,0x86007e481909,0x7c0076471a08,0x760071471a07,0x6b0067461a06,0x660062451a06,0x5f005c451a05,0x530051441a04,0x450044431a03,0x3d003c421a03,0x360036421a02,0x240024411a01,0x401a00,0x3f1a00,0x3e1a00,0x3d1a01,0x3c1b02,0x3c1b03,0x3b1b03,0x3a1b04,0x391b05,0x381b06,0x371b07,0x361b08,0x351b09]
  | 3 => #[0x351b0a,0x341b0a,0x331b0b,0x321b0c,0x311b0d,0x301b0e,0x2b001e301b0f,0x1d00122f1c0f,0x3a002c2f1c10,0x4500342e1c11,0x4e003c2d1c12,0x5800442c1c13,0x6700512c1c14,0x61004a2b1c14,0x6f00572b1c15,0x77005c2a1c16,0x8500672a1c17,0x9100702a1c18,0x990075291c19,0xa4007e291c1a,0xaf0085291c1b,0xba008d291c1c,0xbd0090291d1c,0xc80097291d1d,0xcb009a2a1d1d,0xd600a02a1d1e,0xd900a32b1d1e,0xe600ab2c1d1f,0xe900ae2d1d1f,0xec00b02e1d1f,0xef00b32f1d1f,0xf200b5301d1f,0xf500b7311d1f,0xf800b9321d1f,0xfb00bc331d1f,0xf200b7331d1e,0xf400b9341d1e,0xf700bb351d1e,0xf100b9361d1d,0xf400bb371d1d,0xf700bd381d1d,0xf000bc381e1c,0xf300be391e1c,0xed00bc3a1e1b,0xe700ba3b1e1a,0xe200b73c1e19,0xe500ba3d1e19,0xdc00b53d1e18,0xdf00b73e1e18,0xd700b23e1e17,0xda00b53f1e17,0xd200b03f1e16,0xc900ab3f1e15,0xcd00ad401e15,0xc400a8401e14,0xbf00a5411e13,0xb700a0411e12,0xb2009d421e11,0xaa0097421e10,0xa10091421e0f,0x99008b421e0e,0x910084421e0d,0x89007e421e0c,0x810077421e0b]
  | 4 => #[0x780070421e0a,0x700069421e09,0x670062421e08,0x5f005b421e07,0x570053421e06,0x4e004c421e05,0x3e003c411e04,0x350034411e03,0x2c002c411e02,0x110011401e01,0x401e00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3d1e03,0x3c1e03,0x3c1e04,0x3b1e05,0x3a1e06,0x391e07,0x381e08,0x40001381e09,0x190013371e0a,0x361e0a,0x80003351e0b,0x2f0026351e0c,0x1e0016341e0c,0x2b0021331e0d,0x36002b321e0e,0x4a003d321e0f,0x400033311e0f,0x4a003b301e10,0x5000402f1d11,0x5900472e1d12,0x51003f2d1d12,0x5a00472c1d13,0x6a00542c1d14,0x63004d2b1d14,0x6c00542a1d15,0x74005a291d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0x8d006c261d19,0x880067251d19,0x91006d241d1a,0x990072231d1b,0xa6007b231d1c,0xa10078221d1c,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e,0xb20082201d1e,0xbe008a201d1f,0xba0086201c1f,0xae007e201c1e,0xb20082211c1e,0xa60079211c1d,0xaa007d221c1d,0x9e0074221c1c,0x9f0074231b1c,0x93006b231b1b]
  | 5 => #[0x97006f241b1b,0x8b0066241b1a,0x8f006a251b1a,0x870065261b19,0x8c0069271b19,0x850064281b18,0x7d005f291b17,0x8200642a1b17,0x7500592a1b16,0x6d00542b1b15,0x7300592c1b15,0x65004e2c1b14,0x6b00542d1b14,0x63004e2e1b13,0x5900452f1a12,0x51003f301a11,0x580047311a11,0x510041321a10,0x400032321a0f,0x4a003b331a0f,0x420035341a0e,0x2e0023341a0d,0x24001b351a0c,0x330029361a0c,0x2b0023371a0b,0x371a0a,0x23001c381a0a,0x1b0015391a09,0x391908,0x3a1907,0x3a1906,0x3b1906,0x3c1905,0x3c1904,0x3d1903,0x3e1902,0x3e1901,0x3f1900,0x401900,0x110010401901,0x1d001c401802,0x280027401803,0x330032411803,0x3c003a411804,0x450042411805,0x4d0049411806,0x560051411807,0x5e0058411808,0x67005f411809,0x6f006641180a,0x76006b41170b,0x7e007141170c,0x86007741170d,0x8a007940170e,0x92007f40170f,0x9a0084401710,0x9e00863f1711,0xa6008b3f1712,0xaa008c3e1713,0xb200913e1714,0xac008b3d1614,0xb400903d1615,0xb900913c1616,0xc100963c1617]
  | 6 => #[0xbd00933b1617,0xc600973b1618,0xc200953a1618,0xca00993a1619,0xc70096391619,0xc40093381619,0xcc009838161a,0xc6009137151a,0xce009537151b,0xcb009336151b,0xd3009736151c,0xd0009435151c,0xd5009634151d,0xd2009333151d,0xcf009132151d,0xd4009032141e,0xd1008e31141e,0xce008c30141e,0xca00892f141e,0xd3008d2f141f,0xd0008b2e141f,0xcd00892d141f,0xc900862c141f,0xc500812c131f,0xc2007f2b131f,0xbe007c2a131f,0xbb007929131f,0xb7007728131f,0xa9006c28121e,0xa5006927121e,0x9a006327121d,0x8b005727111c,0x7f005027111b,0x73004827111a,0x66003f271119,0x5e003a281118,0x590035281018,0x480029281017,0x510030291017,0x3f0023291016,0x270011291015,0x35001c2a1015,0x1600062a1014,0x2a00142b1014,0x2b1013,0x2c0f12,0x2d0f11,0x2e0f11,0x2e0f10,0x2f0f0f,0x300f0f,0x300f0e,0x310f0d,0x320e0c,0x330e0b,0x340e0a,0x350e0a,0x350e09,0x360e08,0x370e07,0x380e06,0x380d06,0x390d05,0x3a0d04]
  | 7 => #[0x3b0d03,0x3c0d03,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0c00,0x400c00,0x240024410c01,0x340033420c02,0x390037420c03,0x420040430c03,0x4e004a440c04,0x53004d440b05,0x5e0056450b06,0x63005b460b06,0x68005d460b07,0x720063470b08,0x7b0068480b09,0x80006a480b0a,0x84006c490b0a,0x8d00724a0b0b,0x9000724a0a0c,0x9400784b0a0c,0x9800784b0a0d,0xa0007d4c0a0e,0xa5007d4c0a0f,0xa800824d0a0f,0xad00824d0a10,0xb400874e0a11,0xb600874e0912,0xb9008c4f0912,0xbd008c4f0913,0xc2008c4f0914,0xc40090500914,0xc80090500915,0xcd0090500916,0xcf0095510817,0xd30095510818,0xd70095510819,0xd5009551071a,0xd9009551071b,0xdc009551071c,0xdf009551071d,0xde009050071d,0xd5009050061d,0xd8009050061e,0xd6008c4f061e,0xd400874e061e,0xd700874e061f,0xcc00874e051f,0xcb00824d051f,0xc9007d4c051f,0xc700784b051f,0xba00784b041f,0xb800724a041f,0xb7006c49041f,0xb5006648041f,0xb3005f47041f,0xb1005f47041e,0x9f005846031e,0x9d005045031e,0x99004844031d,0x83003e43021d]
  | 8 => #[0x80003342021c,0x7d002441021c,0x7c002441021b,0x79001640021b,0x77001640021a,0x7300163f021a,0x57000b3f0119,0x54000b3e0119,0x51000b3e0118,0x4d000a3d0118,0x4a000a3d0117,0x4100093c0116,0x3c0015,0x3c0014,0x3b0014,0x3b0013,0x3b0012,0x3b0011,0x3a0010,0x3a000f,0x3a000e,0x3a000d,0x3a000c,0x3b000b,0x3b000a,0x3b0009,0x3b0008,0x3b0007,0x3c0006,0x3c0005,0x3d0004,0x3d0003,0x3e0002,0x3e0001,0x3f0200,0x400300,0xb000a400301,0x250024410302,0x290024410303,0x340033420303,0x380033420304,0x46003e430405,0x4a003e430406,0x500048440406,0x540048440407,0x5e0050450408,0x620050450409,0x6a005846040a,0x6f005f47040a,0x72005f47040b,0x7d006648050c,0x85006c49050d,0x8c00724a050e,0x9000724a050f,0x9300784b050f,0x9a007d4c0510,0xa2007d4c0611,0xa500824d0611,0xab00874e0612,0xb2008c4f0613,0xb80090500614,0xbe0095510615,0xc30095510715,0xc90099520716]
  | 9 => #[0xcf009d530717,0xd400a1540718,0xda00a5550719,0xdc00a9560719,0xe700ad57081a,0xed00b158081b,0xf200b559081c,0xff00bc5b091d,0x10400bf5c091e,0x10b00bf5c0a1e,0x10e00bf5c0a1f,0x11000c25d0a1f,0x11600c25d0b1f,0x11400bf5c0b1f,0x10e00bc5b0b1e,0x11300bc5b0c1e,0x11200b85a0c1e,0x10d00b85a0c1d,0x10b00b5590c1d,0x11000b5590d1d,0x10900b1580d1c,0x10700ad570d1c,0x10200ad570d1b,0x10000a9560d1b,0xfb00a9560d1a,0xf900a5550d1a,0xf400a5550d19,0xf500a1540e19,0xee009d530e18,0xec0099520e18,0xe70099520e17,0xe40095510e17,0xdf0095510e16,0xd70090500e15,0xd5008c4f0e15,0xd200914f0f14,0xcf00904e0f14,0xca00904e0f13,0xc2008e4d0f12,0xbf008d4c0f12,0xb9008c4c0f11,0xb6008b4b0f11,0xae00884a0f10,0xa800864a0f0f,0xa6008849100f,0x9d008348100e,0x97008048100d,0x8e007a47100c,0x84007346100b,0x7e007046100a,0x79006c45100a,0x730068451009,0x690060441108,0x5d0056431107,0x560051431106,0x490045421105,0x42003f421104,0x310030411103,0x1b001a401102,0xf000f401101,0x401100,0x3f1200,0x3e1201,0x3e1202]
  | 10 => #[0x3e1203,0x3d1203,0x3d1204,0x3d1205,0x1900153d1306,0x1800133c1307,0x2c00263c1308,0x3b00333c1309,0x47003d3c130a,0x5200473c130b,0x5c004f3c130c,0x6800593c140d,0x7100603c140e,0x7a00663c140f,0x7f006b3d140f,0x8800713d1410,0x9000773d1411,0x98007c3d1412,0x9d007f3e1412,0xa500843e1413,0xac00893e1414,0xae008c3e1514,0xba00933f1515,0xc100973f1516,0xcc009d401517,0xd600a2411518,0xdd00a5411519,0xe000a6421519,0xe200aa421619,0xec00af43161a,0xf500b244161b,0xff00b645161c,0x10100b746161c,0x10800b946161d,0x10a00ba47161d,0x10c00bb48161d,0x11800c249171e,0x11a00c34a171e,0x11c00c44b171e,0x12300c54b171f,0x12500c64c171f,0x12700c74d171f,0x12800c74e171f,0x12a00c84f171f,0x12d00cd4f181f,0x12f00ce50181f,0x13100cf51181f,0x13200cf52181f,0x12b00ce52181e,0x12d00cf53181e,0x12900d353191d,0x12200d253191c,0x12400d354191c,0x11d00d254191b,0x11b00d153191b,0x11400d053191a,0x10d00ce531919,0x10700cc531918,0x10800d0531a18,0xff00cd521a17,0xf900ca521a16,0xf200c8521a15,0xf000c6511a15,0xe900c3511a14]
  | 11 => #[0xe000be501a13,0xda00bb501a12,0xd700b94f1a12,0xd100b64f1a11,0xce00b34e1a11,0xc800b04e1a10,0xbe00a94d1a0f,0xbf00ab4d1b0f,0xb600a44c1b0e,0xaf00a04c1b0d,0xa600984b1b0c,0x9c00914a1b0b,0x920088491b0a,0x870080481b09,0x7d0076471b08,0x760071471b07,0x6b0067461b06,0x660062451b06,0x5f005c451b05,0x530051441b04,0x450044431b03,0x3d003c421b03,0x360036421b02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x3c1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x391c05,0x381c06,0x371c07,0x361c08,0x351c09,0x351c0a,0x341c0a,0x331c0b,0x321c0c,0x311c0d,0x301c0e,0x2e0022301c0f,0x2200172f1d0f,0x3d002f2f1d10,0x4800372e1d11,0x72005a2b1d15,0x7a005f2a1d16,0x87006a2a1d17,0x9400732a1d18,0x9b0078291d19,0xa70081291d1a,0xb20089291d1b,0xe900af2c1e1f,0xec00b12d1e1f,0xef00b42e1e1f,0xf200b62f1e1f,0xf500b8301e1f,0xf800bb311e1f,0xfa00bd321e1f,0xfd00bf331e1f,0xf400ba331e1e,0xf700bd341e1e]
  | 12 => #[0xfa00bf351e1e,0xf300bc361e1d,0xf600bf371e1d,0xf900c1381e1d,0x3f1d00,0x3e1d00,0x3e1d01,0x3d1d02,0x3d1d03,0x3c1d03,0x3c1d04,0x3b1d05,0x3a1d06,0x391d07,0x381d08,0x381d09,0x15000f371d0a,0x361d0a,0x351d0b,0x2c0023351d0c,0x1a0012341d0c,0x28001e331d0d,0x330028321d0e,0x48003a321d0f,0x3e0031311d0f,0x470038301d10,0x820063271c18,0x7d005e261c18,0x8a0068261c19,0x850064251c19,0x8e0069241c1a,0x96006f231c1b,0xa20078231c1c,0xb70082201b1f,0xab007a201b1e,0xaf007e211b1e,0xa00071211a1d,0xa40075221a1d,0x97006d221a1c,0x9c0070231a1c,0x8f0067231a1b,0x94006c241a1b,0x870062241a1a,0x8c0067251a1a,0x840061261a19,0x890066271a19,0x820061281a18,0x7e005d281918,0x770058291917,0x7c005d2a1917,0x6f00532a1916,0x67004d2b1915,0x6d00532c1915,0x5f00472c1914,0x65004e2d1914,0x5e00482e1913,0x5600422f1912,0x4e003c301911,0x560044311911,0x4f003e321910,0x3d002f32190f,0x45003633180f,0x3d003034180e,0x27001d34180d]
  | 13 => #[0x1c001335180c,0x2e002436180c,0x26001d37180b,0x37180a,0x1d001638180a,0x14000f391809,0x391808,0x3a1807,0x3a1806,0x3b1706,0x3c1705,0x3c1704,0x3d1703,0x3e1702,0x3e1701,0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x330032411603,0x3b0039411604,0x440041411605,0x4c0048411606,0x55004f411607,0x5d0056411608,0x65005d411609,0x6d006341160a,0x75006a41160b,0x7d007041160c,0x7c006e41150c,0x84007441150d,0x88007540150e,0x90007b40150f,0x970080401510,0x9b00813f1511,0xa300863f1512,0xa800853d1414,0xb0008a3d1415,0xb4008b3c1416,0xbc008f3c1417,0xb9008c3b1417,0xc100903b1418,0xbd008d3a1418,0xc500913a1419,0xbf008a391319,0xbb0088381319,0xc4008b38131a,0xc0008937131a,0xc8008c37131b,0xc5008a36131b,0xcd008e36131c,0xca008b35131c,0xcf008c34131d,0xc8008533121d,0xc5008332121d,0xcd008632121e,0xca008431121e,0xc6008230121e,0xc3007f2f121e,0xcc00832f121f,0xc4007b2e111f,0xc000792d111f,0xbd00772c111f]
  | 14 => #[0xb900742b111f,0xb600712a111f,0xad006929101f,0xa9006628101f,0x9f006128101e,0x9b005e27101e,0x8b0053270f1d,0x80004c270f1c,0x750045270f1b,0x620037270e1a,0x53002d270e19,0x4c0029280e18,0x39001c280e17,0x440024290e17,0x23000d290d16,0x290d15,0x1200042a0d15,0x2a0d14,0x2b0d14,0x2b0d13,0x2c0d12,0x2d0d11,0x2e0c11,0x2e0c10,0x2f0c0f,0x300c0f,0x300c0e,0x310c0d,0x320c0c,0x320b0c,0x330b0b,0x340b0a,0x350b0a,0x350b09,0x360b08,0x370b07,0x380b06,0x390a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3c0a02,0x3d0a01,0x3e0a00,0x3f0a00,0x400900,0x240024410901,0x330033420902,0x380036420903,0x41003e430903,0x4d0048440904,0x51004a440905,0x5c0052450906,0x610058460806,0x650058460807,0x6e005f470808,0x770066480809,0x7c006648080a,0x80006c49080a,0x8800724a080b,0x8a00724a070c,0x8e00784b070c,0x9200784b070d,0x99007d4c070e]
  | 15 => #[0x9d007d4c070f,0xa100824d070f,0xa500824d0710,0xab00874e0711,0xae008c4f0612,0xb5008c4f0614,0xbb0090500615,0xbf0090500616,0xbd0095510517,0xc00095510518,0xc30095510519,0xba009551041a,0xbc009551041b,0xbe009551041c,0xc0009551041d,0xbe009050041d,0xac009050031d,0xad009050031e,0xac008c4f031e,0x9000874e021e,0x9000874e021f,0x9000824d021f,0x8f007d4c021f,0x8f00784b021f,0x7800784b011f,0x7200724a011f,0x6c006c49011f,0x66006648011f,0x66005f47011f,0x5f005f47001e,0x58005846001e,0x50005045001e,0x48004844001d,0x3e003e43001d,0x33003342001c,0x24002441001c,0x24002441001b,0x40001b,0x40001a,0x3f001a,0x3f0019,0x3e0019,0x3e0018,0x3d0018,0x3d0017,0x3c0016,0x3b010b,0x3b010a,0x3b0109,0x3b0108,0x3b0107,0x3c0106,0x3c0205,0x3d0204,0x3d0203,0x3e0202,0x3e0201,0x3f0600,0x400600,0xc000c400601,0x270025410602,0x2c0029410603,0x370033420603,0x3b0035420604]
  | 16 => #[0x490040430705,0x4e0042430706,0x540048440706,0x590048440707,0x630050450708,0x680050450709,0x71005846070a,0x76005f47070a,0x7a005f47070b,0x85006648080c,0x8d006c49080d,0x9500724a080e,0x9a00724a080f,0x9d00784b080f,0xa5007d4c0810,0xac007d4c0911,0xaf00824d0911,0xcb0095510915,0xce0095510a15,0xd50099520a16,0xdc009d530a17,0xe300a1540a18,0xe900a5550a19,0xeb00a9560a19,0xf600ad570b1a,0xfc00b1580b1b,0x10200b5590b1c,0x10800b85a0b1d,0x10f00bc5b0c1d,0x11500bf5c0c1e,0x11e00bf5c0d1f,0x12000c25d0d1f,0x12500c25d0e1f,0x12300bf5c0e1f,0x11c00bc5b0e1e,0x12000bc5b0f1e,0x11e00b85a0f1e,0x11900b85a0f1d,0x11700b5590f1d,0x11000b1580f1c,0x11200ad57101c,0x10c00ad57101b,0x10a00a956101b,0x10500a956101a,0x10300a555101a,0xfd00a5551019,0xfb00a1541019,0xf4009d531018,0xf400a1521118,0xee00a1521117,0xec00a0511117,0xe600a0511116,0xde009f501115,0xdc009e4f1115,0xd6009d4f1114,0xd3009c4e1114,0xce009b4e1113,0xc500994d1112,0xc300974c1112,0xbe009a4c1211,0xbb00984b1211,0xb300934a1210,0xac00904a120f,0xa9008e49120f]
  | 17 => #[0xa0008848120e,0x9a008548120d,0x90007e47120c,0x87007946130b,0x80007446130a,0x7c007145130a,0x76006c451309,0x6a0062441308,0x5e0058431307,0x570053431306,0x4a0046421305,0x420040421304,0x320031411403,0x1c001b401402,0x100010401401,0x401400,0x3f1400,0x3e1401,0x3e1402,0x3e1403,0x3d1503,0x3d1504,0x3d1505,0x1c00193d1506,0x1d00183c1507,0x2f00293c1508,0x3e00363c1509,0x4a00413c150a,0x56004c3c160b,0x6100543c160c,0x6b005c3c160d,0x7400643c160e,0x7e006b3c160f,0x8300703d160f,0x8b00763d1610,0x94007c3d1611,0x9c00813d1612,0xa000853e1612,0xbe00993f1715,0xc5009d3f1716,0xd000a4401717,0xdb00a9411718,0xe200ad411719,0xe400ae421719,0xee00b343171a,0xf000b743181a,0xfa00bb44181b,0x10400bf45181c,0x10600c046181c,0x10d00c246181d,0x10f00c347181d,0x11100c448181d,0x11b00c749181e,0x11f00cd4a191e,0x12100ce4b191e,0x12800cf4b191f,0x12a00d04c191f,0x12c00d14d191f,0x12e00d24e191f,0x13000d34f191f,0x13100d350191f,0x13600d9511a1f,0x13700da521a1f,0x13000d9521a1e]
  | 18 => #[0x13200d9531a1e,0x12b00d8531a1d,0x12400d7531a1c,0x12800dc541b1c,0x12100db541b1b,0x11f00da531b1b,0x11800d8531b1a,0x11100d6531b19,0x10a00d4531b18,0x10100d0521b17,0xfa00cd521b16,0xf400ca521b15,0xf100c9511b15,0xeb00c6511b14,0xe200c1501b13,0xdc00bf501c12,0xda00bd4f1c12,0xd300b94f1c11,0xd000b74e1c11,0xca00b34e1c10,0xc000ad4d1c0f,0xb700a64c1c0e,0xb000a14c1c0d,0xa6009a4b1c0c,0x9d00924a1c0b,0x920089491c0a,0x880080481c09,0x7d0077471c08,0x770072471c07,0x6b0068461c06,0x660063451c06,0x60005d451c05,0x530051441c04,0x460044431c03,0x3e003c421c03,0x360036421c02,0x240024411d01,0x401d00,0x3d1d01,0x3c1d02,0x3b1d03,0x3a1d04,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c,0x311d0d,0x70001301d0e,0x320025301d0f,0x8a006d2a1e17,0x9600762a1e18,0x9e007b291e19,0xa90084291e1a,0xb5008c291e1b,0xc00093291e1c,0xcb009a291e1d,0xce009d2a1e1d,0xd800a42a1e1e,0xdc00a62b1e1e]
  | 19 => #[0xb0009b421d11,0xa80095421d10,0xa0008f421d0f,0x980089421d0e,0x900083421d0d,0x88007d421d0c,0x800076421d0b,0x78006f421d0a,0x6f0068421d09,0x670061421d08,0x5f005a421d07,0x560053421d06,0x4e004b421d05,0x3e003c411d04,0x350034411d03,0x2c002b411d02,0x110011401d01,0x381c08,0x381c09,0x11000b371c0a,0x361c0a,0x351c0b,0x2a0021351c0c,0x15000d341c0c,0x25001b331c0d,0x310025321c0e,0x450038321c0f,0x3b002e311c0f,0x450036301c10,0x4e003d2f1c11,0x5600442e1c12,0x6900512a1c15,0x720057291c16,0x7a005d281c17,0x740058271c17,0x7f0060271b18,0x7a005b261b18,0x820060251b19,0x9b0070221b1c,0xa70079221b1d,0xa30075211b1d,0xa80076201a1e,0xb3007e201a1f,0xb0007a20191f,0xa4007220191e,0xa8007621191e,0x9c006d21191d,0xa0007122191d,0x94006922191c,0x95006823181c,0x88006023181b,0x8d006424181b,0x80005a24181a,0x85005f25181a,0x7d005a261819,0x83005f271819,0x7b005a281818,0x730055291817,0x79005a2a1817,0x68004b2a1716,0x6000462b1715,0x67004c2c1715,0x5800402c1714,0x5f00472d1714]
  | 20 => #[0x5800412e1713,0x50003c2f1712,0x480036301711,0x51003e311711,0x490038321710,0x37002932170f,0x42003333170f,0x3a002d34170e,0x1f001434160d,0x11000935160c,0x28001d36160c,0x1f001737160b,0x37160a,0x16000f38160a,0xa0005391609,0x391608,0x3a1607,0x3a1606,0x3b1606,0x3c1605,0x3c1504,0x3e1502,0x3e1501,0x3f1500,0x401500,0x100010401501,0x270025401403,0x3b0038411404,0x430040411405,0x4b0047411406,0x53004e411407,0x5b0054411408,0x63005b411409,0x6b006141140a,0x6a005f41130a,0x72006541130b,0x7a006b41130c,0x81007041130d,0x85007140130e,0x8c007640130f,0x94007b401310,0x97007c3f1311,0x9500793f1211,0x9d007d3f1212,0xa4007f3d1214,0xac00823d1215,0xb000833c1216,0xb500833c1117,0xb100803b1117,0xb800833b1118,0xb500813a1118,0xbd00843a1119,0xb90081391119,0xb5007f381119,0xbd008238111a,0xba008037111a,0xc2008337111b,0xbe008036111b,0xc3007e36101c,0xbf007c35101c,0xc4007d34101d,0xc0007b33101d,0xbd007832101d,0xc5007b32101e]
  | 21 => #[0xc1007931101e,0xba0071300f1e,0xb6006f2f0f1e,0xbe00722f0f1f,0xbb00702e0f1f,0xb7006e2d0f1f,0xb3006b2c0f1f,0xae00652c0e1f,0xaa00622b0e1f,0xa700602a0e1f,0xa3005d290e1f,0x980054280d1f,0x8f004f280d1e,0x8a004c270d1e,0x7f0046270d1d,0x79003f270c1d,0x6d0039270c1c,0x610032270c1b,0x530029270c1a,0x4a0022270b1a,0x390017270b19,0x300012280b18,0xa0001280b17,0x25000c290b17,0x290b16,0x290a15,0x2a0a15,0x2a0a14,0x2b0a14,0x2b0a13,0x2c0a12,0x2d0a11,0x2e0a11,0x2e0910,0x2f090f,0x30090f,0x30090e,0x31090d,0x32090c,0x33090b,0x34080a,0x35080a,0x350809,0x360808,0x370807,0x380806,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3c0702,0x3d0701,0x3e0700,0x3f0700,0x240024410601,0x330033420602,0x3f003e430603,0x4b0048440604,0x4f0048440605,0x590050450606,0x5e0058460506,0x610058460507,0x6a005f470508,0x720066480509]
  | 22 => #[0x76006648050a,0x7a006c49050a,0x8200724a050b,0x8200724a040c,0x8600784b040c,0x8900784b040d,0x8f007d4c040e,0x92007d4c040f,0x9500824d040f,0x9800824d0410,0x9e00874e0411,0x9b008c4f0312,0x9f008c4f0314,0xa30090500315,0x900090500215,0x900090500216,0x950095510217,0x950095510218,0x950095510219,0x95009551011a,0x95009551011b,0x95009551011c,0x95009551011d,0x90009050001d,0x90009050001e,0x8c008c4f001e,0x8700874e001e,0x8700874e001f,0x8200824d001f,0x7d007d4c001f,0x7800784b001f,0x7200724a001f,0x6c006c49001f,0x66006648001f,0x5f005f47001f,0x5400143c0215,0x4f00133c0214,0x4800123b0214,0x4200113b0213,0x3c000f3b0212,0x35000e3b0211,0x3100103a0310,0x26000b3a030f,0x1800053a030e,0x3a030d,0x3a030c,0x3a040c,0x3b040b,0x3b040a,0x3b0409,0x3b0408,0x3b0407,0x3c0406,0x3c0505,0x3d0504,0x3d0503,0x3e0502,0x3e0501,0x3f0500,0x3f0900,0xd000d400901,0x280027410902,0x2e002c410903,0x3e0039420904]
  | 23 => #[0x4b0046430a05,0x510049430a06,0x57004f440a06,0x5d0052440a07,0x670059450a08,0x6d005b450a09,0x760060460a0a,0x7b0063470a0a,0x800063470a0b,0x8a006c480b0c,0x93006e490b0d,0x9c00724a0b0e,0xa100724a0b0f,0xa400784b0b0f,0xac007d4c0b10,0xb1007d4c0b11,0xb400824d0b11,0xbe00874e0c12,0xc6008c4f0c13,0xcd0090500c14,0xd40095510c15,0xdf0099520d16,0xe6009d530d17,0xed00a1540d18,0xf600a9560d19,0xfd00ad570d1a,0x10100ad570e1a,0x10800b1580e1b,0x10f00b5590e1c,0x11600b85a0e1d,0x11b00bc5b0f1d,0x12200bf5c0f1e,0x12700bf5c0f1f,0x12d00c25d101f,0x12b00bf5c101f,0x12f00bf5c111f,0x12700bc5b111e,0x12600b85a111e,0x12000b85a111d,0x12100b559121d,0x11a00b158121c,0x11800ad57121c,0x11200ad57121b,0x11000a956121b,0x10a00a956121a,0x10800a955121a,0x10500b0551319,0x10300af541319,0xfb00af531318,0xf900ae521318,0xf300ad521317,0xf000ad511317,0xea00ac511316,0xe200aa501315,0xe000a94f1315,0xdb00ac4f1414,0xd900aa4e1414,0xd300a84e1413,0xca00a54d1412,0xc700a34c1412,0xc100a04c1411,0xbf009e4b1411,0xb500994a1410,0xaf00964a140f]
  | 24 => #[0xac009349140f,0xa2008d48140e,0x9d008b48150d,0x93008447150c,0x89007c46150b,0x82007746150a,0x7e007345150a,0x77006e451509,0x6c0064441508,0x60005a431507,0x580054431506,0x590055431606,0x4b0048421605,0x440041421604,0x1c001c401602,0x100010401601,0x401600,0x3f1600,0x3e1601,0x3e1703,0x3d1704,0x3d1705,0x1f001c3d1706,0x20001c3c1707,0x32002d3c1708,0x4000393c1709,0x4d00443c170a,0x58004d3c170b,0x6200563c170c,0x6400583c180c,0x6e00603c180d,0x7700683c180e,0x81006f3c180f,0x8600733d180f,0x8e007a3d1810,0x9700803d1811,0x9f00863d1812,0xa4008a3e1812,0xac008f3e1813,0xb400943e1814,0xb600973e1914,0xc1009f3f1915,0xc900a33f1916,0xd400aa401917,0xdf00b0411918,0xe600b4411919,0xe900b5421919,0xf300ba43191a,0xfc00bf44191b,0x10800c7451a1c,0x10a00c8461a1c,0x11200cb461a1d,0x11400cc471a1d,0x11600cd481a1d,0x11f00d0491a1e,0x12100d14a1a1e,0x12300d24b1a1e,0x12b00d44b1a1f,0x12d00d54c1a1f,0x13100db4d1b1f,0x13300db4e1b1f,0x13400dc4f1b1f,0x13600dd501b1f,0x13800de511b1f]
  | 25 => #[0x13a00df521b1f,0x13200dd521b1e,0x13400de531b1e,0x12f00e1531c1d,0x12800df531c1c,0x12a00e0541c1c,0x12300df541c1b,0x12100de531c1b,0x11a00dc531c1a,0x11300d9531c19,0x10c00d7531c18,0x10300d3521c17,0xfc00d0521c16,0xf500cd521c15,0xf300cb511c15,0xec00c8511c14,0xe300c3501c13,0xdd00c1501d12,0xdb00bf4f1d12,0xd400bb4f1d11,0xd200b94e1d11,0xcb00b54e1d10,0xc100ae4d1d0f,0xb800a74c1d0e,0xb100a24c1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x93008a491d0a,0x890081481d09,0x7e0078471d08,0x770072471d07,0x6c0068461d06,0x670063451d06,0x60005d451d05,0x530051441d04,0x460045431d03,0x3e003d421d03,0x370036421d02,0x381e06,0x371e07,0x361e08,0x351e09,0x351e0a,0x341e0a,0x331e0b,0x321e0c,0x311e0d,0x120009301e0e,0x350029301e0f,0x27001b2f1e0f,0x4000322f1e10,0x4a003a2e1e11,0x5400422d1e12,0x5d00492c1e13,0x6c00562c1e14,0x6600502b1e14,0x75005c2b1e15,0x7d00622a1e16,0xee00b9381d1c,0xf100bb391d1c,0xeb00b93a1d1b,0xe500b73b1d1a,0xe000b43c1d19,0xe300b73d1d19]
  | 26 => #[0xda00b23d1d18,0xde00b53e1d18,0xd500b03e1d17,0xd800b23f1d17,0xd000ad3f1d16,0xc800a83f1d15,0xcb00ab401d15,0xc300a6401d14,0xbe00a3411d13,0xb6009e411d12,0x6f0068421c09,0x660061421c08,0x5e0059421c07,0x560052421c06,0x4e004b421c05,0x3d003c411c04,0x350033411c03,0x2c002b411c02,0x110011401c01,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c04,0x3b1c05,0x3a1c06,0x391c07,0x381b08,0x381b09,0xb0006371b0a,0x361b0a,0x351b0b,0x27001e351b0c,0xf0008341b0c,0x210017331b0d,0x2d0022321b0e,0x430035321b0f,0x38002b311b0f,0x420033301b10,0x4b003a2f1b11,0x5400412e1b12,0x4b00392d1b12,0x5500402c1b13,0x5b00442b1a14,0x63004a2a1a15,0x6c0051291a16,0x740056281a17,0x6e0051271a17,0x7c005c271a18,0x770057261a18,0x7f005d251a19,0x99006d23191c,0xac007620181f,0xa8007120171f,0x9c006920171e,0xa0006d21171e,0x94006521171d,0x99006922171d,0x8c006022171c,0x91006423171c,0x84005b23171b,0x86005b24161b,0x78005224161a,0x7e005725161a,0x760052261619]
  | 27 => #[0x7c0057271619,0x740052281618,0x6c004d291617,0x7200522a1617,0x6500482a1616,0x5d00422b1615,0x6000442c1515,0x5100382c1514,0x59003f2d1514,0x51003a2e1513,0x4900342f1512,0x41002e301511,0x4a0037311511,0x430032321510,0x2f002132150f,0x38002933140f,0x30002334140e,0x13000934140d,0x35140c,0x20001636140c,0x16000e37140b,0x37140a,0x9000438140a,0x391409,0x391408,0x3a1407,0x3a1306,0x3b1306,0x3c1305,0x3c1304,0x3d1303,0x3e1302,0x3e1301,0x3f1300,0x401200,0xf000f401201,0x1b001b401202,0x260024401203,0x320030411203,0x3a0037411204,0x42003e411205,0x4a0045411206,0x490044411106,0x51004b411107,0x590051411108,0x600057411109,0x68005c41110a,0x70006241110b,0x77006741110c,0x7e006c41110d,0x82006d40110e,0x87006e40100f,0x8f0072401010,0x9100733f1011,0x9900763f1012,0x9c00773e1013,0xa3007a3e1014,0x9d00733d0f14,0xa400763d0f15,0xa700763c0f16,0xaf00793c0f17,0xab00773b0f17,0xb200793b0f18,0xaf00773a0f18]
  | 28 => #[0xb6007a3a0f19,0xaf0072390e19,0xab006f380e19,0xb30072380e1a,0xaf0070370e1a,0xb60073370e1b,0xb30070360e1b,0xba0073360e1c,0xb70071350e1c,0xb6006b340d1d,0xb30069330d1d,0xaf0067320d1d,0xb70069320d1e,0xb30067310d1e,0xb00065300d1e,0xac00632f0d1e,0xae005f2f0c1f,0xab005d2e0c1f,0xa7005a2d0c1f,0xa300582c0c1f,0x98004e2b0b1f,0x94004c2a0b1f,0x900049290b1f,0x8b0046280b1f,0x79003a280a1e,0x740036270a1e,0x690031270a1d,0x53002227091c,0x45001a27091b,0x33001027091a,0x160003270919,0x270819,0x280818,0x280817,0x290817,0x290816,0x290715,0x2a0715,0x2a0714,0x2b0714,0x2b0713,0x2c0712,0x2d0711,0x2e0711,0x2e0610,0x2f060f,0x30060f,0x30060e,0x31060d,0x32060c,0x33060b,0x34050a,0x35050a,0x350509,0x360508,0x370507,0x380506,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3c0402,0x3d0401,0x3e0400]
  | 29 => #[0x3f0400,0x240024410301,0x330033420302,0x3e003e430303,0x480048440304,0x490048440205,0x520050450206,0x580058460206,0x5b0058460207,0x62005f470208,0x690066480209,0x6b006648020a,0x70006c49020a,0x7600724a020b,0x7200724a010c,0x7800784b010c,0x7800784b010d,0x7d007d4c010e,0x7d007d4c010f,0x8200824d010f,0x8200824d0110,0x8700874e0111,0x8700874e0011,0x8700874e0012,0x8c008c4f0012,0x8c008c4f0013,0x8c008c4f0014,0x900090500014,0x900090500015,0x900090500016,0x950095510017,0x950095510018,0x950095510019,0x95009551001a,0x95009551001b,0x95009551001c,0x95009551001d,0x8b005f47021e,0x89005846021e,0x88005045021e,0x85004844021d,0x92003342031c,0x90002441031c,0x8d002441031b,0x8a002140031b,0x87002140031a,0x90002c3f041a,0x8c002c3f0419,0x88002b3e0419,0x84002b3e0418,0x80002b3d0418,0x7b002a3d0417,0x7100293c0416,0x7400323c0515,0x6e00313c0514,0x69002f3b0514,0x62002d3b0513,0x5c002b3b0512,0x5b00313b0611,0x4b00293a0610,0x4200243a060f,0x38001e3a060e,0x2c00173a060d,0x1d000d3a060c]
  | 30 => #[0x2500143a070c,0x2600163b070b,0x1300083b070a,0x3b0709,0x3b0708,0x3b0707,0x3c0706,0x3c0805,0x3d0804,0x3d0803,0x3e0802,0x3e0801,0x3f0800,0x3f0b00,0xe000e400c01,0x290028410c02,0x2f002d410c03,0x3f003c420c04,0x4d0048430c05,0x53004d430d06,0x590053440d06,0x5f0057440d07,0x6a005f450d08,0x700063450d09,0x7a006a460d0a,0x7e006d470d0a,0x840070470d0b,0x8d0075480d0c,0x8f0078480e0c,0x98007d490e0d,0xa100814a0e0e,0xa600824a0e0f,0xa900844b0e0f,0xb200864c0e10,0xb700874c0e11,0xba00884d0e11,0xc200894e0e12,0xc4008f4e0f12,0xcc00904f0f13,0xd40091500f14,0xdc0095510f15,0xe40099520f16,0xeb009d530f17,0xf600a1541018,0xff00a9561019,0x10700ad57101a,0x10e00b158101b,0x11900b559111c,0x12200bc5b111d,0x12900bf5c111e,0x12c00bf5c121e,0x13200bf5c121f,0x13400c25d121f,0x13700c25d131f,0x13500bf5c131f,0x12e00bc5b131e,0x13100bc5b141e,0x12f00b85a141e,0x12900b85a141d,0x12700b859141d,0x11f00b758141c,0x11d00b757141c,0x11700b757141b,0x11800bd56151b]
  | 31 => #[0x11100bd56151a,0x11000bd55151a,0x10900bc551519,0x10700bc541519,0xff00ba531518,0xfd00b9521518,0xf700b8521517,0xf400b7511517,0xf000ba511616,0xe700b7501615,0xe500b64f1615,0xdf00b34f1614,0xdc00b24e1614,0xd600af4e1613,0xcd00ab4d1612,0xca00a94c1612,0xc400a64c1611,0xc100a44b1611,0xb8009e4a1610,0xb2009a4a160f,0xb0009a49170f,0xa6009348170e,0x9f008e48170d,0x95008747170c,0x8b007e46170b,0x84007946170a,0x80007645170a,0x790070451709,0x6d0066441708,0x61005b431707,0x590055431706,0x4c0049421705,0x440042421804,0x100010401801,0x401800,0x3f1800,0x3e1801,0x3e1802,0x3e1803,0x3d1904,0x3d1905,0x22001e3d1906,0x23001f3c1907,0x35002f3c1908,0x43003c3c1909,0x4f00473c190a,0x5a00503c190b,0x6500593c190c,0x6f00623c190d,0x7900693c190e,0x8300723c1a0f,0x8800773d1a0f,0x91007e3d1a10,0x9a00843d1a11,0xa3008a3d1a12,0xa7008e3e1a12,0xaf00943e1a13,0xb700993e1a14,0xc300a13f1a15,0xcb00a63f1a16,0xd600ad401a17,0xe200b6411b18,0xea00ba411b19,0xed00bc421b19]
  | 32 => #[0xf700c1431b1a,0x10100c6441b1b,0x10b00cb451b1c,0x10d00cc461b1c,0x11400cf461b1d,0x11600d0471b1d,0x11800d1481b1d,0x12200d5491b1e,0x12600da4a1c1e,0x12800db4b1c1e,0x13000dd4b1c1f,0x13100de4c1c1f,0x13300df4d1c1f,0x13500e04e1c1f,0x13700e14f1c1f,0x13900e2501c1f,0x13a00e3511c1f,0x13c00e3521c1f,0x13500e2521c1e,0x13600e3531c1e,0x13100e5531d1d,0x12a00e3531d1c,0x12c00e4541d1c,0x12400e2541d1b,0x12300e1531d1b,0x11b00df531d1a,0x11400dd531d19,0x10d00da531d18,0x10400d6521d17,0xfd00d3521d16,0xf600d0521d15,0xf400ce511d15,0xed00cb511d14,0xe400c5501d13,0x94008b491e0a,0x890082481e09,0x7e0078471e08,0x770073471e07,0x6c0068461e06,0x670064451e06,0x60005e451e05,0x540052441e04,0x460045431e03,0x3e003d421e03,0x370036421e02,0x240024411e01,0x3d1e01,0x3c1e02,0x3b1e03,0x3a1e04,0x391e05,0xd900af3d1c18,0xdc00b23e1c18,0xd300ad3e1c17,0xd700b03f1c17,0xce00ab3f1c16,0xc600a63f1c15,0xca00a9401c15,0xc200a4401c14,0xbc00a1411c13,0xb4009c411c12,0xaf0099421c11,0xa70094421c10,0x9f008e421c0f]
  | 33 => #[0x970088421c0e,0x8f0082421c0d,0x87007b421c0c,0x7f0075421c0b,0x77006e421c0a,0x6e0067421b09,0x660060421b08,0x5e0059421b07,0x550052421b06,0x4d004a421b05,0x3d003b411b04,0x340033411b03,0x2c002b411b02,0x110011401b01,0x401b00,0x3f1b00,0x3e1b00,0x3e1b01,0x3d1b02,0x3d1b03,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x391a07,0x381a08,0x381a09,0x361a0a,0x351a0b,0x341a0c,0x1c0013331a0d,0x2a001e321a0e,0x31002431190f,0x3c002c301910,0x4500342f1911,0x4e003b2e1912,0x4500322d1912,0x4e003a2c1913,0x5700402b1914,0x6000472a1915,0x69004d291916,0x710053281917,0x6b004d271917,0x760055271818,0x70004f261818,0x780055251819,0x90006422181c,0xa4006c20161f,0x98006520161e,0x93006020151e,0x98006421151e,0x8c005b21151d,0x91005f22151d,0x84005722151c,0x85005623141c,0x78004d23141b,0x7d005224141b,0x70004824141a,0x75004d25141a,0x6e0049261419,0x74004e271419,0x6c0049281418,0x650044291417,0x6700452a1317]
  | 34 => #[0x58003b2a1316,0x5000352b1315,0x58003c2c1315,0x48002f2c1314,0x5100372d1314,0x4900322e1313,0x41002c2f1312,0x390026301311,0x3f002b311211,0x380026321210,0x20001232120f,0x30002033120f,0x28001a34120e,0x34120d,0x35120c,0x15000c36120c,0x3000037120b,0x37110a,0x38110a,0x391109,0x391108,0x3a1107,0x3a1106,0x3b1106,0x3c1105,0x3c1104,0x3d1103,0x3e1001,0x3f1000,0x401000,0xf000f401001,0x1b001a401002,0x250023401003,0x380035410f04,0x40003c410f05,0x480042410f06,0x4f0048410f07,0x57004e410f08,0x5e0053410f09,0x660059410f0a,0x640057410e0a,0x6b005b410e0b,0x730060410e0c,0x7a0064410e0d,0x7c0064400e0e,0x840068400e0f,0x8b006c400e10,0x8b00673f0d11,0x92006a3f0d12,0x94006a3e0d13,0x9b006d3e0d14,0x97006a3d0d14,0x9e006c3d0d15,0x9e00673c0c16,0xa400693c0c17,0xa100663b0c17,0xa800693b0c18,0xa400663a0c18,0xab00683a0c19,0xa70066390c19,0x9e005d380b19,0xa60060380b1a,0xa2005d370b1a,0xa9005f370b1b]
  | 35 => #[0xa5005d360b1b,0xac005f360b1c,0xa8005d350b1c,0xac005d340b1d,0xa20054330a1d,0x9e0052320a1d,0xa60054320a1e,0xa20052310a1e,0x9e0050300a1e,0x9a004e2f0a1e,0xa200502f0a1f,0x9600462e091f,0x9200442d091f,0x8e00422c091f,0x89003f2b091f,0x8000372b081f,0x7b00342a081f,0x76003129081f,0x71002e28081f,0x5b002128071e,0x54001d27071e,0x47001727071d,0x21000527061c,0x27061b,0x27061a,0x270619,0x270519,0x280518,0x280517,0x290517,0x290516,0x290415,0x2a0415,0x2a0414,0x2b0414,0x2b0413,0x2c0412,0x2d0411,0x2e0411,0x2e0310,0x2f030f,0x30030f,0x30030e,0x31030d,0x32030c,0x32020c,0x33020b,0x34020a,0x35020a,0x350209,0x360208,0x370207,0x380206,0x390105,0x3a0104,0x3b0103,0x3c0103,0x3c0102,0x3d0101,0x3e0100,0x3f0100,0x240024410001,0x330033420002,0x3e003e430003]
  | 36 => #[0x480048440004,0x480048440005,0x500050450006,0x580058460006,0x580058460007,0x5f005f470008,0x660066480009,0x66006648000a,0x6c006c49000a,0x7200724a000b,0x7200724a000c,0x7800784b000c,0x7800784b000d,0x7d007d4c000e,0x7d007d4c000f,0x8200824d000f,0x8200824d0010,0x90009050021d,0x90009050021e,0x90008c4f021e,0xac00874e031f,0xab00824d031f,0xaa007d4c031f,0xbd005f47051e,0xbb005846051e,0xb9005045051e,0xb3004844051d,0xba004043061d,0xb4004042061c,0xb1004041061c,0xad004041061b,0xaa004040061b,0xa6004040061a,0xa900493f071a,0xa400493f0719,0xa000483e0719,0x9b00483e0718,0x9700473d0718,0x9100463d0717,0x8700443c0716,0x86004b3c0815,0x8000493c0814,0x7b00463b0814,0x7400443b0813,0x6c00413b0812,0x6900443b0911,0x5a003b3a0910,0x5100363a090f,0x4800303a090e,0x3d00283a090d,0x30001f3a090c,0x3500243a0a0c,0x3400253b0a0b,0x26001a3b0a0a,0xe00073b0a09,0x3b0a08,0x3b0a07,0x3c0a06,0x3c0b05,0x3d0b04,0x3d0b03,0x3e0b02,0x3e0b01,0x3f0e00]
  | 37 => #[0x400e00,0x2a0029410f02,0x3a0039420f03,0x41003e420f04,0x4e004a430f05,0x55004f430f06,0x5b0055440f06,0x610059440f07,0x6d0064451008,0x82007347100a,0x88007747100b,0x91007d48100c,0x9b008349100d,0xa400884a100e,0xab008d4a110f,0xae00904b110f,0xb700944c1110,0xbd00964c1111,0xbf00974d1111,0xc8009a4e1112,0xd0009d4f1113,0xd8009e501114,0xe000a0511115,0xe200a6511215,0xeb00a7521216,0xf300a8531217,0xfb00a8541218,0x10200a9551219,0x10400a9561219,0x10f00b057131a,0x11700b158131b,0x11e00b559131c,0x12600b85a131d,0x12b00bc5b141d,0x13200bf5c141e,0x13900bf5c141f,0x13a00c25d141f,0x13d00c25d151f,0x13b00bf5c151f,0x13e00c65c161f,0x13600c65b161e,0x13500c65a161e,0x12e00c55a161d,0x12c00c559161d,0x12400c558161c,0x12500ca57171c,0x11e00ca57171b,0x11c00c956171b,0x11600c956171a,0x11400c855171a,0x10d00c7551719,0x10b00c6541719,0x10300c4531718,0x10100c3521718,0xfa00c1521717,0xf800c0511717,0xf200be511716,0xe900bb501715,0xe800bc4f1815,0xe200ba4f1814,0xdf00b84e1814,0xd900b54e1813,0xd000b04d1812,0xcd00ae4c1812]
  | 38 => #[0xc700ab4c1811,0xc400a84b1811,0xba00a24a1810,0xb4009e4a180f,0xb1009c49180f,0xa7009448180e,0xa1009148190d,0x97008947190c,0x8c008146190b,0x85007c46190a,0x81007845190a,0x7a0072451909,0x6e0068441908,0x62005d431907,0x5a0056431906,0x4c0049421905,0x450043421904,0x340033411903,0x1d001d401a02,0x110010401a01,0x3e1a01,0x3e1a02,0x3e1a03,0x3d1a03,0x3d1a04,0x3d1a05,0x2300203d1a06,0x2500213c1a07,0x3700323c1b08,0x45003e3c1b09,0x5100493c1b0a,0x5d00533c1b0b,0x67005c3c1b0c,0x7100653c1b0d,0x7b006d3c1b0e,0x8500743c1b0f,0x8a00793d1b0f,0x9300803d1b10,0x9b00863d1b11,0xa4008c3d1b12,0xa800903e1b12,0xb100963e1b13,0xb9009b3e1b14,0xbb009e3e1c14,0xda00b3401c17,0xe400b9411c18,0xec00bd411c19,0xef00bf421c19,0xf900c4431c1a,0x10300ca441c1b,0x10d00ce451c1c,0x10f00d0461c1c,0x11600d3461c1d,0x11800d4471c1d,0x11a00d5481c1d,0x12400d9491c1e,0x12800de4a1d1e,0x12a00df4b1d1e,0x13200e14b1d1f,0x13400e24c1d1f,0x13500e34d1d1f,0x13700e44e1d1f,0x13900e54f1d1f,0x13b00e6501d1f]
  | 39 => #[0x13d00e7511d1f,0x13e00e8521d1f,0x13700e6521d1e,0x13900e7531d1e,0x11600e0531e19,0x10f00dd531e18,0x10600d9521e17,0xff00d5521e16,0xf800d2521e15,0xf500d0511e15,0xee00cd511e14,0xe500c7501e13,0xde00c3501e12,0xdc00c14f1e12,0xd500bd4f1e11,0xd300bb4e1e11,0xcc00b64e1e10,0xc200b04d1e0f,0xb900a84c1e0e,0xb200a34c1e0d,0xa8009c4b1e0c,0x9e00944a1e0b,0xf200b4311c1f,0xf500b6321c1f,0xf800b8331c1f,0xef00b3331c1e,0xf200b6341c1e,0xf500b8351c1e,0xef00b6361c1d,0xf200b8371c1d,0xf400ba381c1d,0xec00b6381c1c,0xef00b8391c1c,0xe900b63a1c1b,0xe300b43b1c1a,0xde00b13c1c19,0xe100b43d1c19,0xd700ad3d1b18,0xda00af3e1b18,0xd200ab3e1b17,0xd500ad3f1b17,0xcd00a93f1b16,0xc500a43f1b15,0xc800a7401b15,0xc000a2401b14,0xbb009f411b13,0xb3009a411b12,0xae0097421b11,0xa60092421b10,0x9e008c421b0f,0x960086421b0e,0x8d007f421a0d,0x850079421a0c,0x7d0073421a0b,0x75006c421a0a,0x6d0066421a09,0x65005f421a08,0x5d0058421a07,0x550051421a06,0x4d004a421a05,0x3d003b411a04,0x340033411a03,0x2b002b411902,0x3e1900]
  | 40 => #[0x3d1902,0x3c1903,0x3b1905,0x391907,0x381808,0x381809,0x36180a,0x35180b,0x34180c,0x10000833180d,0x21001632180e,0x3a002c32180f,0x2e002031180f,0x380029301810,0x3e002c2f1711,0x4700342e1712,0x3d002a2d1712,0x4700322c1713,0x5000392b1714,0x59003f2a1715,0x620045291716,0x6a004b281717,0x630045271717,0x720051271718,0x6c004b261718,0x70004d251619,0x80005723161b,0x8d006023161c,0x88005c22161c,0x95006422161d,0x90006021161d,0x9f006720151f,0x9b006220141f,0x96005d20131f,0x8a005520131e,0x8f005921131e,0x82005121131d,0x82005022121d,0x75004722121c,0x7b004c23121c,0x6d004323121b,0x73004824121b,0x65003e24121a,0x6c004325121a,0x64003f261219,0x5f0039261119,0x560036291117,0x5e003c2a1117,0x4f00302a1116,0x46002b2b1115,0x4f00332c1115,0x3e00252c1114,0x48002e2d1114,0x3a00232e1013,0x32001d2f1012,0x280016301011,0x360022311011,0x2e001c321010,0xc000332100f,0x26001633100f,0x1d001034100e,0x340f0d,0x350f0c,0x360f0c]
  | 41 => #[0x370f0b,0x370f0a,0x380f0a,0x390f09,0x390f08,0x3a0f07,0x3a0e06,0x3b0e06,0x3c0e05,0x3c0e04,0x3d0e03,0x3e0e02,0x3e0e01,0x400d00,0xe000e400d01,0x1a0019400d02,0x230022400d03,0x30002e410d03,0x370034410d04,0x3f003a410d05,0x45003f410c06,0x4c0044410c07,0x530049410c08,0x5a004e410c09,0x610052410c0a,0x670053410b0b,0x6d0057410b0c,0x74005a410b0d,0x760059400b0e,0x7d005c400b0f,0x83005f400b10,0x85005e3f0b11,0x8200593f0a11,0x89005b3f0a12,0x8b005a3e0a13,0x91005c3e0a14,0x8d00593d0a14,0x93005b3d0a15,0x96005a3c0a16,0x9800553c0917,0x9400533b0917,0x9a00543b0918,0x9600523a0918,0x9c00543a0919,0x980052390919,0x940050380919,0x9b005138091a,0x91004837081a,0x97004937081b,0x93004736081b,0x9a004936081c,0x96004735081c,0x99004734081d,0x8c003c33071d,0x88003a32071d,0x8f003c32071e,0x8b003a31071e,0x86003830071e,0x8200362f071e,0x8900382f071f,0x7a002d2e061f,0x75002b2d061f,0x7000282c061f,0x6b00252b061f]
  | 42 => #[0x5c001c2b051f,0x5600192a051f,0x4f001629051f,0x47001228051f,0x19000228041e,0x27041e,0x27041d,0x27031c,0x27031b,0x27031a,0x27021a,0x270219,0x280218,0x280217,0x290217,0x290216,0x290115,0x2a0115,0x2a0114,0x2b0114,0x2b0113,0x2c0112,0x2d0111,0x2e0011,0x2e0010,0x2f000f,0x30000f,0x30000e,0x31000d,0x32000c,0x33000b,0x34000a,0x35000a,0x350009,0x360008,0x370007,0x380006,0x390005,0x3a0004,0x3b0003,0x3c0003,0x3c0002,0x3d0001,0x3e0000,0x8a00874e0211,0x8b00874e0212,0x8d008c4f0212,0x8e008c4f0213,0x8e008c4f0214,0x900090500214,0xa80095510317,0xa90095510318,0xaa0095510319,0xb80095510419,0xcb009050051d,0xcd009050051e,0xcc008c4f051e,0xd600824d061f,0xd4007d4c061f,0xdb00784b071f,0xd900724a071f,0xd7006c49071f,0xd5006648071f,0xd3005f47071f]
  | 43 => #[0xd7005f47081e,0xd5005846081e,0xd2005445081e,0xcc005444081d,0xd0005d43091d,0xc8005d42091c,0xc6005d41091c,0xc0005c41091b,0xbe005c40091b,0xb8005c40091a,0xba00633f0a1a,0xb400633f0a19,0xb000613e0a19,0xaa00613e0a18,0xa7005f3d0a18,0xa0005e3d0a17,0x93005e3c0b15,0x8c005c3c0b14,0x8700593b0b14,0x8000563b0b13,0x7800523b0b12,0x70004e3b0b11,0x6500493a0c10,0x5c00433a0c0f,0x52003d3a0c0e,0x4800353a0c0d,0x3c002c3a0c0c,0x3d00303b0d0b,0x3000253b0d0a,0x1f00163b0d09,0x3b0d08,0x3b0d07,0x3c0d06,0x3c0d05,0x3d0e04,0x3f1100,0x2a0029411102,0x3b0039421103,0x50004c431205,0x570052431206,0x5d0057441206,0x63005c441207,0x6e0066451208,0x75006b451209,0x80007346120a,0x84007747120a,0x8a007b47120b,0x95008448130c,0x9e008a49130d,0xa800904a130e,0xae00934a130f,0xb100964b130f,0xba009b4c1310,0xc0009d4c1311,0xc3009f4d1311,0xcb00a34e1312,0xcd00a64e1412,0xd500aa4f1413,0xde00ad501414,0xe600b0511415,0xef00b2521416,0xf700b4531417,0xff00b5541418,0x10b00bd561519]
  | 44 => #[0x11300be57151a,0x11c00be58151b,0x12400be59151c,0x13000c65b161d,0x13800c65c161e,0x14300cd5d171f,0x14100cc5c171f,0x13900cc5b171e,0x13b00d25b181e,0x13a00d25a181e,0x13300d25a181d,0x13100d159181d,0x12900d158181c,0x12700d057181c,0x12000cf57181b,0x12100d456191b,0x11a00d256191a,0x11800d255191a,0x11100d0551919,0x10f00cf541919,0x10500cb521918,0xfe00c9521917,0xfc00c8511917,0xf500c5511916,0xec00c1501915,0xea00c04f1915,0xe300bd4f1914,0xe100bb4e1914,0xdc00ba4e1a13,0xd200b54d1a12,0xd000b34c1a12,0xc900af4c1a11,0xc600ad4b1a11,0xbd00a64a1a10,0xb600a24a1a0f,0xb3009f491a0f,0xa90098481a0e,0xa20093481a0d,0x98008b471a0c,0x8d0082461a0b,0x86007d461a0a,0x820079451a0a,0x7b0074451b09,0x700069441b08,0x63005e431b07,0x5b0057431b06,0x450043421b04,0x1e001d401b02,0x3e1b02,0x3e1b03,0x3d1c04,0x700053d1c05,0x2500223d1c06,0x2700233c1c07,0x3800333c1c08,0x4600403c1c09,0x52004b3c1c0a,0x5e00553c1c0b,0x68005e3c1c0c,0x7300663c1c0d,0x7d006e3c1c0e,0x8600763c1c0f,0x8b007a3d1c0f,0x9400813d1c10]
  | 45 => #[0x9d00883d1c11,0xa6008e3d1c12,0xaa00923e1c12,0xb200983e1c13,0xbc00a03e1d14,0xdc00b5401d17,0xe600bc411d18,0xee00c0411d19,0xf000c2421d19,0xfb00c8431d1a,0x10500cd441d1b,0x10f00d2451d1c,0x11100d3461d1c,0x11900d6461d1d,0x11b00d8471d1d,0x11d00d9481d1d,0x12600dd491d1e,0x13b00e94f1e1f,0x13d00ea501e1f,0x13f00eb511e1f,0x14100ec521e1f,0x13900ea521e1e,0x13b00eb531e1e,0x13300e9531e1d,0x12c00e7531e1c,0x12e00e8541e1c,0x12600e6541e1b,0x12400e5531e1b,0x11d00e3531e1a,0xc50094291c1d,0xc900972a1c1d,0xd3009d2a1c1e,0xd600a02b1c1e,0xe300a82c1c1f,0xe600aa2d1c1f,0xea00ad2e1c1f,0xed00af2f1c1f,0xef00b1301c1f,0xf000b0311b1f,0xf300b2321b1f,0xf500b4331b1f,0xec00b0331b1e,0xef00b2341b1e,0xf200b4351b1e,0xec00b2361b1d,0xef00b4371b1d,0xf200b7381b1d,0xe900b2381b1c,0xec00b5391b1c,0xe700b33a1b1b,0xe400af3a1a1b,0xdf00ad3b1a1a,0xda00ab3c1a19,0xdd00ae3d1a19,0xd500aa3d1a18,0xd800ac3e1a18,0xd000a83e1a17,0xd300aa3f1a17,0xc600a4401a15,0xbe009f401a14,0xb8009b411913,0xb00096411912,0xab0093421911,0xa4008e421910]
  | 46 => #[0x9c008942190f,0x94008342190e,0x8c007e42190d,0x84007842190c,0x7c007242190b,0x74006b42190a,0x6c0064421809,0x64005d421808,0x5c0057421807,0x540050421806,0x4c0049421805,0x2b002b411802,0x3e1700,0x3d1702,0x3c1703,0x3b1705,0x3a1706,0x391707,0x381708,0x381709,0x36160a,0x35160b,0x34160c,0x33160d,0x15000b32160e,0x33002532160f,0x25001731160f,0x300021301610,0x3a00292f1611,0x3f002c2e1512,0x3400212d1512,0x3e00292c1513,0x4800302b1514,0x5100372a1515,0x5a003d291516,0x620043281517,0x5b003d271517,0x660044271418,0x5f003e261418,0x670043251419,0x7f005222141c,0x7b004d22131c,0x87005522131d,0x91005820121f,0x8b005220111f,0x7f004a20111e,0x7e004821101e,0x71004021101d,0x77004522101d,0x6a003c22101c,0x70004123101c,0x62003723101b,0x620036240f1b,0x53002c240f1a,0x5a0032250f1a,0x52002d260f19,0x5a0033270f19,0x53002f280f18,0x4b002a290f17,0x4d002b2a0e17,0x3b001e2a0e16,0x3200182b0e15,0x3e00222c0e15,0x2700112c0e14]
  | 47 => #[0x35001c2d0e14,0x2c00162e0e13,0x2200102f0e12,0x300d11,0x21000f310d11,0x170008320d10,0x320d0f,0x330d0f,0x340d0e,0x340d0d,0x350d0c,0x360d0c,0x370c0b,0x370c0a,0x380c0a,0x390c09,0x390c08,0x3a0c07,0x3a0c06,0x3b0b06,0x3c0b04,0x400a00,0xe000d400a01,0x180017400a02,0x22001f400a03,0x2f002c410a03,0x350032410a04,0x3c0037410a05,0x43003c410a06,0x42003a410906,0x49003e410907,0x4f0042410908,0x560046410909,0x5c004941090a,0x63004c41090b,0x69004f41090c,0x67004a41080c,0x6d004c41080d,0x6e004b40080e,0x74004c40080f,0x7a004e400810,0x7b004c3f0811,0x7700453f0711,0x7d00463f0712,0x7e00453e0713,0x8400463e0714,0x8000443d0714,0x8600453d0715,0x87003c3c0617,0x82003b3b0617,0x88003c3b0618,0x83003a3a0618,0x89003b3a0619,0x850039390619,0x800037380619,0x86003938061a,0x79002e37051a,0x7f002f37051b,0x7a002d36051b,0x80002e36051c,0x7c002d35051c,0x7d002c34051d,0x6b002133041d,0x66001f32041d]
  | 48 => #[0x6d002032041e,0x68001e31041e,0x62001c30041e,0x5c001a2f041e,0x64001c2f041f,0x49000f2e031f,0x42000d2d031f,0x39000a2c031f,0x2b021f,0x2a021f,0x29021f,0x28021f,0x28011e,0x27011e,0x27011d,0x27001d,0x27001c,0x27001b,0x27001a,0x270019,0x280018,0x280017,0x290017,0x290016,0x290015,0x2a0015,0x2a0014,0x2b0014,0x2b0013,0x2c0012,0x2d0011,0x400200,0x240024410201,0x330033420202,0x330033420203,0x3e003e430203,0x480048440204,0x5b0058460306,0x5d0058460307,0x66005f470308,0x6d0066480309,0x70006648030a,0x74006c49030a,0x7f00724a040b,0xa300874e0511,0xa700874e0512,0xa9008c4f0512,0xac008c4f0513,0xb0008c4f0514,0xb20090500514,0xb50090500515,0xc40095510617,0xc80095510618,0xcb0095510619,0xd10095510719,0xe5009050081d,0xe9009050081e,0xe7008c4f081e,0xeb00874e091e,0xf000874e091f,0xee00824d091f,0xec007d4c091f,0xf000784b0a1f,0xee00724a0a1f]
  | 49 => #[0xec006c490a1f,0xea0067480a1f,0xe80067470a1f,0xe9006f470b1e,0xe6006f460b1e,0xe4006f450b1e,0xdd006f440b1d,0xda006f430b1d,0xd70076420c1c,0xd50075410c1c,0xcf0075410c1b,0xcc0074400c1b,0xc60073400c1a,0xc300723f0c1a,0xc000783f0d19,0xbd00763e0d19,0xb600753e0d18,0xb300733d0d18,0xac00713d0d17,0xa1006c3c0d16,0x9a006a3c0d15,0x9d006e3c0e15,0x96006b3c0e14,0x9100683b0e14,0x8900643b0e13,0x8100603b0e12,0x79005b3b0e11,0x6b00513a0e10,0x64004e3a0f0f,0x5a00473a0f0e,0x50003f3a0f0d,0x4400363a0f0c,0x4200353b0f0b,0x35002b3b0f0a,0x28001f3b1009,0xe00093b1008,0x3b1007,0x3c1006,0x3c1005,0x3e1102,0x3e1101,0x2b002a411402,0x3c003a421403,0x430041421404,0x51004d431405,0x580053431406,0x5e0059441406,0x65005f441507,0x710069451508,0x7c0072461509,0x86007b47150a,0x8d007f47150b,0x97008748150c,0x9a008a49150c,0xa0008e49150d,0xaa00954a150e,0xb3009b4b150f,0xbe00a34c1610,0xc700a84d1611,0xd000ad4e1612,0xd200af4f1612,0xd800b14f1613,0xe100b5501614,0xe300b7511614]
  | 50 => #[0xea00b9511615,0xec00ba521615,0xf400c0521716,0xfc00c2531717,0xff00c4541717,0x10500c5541718,0x10700c6551718,0x10f00c8561719,0x11100c8571719,0x11800c957171a,0x11a00ca58171a,0x12000ca58171b,0x12400d059181b,0x12b00d159181c,0x12c00d15a181c,0x13500d25b181d,0x13600d35c181d,0x13d00d35c181e,0x13f00d35d181e,0x14800d95d191f,0x14900d95e191f,0x14a00df5d1a1f,0x14300df5d1a1e,0x14200de5c1a1e,0x14000de5b1a1e,0x13900de5b1a1d,0x13700dd5a1a1d,0x13100dc5a1a1c,0x12f00dc591a1c,0x12600da581a1b,0x12800de581b1b,0x11f00dc571b1a,0x11700d9561b19,0x11500d8551b19,0x10c00d5541b18,0x10300d1531b17,0xef00c7501b15,0xe800c4501b14,0xe600c24f1b14,0xdd00bd4e1b13,0xd700bb4e1c12,0xd500b94d1c12,0xcb00b34c1c11,0xc200ac4b1c10,0xbb00a74b1c0f,0xb800a54a1c0f,0xae009d491c0e,0xa70098491c0d,0x9d0090481c0c,0x99008d471c0c,0x920088471c0b,0x87007e461c0a,0x7c0075451c09,0x70006a441c08,0x690064441c07,0x5c0058431c06,0x460044421d04,0x3e1d02,0x3e1d03,0x3d1d04,0xa00083d1d05,0x2600233d1d06,0x2900253c1d07,0x3900343c1d08]
  | 51 => #[0x4700413c1d09,0x53004c3c1d0a,0x5f00563c1d0b,0x6a005f3c1d0c,0x6b00603c1e0c,0x7500693c1e0d,0x7f00713c1e0e,0x8900793c1e0f,0x9700853d1e10,0xa0008c3d1e11,0xa800923d1e12,0xac00963e1e12,0xb5009c3e1e13,0xbe00a23e1e14,0xdd00b8401e17,0xe800be411e18,0xf200c5421e19,0xfc00cb431e1a,0x10700d0441e1b,0x11100d5451e1c,0x11300d6461e1c,0x11d00db471e1d,0x11f00dc481e1d,0x12800e0491e1e,0x12a00e24a1e1e,0x12c00e34b1e1e,0x13400e54b1e1f,0x13600e64c1e1f,0x13a00eb4d1f1f,0x13800e74d1e1f,0x13900e84e1e1f,0x13c00ec4e1f1f,0x13f00ee501f1f,0x14100ef511f1f,0x14300f0521f1f,0x13b00ee521f1e,0x13d00ef531f1e,0x13500ed531f1d,0x13700ee541f1d,0x12f00ec541f1c,0x12800ea541f1b,0x12100e7541f1a,0x11900e4541f19,0x11700e3531f19,0x11000e0531f18,0x10900dd531f17,0x10000d8521f16,0xf900d4521f15,0xf000cf511f14,0xe800c9511e13,0xdf00c5501f12,0xd600bf4f1f11,0xc500b24e1e0f,0xbb00ab4d1e0e,0x97008e4a1e0a,0x82007c481e08,0x331e0c,0x25001a311d0e,0x62004d2d1d13,0x8000652b1d16,0x8c006e2b1d17,0xa0007c2a1d19,0xbe00902a1c1c,0xea00ab2f1b1f]
  | 52 => #[0xed00ae301b1f,0xed00b1371a1d,0xf000b3381a1d,0xe700af381a1c,0xea00b1391a1c,0xd100a73f1917,0xc500a1401915,0xbd009d401914,0xa80091411911,0x93008242180e,0x8b007c42180d,0x83007642180c,0x7c007042180b,0x74006a42180a,0x3c003a411704,0x330032411703,0x2b002a411702,0x3d1603,0x3c1603,0x3c1604,0x3b1605,0x391607,0x381609,0x37150a,0x36150b,0x4000035150c,0x1a000f34150d,0x26001933150e,0x3c002c33150f,0x380028311510,0x3b00272e1412,0x44002e2d1413,0x55003b2d1414,0x4d00342c1414,0x55003a2b1415,0x5d003f2a1416,0x5e003e281417,0x680044281318,0x61003f271318,0x6f0049271319,0x690044261319,0x62003e251319,0x71004925131a,0x6b004324131a,0x78004d24131b,0x73004823131b,0x80005123131c,0x7d004c21121d,0x8a005421121e,0x85005020121e,0x85004c20101f,0x79004420101e,0x72003e200f1e,0x780042210f1e,0x6b003a210f1d,0x71003e220f1d,0x630035220f1c,0x69003a230f1c,0x630034230e1c,0x5b0030240e1b,0x53002b250e1a,0x5b0031260e1a,0x4b0027260e19,0x4d0028290d18]
  | 53 => #[0x3c001d290d17,0x4600242a0d17,0x3e00202b0d16,0x2800112b0d15,0x36001b2c0d15,0x2d00152d0d14,0x23000f2e0d13,0x2f0c12,0x21000e300c12,0x300c11,0x160007310c11,0x320c10,0x320c0f,0x330c0f,0x340c0e,0x350b0d,0x350b0c,0x360b0c,0x370b0b,0x370b0a,0x380b0a,0x390b09,0x390a08,0x3a0a07,0x3a0a06,0x3b0a06,0x3c0a05,0x3c0a04,0x3d0a03,0x3e0a02,0x3e0901,0x180017400902,0x2d002b410803,0x34002f410804,0x3a0034410805,0x410038410806,0x48003f420806,0x4e0042420807,0x540045420808,0x580043420709,0x5e004542070a,0x63004642070b,0x69004742070c,0x6a004541070d,0x70004641070e,0x75004741070f,0x72003f41060f,0x77003f410610,0x7c0040410611,0x78003f400611,0x7e003f400612,0x7e003e3f0613,0x84003f3f0614,0x7d00353f0514,0x7e00353e0515,0x7e00343d0516,0x8400343d0517,0x8400343c0518,0x7b002a3c0418,0x7b00293b0419,0x7700283a0419,0x7c00293a041a,0x77002739041a,0x7d002839041b]
  | 54 => #[0x78002738041b,0x79002637041c,0x6a001c37031c,0x65001a36031c,0x6b001b36031d,0x66001a35031d,0x60001834031d,0x50000f34021e,0x4a000d33021e,0x43000b32021e,0x3c000931021e,0x43000b31021f,0x3b000930021f,0x3300062f021f,0x2f011f,0x2e011f,0x2d011f,0x2c011f,0x2b001f,0x2a001f,0x2a001e,0x29001e,0x29001d,0x28001d,0x28001c,0x28001b,0x28001a,0x290019,0x290018,0x2a0017,0x2a0016,0x2b0115,0x2c0114,0x2c0113,0x2d0112,0x2e0211,0x2f0210,0x2f020f,0x30020f,0x30020e,0x31020d,0x34030a,0x35030a,0x350309,0x360308,0x370307,0x380306,0x380406,0x400500,0x240024410501,0x330033420502,0x360033420503,0x3f003e430503,0x4a0048440504,0x550050450605,0x5f0058460606,0x68005f470607,0x6c005f470608,0x740066480609,0x7c006c49060a,0x8600724a070b,0x95007d4c070d,0xa800874e0710,0xb2008c4f0811]
  | 55 => #[0xb6008c4f0812,0xb80090500812,0xbc0090500813,0xc10090500814,0xc30095510814,0xc70095510815,0xd20099520916,0xd60099520917,0xda0099520918,0xde0099520919,0xe0009d530919,0xe5009d530a19,0xe9009d530a1a,0xee009d530a1b,0xf2009d530a1c,0xf00099520a1c,0xf50099520a1d,0xfa0099520b1d,0xfc0095510b1e,0xff0090500c1e,0x1040090500c1f,0x103008c4f0c1f,0x10100874e0c1f,0x10400824d0d1f,0x10200814c0d1f,0x10000814b0d1f,0xfe00814a0d1f,0xfc0081490d1f,0xfa0089490e1e,0xf80088480e1e,0xf60088470e1e,0xee0088460e1d,0xec0087450e1d,0xe8008d440f1c,0xe5008c430f1c,0xdf008c430f1b,0xdd008b420f1b,0xd6008a420f1a,0xd40088410f1a,0xcd0087410f19,0xca0086400f19,0xce008b401019,0xc300883f1018,0xbc00853f1017,0xb900833e1017,0xb200803e1016,0xab007d3e1015,0xa7007a3d1015,0x9f00773d1014,0xa2007b3d1114,0x9a00773d1113,0x8e006f3c1112,0x86006a3c1111,0x7d00653c1110,0x6f005a3b110f,0x6800553b120e,0x5e004e3b120d,0x5300463b120c,0x48003c3b120b,0x3b00323b120a,0x3900313c1209,0x2a00243c1208,0x1600113c1207,0x3c1306]
  | 56 => #[0x3d1305,0x3d1304,0x3e1303,0x2b002a411502,0x330031411503,0x3c003b421503,0x430041421504,0x51004e431505,0x5e005a441506,0x650060441607,0x71006a451608,0x7c0073461609,0x83007846160a,0x87007c47160a,0x8d008147160b,0x98008948160c,0x9b008c49160c,0xa1009049160d,0xab00974a160e,0xb6009f4b170f,0xbf00a54c1710,0xc800aa4d1711,0xd100b04e1712,0xd400b24f1712,0xda00b44f1713,0xe300b8501714,0xe500ba511714,0xeb00bc511715,0xfe00c7531817,0x10000c8541817,0x10700c9541818,0x10900ca551818,0x11100cd561819,0x11300cd571819,0x11a00ce57181a,0x11c00cf58181a,0x12200d058181b,0x12d00d659191c,0x12f00d75a191c,0x13500d85a191d,0x13700d85b191d,0x13900d85c191d,0x13f00d95c191e,0x14100d95d191e,0x14c00df5e1a1f,0x14400e45c1b1e,0x14200e35b1b1e,0x13b00e35b1b1d,0x13a00e25a1b1d,0x13300e15a1b1c,0x13100e0591b1c,0x11700dc551c19,0x10e00d8541c18,0x10500d4531c17,0xf100ca501c15,0xea00c6501c14,0xe700c54f1c14,0xde00bf4e1c13,0xa8009a491d0d,0x9e0091481d0c,0x9a008e471d0c,0x930089471d0b,0x88007f461d0a,0x7d0075451d09]
  | 57 => #[0x71006b441d08,0x690064441d07,0x5c0059431d06,0x3d1e04,0xd000a3d1e05,0x2700243d1e06,0x2a00263c1e07,0x3a00353c1e08,0x4800423c1e09,0x54004d3c1e0a,0x6000573c1e0b,0x11f00de471f1d,0x12100e0481f1d,0x12c00e54a1f1e,0x12e00e64b1f1e,0x13600e94b1f1f,0x13800ea4c1f1f,0x13d00ed4f1f1f,0x11f00e4541e1a,0x11800e1541e19,0x10800da531e17,0x331d0c,0x7d00622b1c16,0x8a006b2b1c17,0x9d00792a1c19,0xd000992a1b1e,0xd3009c2b1b1e,0xe100a42c1b1f,0xe400a72d1b1f,0xe700a92e1b1f,0xed00ac311a1f,0xf000ae321a1f,0xf300b0331a1f,0xea00ac331a1e,0xed00ae341a1e,0xf000b1351a1e,0xea00ae361a1d,0xe800ad39191c,0xe200ac3a191b,0xdd00aa3b191a,0xd800a83c1919,0xdb00ab3d1919,0xd300a73d1918,0xd600a93e1918,0xce00a53e1917,0xbf009c3f1815,0xc3009f401815,0xbb009a401814,0xb60098411813,0xaf0093411812,0xa7008e411811,0xaa0091421811,0xa2008c421810,0x9b008742180f,0x8a007b42170d,0x82007542170c,0x7b006f42170b,0x73006942170a,0x6b0063421709,0x63005c421708,0x5b0056421707,0x53004f421706,0x2b002a411602,0x3c1503]
  | 58 => #[0x3b1505,0x3b1506,0x3a1506,0x391507,0x391508,0x381509,0x36140b,0x20001433140e,0x2b001d32140f,0x340024311410,0x3600222e1312,0x3f00292d1313,0x600040291317,0x540034281217,0x630040281218,0x5c003a271218,0x6b0044271219,0x5d0039251219,0x76004723111c,0x70004222111c,0x7d004a22111d,0x77004621111d,0x84004e21111e,0x7f0045200f1f,0x78003f200e1f,0x6b0037200e1e,0x71003b210e1e,0x630033210e1d,0x620031220d1d,0x530027220d1c,0x5b002d230d1c,0x530029240d1b,0x4b0024250d1a,0x53002a260d1a,0x43001f260d19,0x43001f270c19,0x3b001a280c18,0x450021290c18,0x320015290c17,0x3e001d2a0c17,0x3500182b0c16,0x1b00082b0c15,0x20000a2c0b15,0x1200042d0b14,0x2e0b13,0x2f0b12,0x120004300b12,0x300b11,0x310a11,0x320a10,0x320a0f,0x330a0f,0x340a0e,0x350a0d,0x350a0c,0x360a0c,0x370a0b,0x37090a,0x38090a,0x390909,0x390908,0x3a0907,0x3a0906,0x3b0906]
  | 59 => #[0x3c0905,0x3c0804,0x400700,0xd000c400701,0x160015400702,0x2d002a410703,0x33002e410704,0x390032410705,0x3f0036410706,0x460039420606,0x4b003b420607,0x50003c420608,0x56003d420609,0x5b003e42060a,0x61003f42060b,0x66003f42060c,0x63003642050c,0x63003641050d,0x68003641050e,0x6d003641050f,0x720036410510,0x770036410511,0x6d002c400411,0x72002c400412,0x71002b3f0413,0x76002b3f0414,0x76002b3e0415,0x76002a3d0416,0x7000203d0317,0x7000203c0318,0x6f001f3b0319,0x5a00133a0219,0x5e00143a021a,0x59001339021a,0x5d001339021b,0x58001238021b,0x57001137021c,0x51001036021c,0x56001136021d,0x2c000435011d,0x22000234011d,0x2a000334011e,0x1e000233011e,0xa000032011e,0x31011e,0x31001f,0x30001f,0x2f001f,0x2e001f,0x2d001f,0x2c001f,0x28011b,0x28011a,0x290119,0x290118,0x290218,0x2a0217,0x2a0216,0x2a0215,0x2b0215,0x2b0214,0x2c0214,0x2c0213,0x2c0312]
  | 60 => #[0x2d0312,0x2d0311,0x2e0311,0x2f0310,0x30040f,0x30040e,0x31040d,0x32040c,0x33040b,0x34040a,0x35040a,0x350409,0x390505,0x3a0504,0x3b0503,0x3c0603,0x3c0602,0x3d0601,0x3e0600,0x330033420702,0x370034420703,0x40003e430703,0x4b0048440704,0x560050450705,0x5a0050450706,0x600058460706,0x69005f470707,0x6d005f470708,0x9000784b080c,0x98007d4c080d,0x9e007d4c090e,0xa600824d090f,0xad00874e0910,0xb200874e0911,0xb4008c4f0911,0xbb0090500912,0xc30090500a13,0xc70090500a14,0xca0095510a14,0xda0099520a17,0xde0099520a18,0xe70099520b19,0xe9009d530b19,0xee009d530b1a,0xf2009d530b1b,0xf6009d530c1b,0xfb009d530c1c,0xf90099520c1c,0xfe0099520c1d,0x1060095510d1e,0x1040090500d1e,0x1090090500d1f,0x107008c4f0d1f,0x10a00894e0e1f,0x10800894d0e1f,0x10600894c0e1f,0x10400894b0e1f,0x10600914a0f1f,0x1040091490f1f,0xfe0090490f1e,0xfc0090480f1e,0xfa0090470f1e,0xf2008f460f1d,0xf6009646101d]
  | 61 => #[0xf4009545101d,0xeb009444101c,0xe9009343101c,0xe2009243101b,0xe0009142101b,0xd9009042101a,0xda009441111a,0xd30092411119,0xd10091401119,0xc6008d3f1118,0xbf008a3f1117,0xbc00883e1117,0xb400853e1116,0xb000853e1215,0x9c007a3d1213,0x9000723c1212,0x88006d3c1211,0x7f00673c1210,0x73005f3b130f,0x6900583b130e,0x6000503b130d,0x5500483b130c,0x4a003f3b130b,0x3d00343b130a,0x1b00163c1407,0x3c1406,0x3d1405,0x3d1404,0x3d1403,0x401300,0x690063451407,0x700068451408,0x7b0071461409,0x90008348150b,0xa400914a150d,0xb6009d4c150f,0xbc00a04c1510,0xc900aa4e1611,0xdb00b3501613,0xf400bd531616,0xfd00bf541617,0x10900c7561718,0x12200cb59171b,0x12a00cc5a171c,0x13200cc5b171d,0x14500d35d181f,0x14700d35e181f,0x13e00d85b191e,0x13600dc591a1d,0x12d00db581a1c,0x12400d9571a1b,0x11c00d7561a1a,0x11300d4551a19,0x11100d3541a19,0xf800cc511b16,0xe400c04e1b14,0xd400b74d1b12,0xd100b54c1b12,0xca00b14c1b11,0xc800ae4b1b11,0xbe00a84a1b10,0xb700a34a1b0f,0xb400a1491b0f,0xad009c491b0e]
  | 62 => #[0xa40095481c0d,0x8f0084461c0b,0x83007b451c0a,0x450044421c04,0x1e001d401c02,0x3f1c01,0x3e1c02,0x3e1c03,0xe000c3e1d04,0x3600323d1d07,0x44003f3d1d08,0x5000493d1d09,0x5b00533d1d0a,0x66005c3d1d0b,0x7000653d1d0c,0x79006d3d1d0d,0x8300753d1d0e,0x8c007c3d1d0f,0x9100803e1d0f,0x9a00873e1d10,0xa2008e3e1d11,0xaf00983f1d12,0xb7009d3f1d13,0xc000a33f1d14,0xce00ae411d15,0xd600b2411d16,0xde00b7411d17,0xe000b9421d17,0xe800be421d18,0xeb00c0431d18,0xf300c4431d19,0xf500c5441d19,0xff00cb451d1a,0x10100ce451e1a,0x10b00d3461e1b,0x11500d8471e1c,0x11700d9481e1c,0x12100de491e1d,0x12200df4a1e1d,0x12e00e44c1e1e,0x13000e54d1e1e,0x14200ed531e1f,0x13c00ec541e1e,0x13500ea541e1d,0x13700eb551e1d,0x12f00e9551e1c,0x12800e7551e1b,0x12100e5551e1a,0x11a00e3551e19,0x11100df541e18,0x10a00dc541e17,0x10100d7531e16,0xfa00d4531e15,0xf100cf521e14,0xe100c5511e12,0xd800bf501e11,0xce00b94f1e10,0xab009f4c1e0c,0x97008e4a1d0a,0x82007c481d08,0x12000a321d0d,0x200016311c0e,0x5f004a2d1c13,0x6e00572d1c14]
  | 63 => #[0x75005c2c1c15,0x8200662c1c16,0x9600752b1c18,0xa1007d2b1c19,0xac00852b1c1a,0xb7008c2b1c1b,0xb500892b1b1b,0xbf00902b1b1c,0xc900962b1b1d,0xcd00992c1b1d,0xd7009f2c1b1e,0xda00a12d1b1e,0xea00aa301a1f,0xf600b2341a1f,0xf800b5351a1f,0xf300b3361a1e,0xf500b5371a1e,0xf300b137191e,0xed00af38191d,0xf000b139191d,0xf300b33a191d,0xea00b03a191c,0xed00b23b191c,0xe800b03c191b,0xe300af3d191a,0xde00ad3e1919,0xe100b03f1919,0xd700a83f1818,0xd200a7401817,0xcd00a5411816,0xc600a1411815,0xc1009f421814,0xb9009b421813,0xb20096421812,0xac0092431711,0xa4008d431710,0x9d008843170f,0x95008343170e,0x8e007e43170d,0x86007943170c,0x7f007343170b,0x77006d43170a,0x700067431709,0x680061431708,0x60005b431607,0x53004f421606,0x3e1500,0x3d1502,0x381408,0x381409,0x36140a,0x34140c,0x33140d,0x18000c31140f,0x1f0011301310,0x2c001a2f1311,0x2800162d1312,0x3e00272b1314,0x48002e2a1315,0x4b002f291216,0x5c003b291217,0x60003824111a,0x68003d23111b,0x6a0038220e1d]
  | 64 => #[0x620032240d1c,0x5b002e250d1b,0x4c0025280c19,0x4700242b0c17,0x2b00102b0b16,0x3000152d0b15,0x2800102e0b14,0x1f000b2f0b13,0x310b11,0x130005320a11,0x330a10,0x340a0f,0x350a0e,0x370a0c,0x39090a,0x3a0908,0x1f001d400703,0x3e0033410606,0x440036410607,0x4a0038410608,0x50003a410609,0x56003b41060a,0x5b003c41060b,0x61003d41060c,0x5e003541050c,0x63003540050e,0x69003540050f,0x6e0035400510,0x6e00343f0511,0x68002b3f0411,0x6d002b3f0412,0x6c002a3e0413,0x71002b3e0414,0x6c00293d0414,0x71002a3d0415,0x6c00283c0415,0x6b001f3c0317,0x66001e3b0317,0x6b001f3b0318,0x66001d3a0318,0x65001d390319,0x540012390219,0x53001138021a,0x4d001037021a,0x52001037021b,0x4c000f36021b,0x4b000e35021c,0x44000c34021c,0x4a000e34021d,0x12000033011d,0x32011d,0x30011e,0x2f011e,0x29001f,0x28001e,0x27001e,0x280019,0x2e0210,0xaf00874e0811,0xba008c4f0813,0xc50090500815,0xcf0095510916,0xd40095510917,0xd80095510918]
  | 65 => #[0xdc0095510919,0xe30099520a19,0xe70099520a1a,0xe50095510a1a,0xea0095510a1b,0xee0095510a1c,0xf30095510a1d,0xf80095510b1d,0xf60090500b1d,0xfb0090500b1e,0xf9008c4f0b1e,0xfc00874e0b1f,0xff00824d0c1f,0xfd007d4c0c1f,0xfb00784b0c1f,0xfa0081480d1f,0xf80080470d1f,0xf20080470d1e,0xf40088460e1e,0xf20087450e1e,0xea0087440e1d,0xe80086430e1d,0xdf0085420e1c,0xe3008c420f1c,0xe1008b410f1c,0xda008a410f1b,0xd80089400f1b,0xd10087400f1a,0xce00863f0f1a,0xc700843f0f19,0xc400823e0f19,0xc000853e1018,0xbd00833d1018,0xb500813d1017,0xaa007b3c1016,0xa300773c1015,0x9b00743c1014,0x9700703b1014,0x9100703b1113,0x89006b3b1112,0x8100653b1111,0x72005b3a1110,0x6900543a110f,0x5f004d3a110e,0x5400453a110d,0x49003b3a110c,0x4b003e3a120c,0x2c00243b1209,0x1700113b1208,0x3b1207,0x3c1206]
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
  k < 4211 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4128 : ∀ i : Fin 32, validPacked (4128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4160 : ∀ i : Fin 32, validPacked (4160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4192 : ∀ i : Fin 19, validPacked (4192+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4211) : validPacked i := by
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
  by_cases h4128 : i < 4160
  · have hh := validCert_4128 ⟨i-4128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4160 : i < 4192
  · have hh := validCert_4160 ⟨i-4160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4192 ⟨i-4192,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,32,0,24⟩
def refs0 : Array ℕ := #[0xf000e000d000c000b000a0009000800070006000500040003000200010000,0x1c001b001a001a001900180018001700160015001400130012001100100010,0x250024002400240023002300220022002100210020001f001f001e001e001d,0x2b002b002b002b002b002a002a002a00290028002800270027002600250025,0x32003100310030002f002f002f002f002e002d002d002d002d002d002c002c,0x3f003e003d003c003b003a003a003900380037003600350034003300330032,0x4e004e004d004c004b004a0049004800470046004500440043004200410040,0x5c005b005a005900580058005700560055005500540053005200510050004f,0x680067006700660065006400630063006200610060005f005e005d005c005c,0x74007400730073007200710070006f006f006e006d006c006b006a00690069,0x7e007d007c007c007b007b007a007a00790079007800770077007600760075,0x880087008600860086008500850084008300820082008100810080007f007f,0x8e008e008e008d008d008c008c008c008b008a008a008a0089008900880088,0x98009700970096009600950095009400930093009200910090008f008f008e,0xa500a500a400a300a200a200a100a0009f009e009d009c009b009b009a0099,0xb400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a700a6,0xc200c100c000bf00be00bd00bc00bc00bb00ba00b900b800b700b600b500b4,0xce00ce00cd00cc00cb00ca00ca00c900c900c800c700c600c500c400c300c3,0xd700d600d600d500d400d400d300d300d200d200d200d100d100d000d000cf,0xde00dd00dd00dc00dc00db00db00db00da00da00da00d900d900d800d800d8,0xe700e700e600e500e500e400e400e300e200e100e100e000e000df00df00de,0xf300f200f100f000ef00ee00ed00ed00ec00ec00eb00eb00ea00ea00e900e8,0xfe00fe00fd00fc00fb00fb00fa00f900f900f800f800f700f600f600f500f4,0x10b010a010901080107010701060105010401040103010201010100010000ff,0x1190118011701160115011401130113011201110110010f010e010d010c010b,0x127012701260125012401230122012101210120011f011e011d011c011b011a,0x13301320132013101300130012f012f012e012e012d012c012b012a01290128,0x138013801380138013801370137013701360136013601360135013401340134,0x13b013b013b013a013901390139013901380138013801380138013801380138,0x1480147014601450145014401430143014201410140013f013e013d013d013c,0x1570156015501540153015201510150014f014e014e014d014c014b014a0149,0x1650165016401630162016201610160015f015e015d015c015b015a01590158,0x172017101710170016f016e016d016d016c016b016a01690168016701660165,0x17d017d017c017b017a01790179017801780177017601760175017401730173,0x18c018b018b018a0189018801870186018501840183018201810180017f017e,0x19801970196019501950194019401930192019101910190018f018e018d018d,0x19e019e019e019d019d019c019c019c019b019a019a019a0199019901980198,0x1a701a601a501a401a301a201a201a201a101a101a001a0019f019f019f019e,0x1b501b501b401b301b201b101b001af01ae01ad01ad01ac01ab01aa01a901a8,0x1c501c401c301c201c101c001bf01be01bd01bc01bb01ba01b901b801b701b6,0x1d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c901c801c701c6,0x1e301e301e201e101e001df01de01dd01dd01dc01db01da01d901d801d701d6,0x1eb01ea01ea01ea01e901e901e801e801e701e701e701e601e601e501e501e4,0x1f501f401f401f301f301f301f201f101f001ef01ef01ef01ee01ed01ed01ec,0x1ff01fe01fe01fd01fd01fc01fc01fb01fa01f901f901f801f801f701f701f6,0x20b020a020a02090208020702060206020502040203020202010200020001ff,0x2160216021502140213021302120211021102100210020f020e020d020c020c,0x2210220021f021f021e021d021c021c021b021a0219021802180217]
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

def localPhase1 : Phase := ⟨128,32,24,24⟩
def refs1 : Array ℕ := #[0x2310230022f022e022d022c022b022a02290228022702260225022402230222,0x23e023d023c023c023b023a023a023902380237023602350234023302320232,0x3102460246024602450245024402440243024302420241024102400240023f,0x24b024b024b024b024b024a024a024a024902480248002f002f024700310031,0x252025102510250024f024f024f024e024d024d024d024d024d024d024c024c,0x260025f025e025d025c025b025b025a02590258025702560255025402540253,0x26f026f026e026d026c026b026a026902680267026602650264026302620261,0x27d027c027b027a027902790278027702760276027502740273027202710270,0x28902880288028702860285028402840283028202810280027f027e027d027d,0x29602960295029402930292029102900290028f028e028d028c028b028a028a,0x2a102a0029f029f029e029e029d029d029c029b029a02990299029802980297,0x2ab02aa02a902a902a902a802a802a702a602a502a502a402a402a302a202a2,0x2b202b202b202b102b102b002b002b002af02ae02ae02ae02ad02ad02ac02ab,0x2bc02bb02bb02ba02b902b802b802b802b702b702b602b502b402b302b302b2,0x2ca02ca02c902c802c702c602c502c402c302c202c102c002bf02bf02be02bd,0x2d902d802d702d602d502d402d302d202d102d002cf02ce02cd02cc02cc02cb,0x2e702e602e502e402e302e202e102e102e002df02de02dd02dc02db02da02d9,0x2ef02ef0126012501240123012302ee02ee02ed02ec02eb02ea02e902e802e8,0xd700d600d600d602f502f502f402f402f302f302f302f202f202f102f102f0,0x2f902f802f802f702f702f602f600db00da00da00da00d900d900d800d800d8,0x302030203010300030002ff02ff02fe02fd02fc02fc02fb02fb02fa02fa02f9,0xf300f200f100f000ef00ee00ed00ed00ec00ec00eb00eb00ea00ea00e90303,0xfe00fe00fd00fc00fb00fb00fa00f900f900f800f800f700f600f600f500f4,0x304010a010901080107010701060105010401040103010201010100010000ff,0x31203110310030f030e030d030c030c030b030a030903080307030603050304,0x127012701260125012401230122012101210319031803170316031503140313,0x13c013d013d0320031f031f031e031e031d031d031c031b031a012a01290128,0x32103210321032103210138013801380139013901390139013a013b013b013b,0x324032403240323032203220322032203210321032103210321032103210321,0x33203310330032f032e032d032c032c032b032a032903280327032603260325,0x3410340033f033e033d033c033b033a03390338033803370336033503340333,0x34f034f034e034d034c034c034b034a03490348034703460345034403430342,0x35c035b035b035a03590358035703570356035503540353035203510350034f,0x366036603650294029303640364036303630362036103610360035f035e035d,0x375037403740373037203710370036f036e036d036c036b036a036903680367,0x380037f037f037e037e037d037d037c037b037a037a03790378037703760376,0x386038603860385038503840384038403830382038203820381038103800380,0x38e038d038c038b038b038a038a038a03890389038803880387038703870386,0x39d039c039b039a03990398039703960395039403940393039203910390038f,0x3ac03ab03aa03a903a803a703a603a503a403a403a303a203a103a0039f039e,0x3bb03ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac,0x3c603c6023c03c5023b03c4023a03c303c303c203c103c003bf03be03bd03bc,0x3ce03cd03cd03cd03cc03cc03cb03cb03ca03ca03ca03c903c903c803c803c7,0x3d703d603d603d503d503d503d403d403d303d203d203d203d103d003d003cf,0x3e103e003e003df03df03de03de03dd03dc03db03db03da03da03d903d903d8,0x3ed03ec03ec03eb03ea03e903e803e803e703e603e503e403e303e203e203e1,0x2160216021502140213021302120211021102100210020f020e020d020c020c,0x222022203f803f703f603f603f503f403f303f303f203f103f003ef03ef03ee]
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

def localPhase2 : Phase := ⟨128,32,48,24⟩
def refs2 : Array ℕ := #[0x4080407040604050404040304020401040003ff03fe03fd03fc03fb03fa03f9,0x412041101e201e201e001de01de0410040f040e040d040c040b040a04090409,0x41b041a041a041a041904190418041804170417041604150415041404140413,0x41f041f041f041f041f041e041e041e041d041d041d024f024f041c0251041b,0x42604250425042404230423042204220421042104210421042104210420041f,0x433043204310430042f042e042e042d042c042b042a04290428042704270426,0x442044204410440043f043e043d043c043b043a043904380437043604350434,0x450044f044e044d044c044c044b044a04490449044804470446044504440443,0x45c045b045b045a045904580457045704560455045404530452045104500450,0x4660466017b017b017a0465046404630463046204610460045f045e045d045d,0x4710470046f046f046e046e046d046c046b046b046a04690469046804680467,0x47b047a04790479047904780478047704760475047504740474047304720472,0x4810481048104800480047f047f047f047e047d047d047d047c047c047b047b,0x48a048904890488048804870487048704860486048504840483048204820481,0x497049704960495049404940493049204910490048f048e048d048d048c048b,0x30404a504a404a304a204a104a0049f049e049d049c049b049a049904990498,0x4b104b004af04ae04ad04ac04ab04ab04aa04a904a8030904a704a603050304,0x2ef02ef0126012501240123012302ee02ee02ed02ec04b504b404b304b204b2,0x4bc04bb04bb04bb04ba04ba04b904b904b804b804b804b704b704b604b602f0,0x2f902f802f802f702f702f602f602f604bf04bf04bf04be04be04bd04bd04bd,0x302030203010300030002ff02ff02fe02fd02fc02fc02fb02fb02fa02fa02f9,0xf300f200f100f000ef00ee00ed00ed00ec00ec00eb00eb00ea00ea00e90303,0x4c504c504c404c304c204c204c104c004c000f800f800f700f600f600f500f4,0x30404a504d004cf04ce04ce04cd04cc04cb04cb04ca04c904c804c704c704c6,0x4d504d404d304d204d1030d030c030c030b030a030903080307030603050304,0x4df04df00cd00cc00cb00ca04de04dd04dd04dc04db04da04d904d804d704d6,0x4e704e604e6013e013f013f0141014104e504e5014304e404e304e204e104e0,0x4ea04ea04ea04ea04ea04ea04ea04ea04e904e904e90322032304e804e804e8,0x4ee04ee04ee04ed04ec04ec04ec04ec04eb04eb04eb04eb04ea04ea04ea04ea,0x4fb04fa04f904f804f804f704f604f604f504f404f304f204f104f004f004ef,0x50a0509050805070506050505040503050205010501050004ff04fe04fd04fc,0x5170517051605150454045405140513051205110510050f050e050d050c050b,0x523052205210520051f051e051d051d051c051b044c051a044d051905180517,0x52d052d052c00730072052b052b052a05290528052705270526052505240524,0x53c053b053b053a0539053805370536053505340533053205310530052f052e,0x54805470546054505450544054405430542054105410540053f053e053d053d,0x54e054e054e054d054d054c054c054c054b054a054a054a0549054905480548,0x55805570556055505550554055405540553055205510551055005500550054f,0x5660566056505640563056205610560055f055e055e055d055c055b055a0559,0x57505740573057205710570056f056e056d056d056c056b056a056905680567,0x58205810580057f057e057d057c057b057a0579057803fe0577057603fa0575,0x58e058d001a058c0019058b0018058a058a0589058805870586058505840583,0x59605950595059505940594059305930592059205920591059105900590058f,0x59e059d059d059c059c059c059b059b059a0599059905990598059705970597,0x3e103e003e003df03df03de03de03dd05a205a105a105a005a0059f059f059e,0x20b020a020a0209020802070206020603e703e603e503e403e303e203e203e1,0x5ae05ad05ac05ab05aa05aa05a905a805a805a705a705a605a505a405a305a3,0x3f905ba05b905b805b705b705b605b505b405b405b305b205b105b005b005af]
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

def localPhase3 : Phase := ⟨128,32,72,24⟩
def refs3 : Array ℕ := #[0x5c805c705c605c505c405c305c205c105c005bf03b005be05bd05bc03ad05bb,0x5d405d405d305d305d205d105d105d005cf05ce05cd05cc05cb05ca05c905c9,0x5dd05dc05dc05dc05db05db05da05d905d805d8025a05d705d705d605d605d5,0x5e105e105e105e105e105e005e005e005df05df05df0423042305de05dd05dd,0x5e705e605e605e505e405e405e405e405e305e305e305e305e205e205e105e1,0x5f405f305f205f105f005ef05ef05ee05ed05ec05eb05ea05e905e805e805e7,0x603060306020601060005ff05fe05fd05fc05fb05fa05f905f805f705f605f5,0x6110610060f060e03540354060d060c060b060a060906080607060606050604,0x61b061a061a0619061806170616061606150614034c0613034d061206110611,0x62906290628062706260625062406230623062206210620061f061e061d061c,0x63306320631063106300630062f062f062e062e062d062c062c062b062b062a,0x63d063c063b063b063b063a063a063906380637063706360636063506340634,0x64306430643064206420641064106410640063f063f063f063e063e063d063d,0x64c064b064b064a064a06490649064906480648064706460645064406440643,0x65906590658065706560656065506540653065206510650064f064f064e064d,0x30404a504a4066506640663066206610660065f065e065d065c065b065b065a,0x66c066b066a066906680667066604ab04aa04a904a8030904a704a603050304,0x67806780677067606750674067406730673067206710670066f066e066d066d,0x4bc04bb04bb04bb04ba04ba04b904b904b804b804b804b704b704b604b60679,0x2f902f802f802f702f702f602f602f604bf04bf04bf04be04be04bd04bd04bd,0xe7030203010300030002ff02ff02fe02fd02fc02fc02fb02fb02fa02fa02f9,0x6840683068206810680067f067e067e067d067d067c067c067b067b067a00e8,0x4c504c504c404c304c204c204c104c004c00689068906880687068706860685,0x2d902d80692069106900690068f068e068d068d068c068b068a04c704c704c6,0x69e069d069c069b069a0699069806980697069602dd06950694069302da02d9,0x6ab06ab06aa014b06a906a806a706a606a606a506a406a306a206a106a0069f,0x4ef04f004f006b203280328032a032a06b106b1032c06b006af06ae06ad06ac,0x6b306b306b306b306b304eb04eb04eb04ec04ec04ec04ec04ed04ee04ee04ee,0x6b706b706b706b606b506b506b506b506b406b306b306b306b306b306b306b3,0x6c406c306c206c106c106c006bf06bf06be06bd06bc06bb06ba06b906b906b8,0x6d306d206d106d006cf06ce06cd06cc06cb06ca06ca06c906c806c706c606c5,0x6e106e106e006df06de06de06dd06dc06db06da06d906d806d706d606d506d4,0x6ef06ee06ee06ed06ec06eb06ea06e906e806e706e606e506e406e306e2027d,0x6fa06fa06f906f806f706f606f606f506f506f406f306f306f206f106f006f0,0x709070807080707070607050704070307020701070006ff06fe06fd06fc06fb,0x7140713071307120712071107110710070f070e070e070d070c070b070a070a,0x71a071a071a0719071907180718071807170716071607160715071507140714,0x7230722072107200720071f071f071e071d071d071c071c071b071b071b071a,0x73107310730072f072e072d072c072b072a0729072907280727072607250724,0x740073f073e073d073c073b073a073907380738073707360735073407330732,0x74d074c074b074a074907480747074607450744074302270742074102230740,0x75c075c075b075a0759075807570756075507540753075207510750074f074e,0x7640763076307630762076207610761076007600760075f075f075e075e075d,0x59e059d059d059c059c059c059b059b059a0599059905990598059705970597,0x1ff076807680767076707660766076503dc03db03db03da03da03d903d903d8,0x77407730773077207710770076f076f076e076d076c076b076a0769076901ff,0x780077f077e077d077c077c077b077a077a0779077907780777077607750775,0x5bb078c078b078a078907890788078707860786078507840783078207820781]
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

def localPhase4 : Phase := ⟨128,32,96,24⟩
def refs4 : Array ℕ := #[0x79a07990798079707960795079407930792079101ca0790078f078e01c7078d,0x7a807a807a707a707a607a507a407a307a207a107a0079f079e079d079c079b,0x5e607af07af07af07ae07ae07ad07ad07ac07ac042d07ab07ab07aa07aa07a9,0x7b407b407b407b407b407b307b307b307b207b107b105e405e407b005e605e6,0x7bb07ba07ba07b907b807b807b707b707b607b607b607b607b607b607b507b5,0x7c807c707c607c507c407c307c307c207c107c007bf07be07bd07bc07bc07bb,0x7d707d707d607d507d407d307d207d107d007cf07ce07cd07cc07cb07ca07c9,0x7e307e207e10168016a016a07e007df07de07de07dd07dc07db07da07d907d8,0x7ee07ed07ed07ec07eb07ea07e907e907e807e7016207e607e507e407e307e3,0x7fa07fa07f907f907f807f707f607f507f507f407f307f207f107f007ef07ef,0x804080308020802080108010800080007ff07ff07fe07fd07fd07fc07fc07fb,0x80e080d080c080c080c080b080b080a08090808080808070807080608050805,0x81408140814081308130812081208120811081008100810080f080f080e080e,0x81d081c081c081b081b081a081a081a08190819081808170816081508150814,0x6590659065806570656065606550654065306520651082108200820081f081e,0x10b010a082d082c082b082a082908280827082608250824082308220822065a,0x66c066b066a066906680667066606660832083108300110082f082e010c010b,0x67806780677067606750674067406730673067206710670066f066e066d066d,0x4bc04bb04bb04bb04ba04ba04b904b904b804b804b804b704b704b604b60679,0xde00dd00dd00dc00dc00db00db00db00da04bf04bf04be04be04bd04bd04bd,0xe700e700e600e500e500e400e400e300e200e100e100e000e000df00df00de,0x8370836083508340833067f067e067e067d067d067c067c067b067b067a00e8,0x842084208410840083f083f083e083d083d083c083c083b083a083a08390838,0x84f084e084d084c084b084b084a084908480848084708460845084408440843,0x85c085b0159085a08590858085708570856085508540853085208510850084f,0x8670867086603350865086408630862086208610860033c085f085e085d0156,0x6b8086e086e04f104f204f204f404f4086d086d04f6086c086b086a08690868,0x86f086f086f06b406b406b406b406b406b506b506b506b506b606b706b706b7,0x8730873087308720871087108710870086f086f086f086f086f086f086f086f,0x880087f087e087d087d087c087b087b087a0879087808770876087508750874,0x88f088e088d088c088b088a0889088808870886088608850884088308820881,0x89c089c089b005e089a089a0899089808970896089508940893089208910890,0x8a908a808a708a608a508a408a308a308a208a1005808a0089f089e089d089c,0x8b408b408b308b208b108b008b008af08af08ae08ad08ad08ac08ab08aa08aa,0x8c308c208c208c108c008bf08be08bd08bc08bb08ba08b908b808b708b608b5,0x8ce08cd08cd08cc08cc08cb08cb08ca08c908c808c808c708c608c508c408c4,0x8d508d508d508d408d408d308d308d308d208d108d108d108d008d008cf08ce,0x8de08dd08dc08db08db08da08da08d908d808d808d708d708d608d608d608d5,0x8ed08ec08eb08ea08e908e808e708e608e508e408e408e308e208e108e008df,0x8fc08fb08fa08f908f808f708f608f508f408f408f308f208f108f008ef08ee,0x90909080907090609050904090309020901090008ff000508fe08fd00010000,0x75c075c075b075a075907580757075607560910090f090e090d090c090b090a,0x5960595059505950594059405930593076007600760075f075f075e075e075d,0x1f609160916091509150915091403d403d30913091309130912091109110911,0x91b091a091a0919091909180918091701fa01f901f901f801f801f701f701f6,0x927092609260925092409230922092209210920091f091e091d091c091c091b,0x933093209310930092f092f092e092d092d092c092c092b092a092909280928,0x78d078d093e093d093c093c093b093a09390939093809370936093509350934]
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

def localPhase5 : Phase := ⟨128,32,120,24⟩
def refs5 : Array ℕ := #[0x94a094902710273094809470946094509440943094200580941005a0940093f,0x957095609550955095409530953095209510950094f094e094d094c094b094b,0x960095f095f095f095e095e095d095d095c095c095b095a095a095909590958,0x965096509650964096409630963096309620962096207b807b8096109600960,0x96b096a096a0969096809680968096809670966096609660966096609650965,0x978097709760975097409730973097209710970096f096e096d096c096c096b,0x98709870986098509840983098209810980097f097e097d097c097b097a0979,0xb400b309930992099109910990098f098e098e098d098c098b098a09890988,0x99f099e099e099d099c099b099a099a09990998099709960995099400b400b4,0x838083809ab09aa09a909a809a709a609a609a509a409a309a209a109a009a0,0x9b409b309b209b209b109b109b009b009af09af09ae09ad09ad09ac09ac0837,0x9be09bd09bc09bc09bc09bb09bb09ba09b909b809b809b709b709b609b509b5,0x8140814081409c309c309c209c209c209c109c009c009c009bf09bf09be09be,0x9c709c609c609c509c509c409c4081a08190819081808170816081508150814,0x9d409d409d309d209d109d109d009cf09ce09cd09cc09cb09ca09ca09c909c8,0x10b010a082d082c082b082a08290828082708260825082408230822082209d5,0x66c066b066a066906680667066606660832083108300110082f082e010c010b,0x2ef06780677067606750674067406730673067206710670066f066e066d066d,0xd700d600d600d602f502f502f402f402f302f302f302f202f202f102f102f0,0xde00dd00dd00dc00dc00db00db00db00da00da00da00d900d900d800d800d8,0x9dd09dd09dc09db09db09da09da09d909d809d709d709d609d600df00df00de,0x9e909e809e709e609e509e409e309e309e209e209e109e109e009e009df09de,0x9f409f409f309f209f109f109f009ef09ef09ee09ee09ed09ec09ec09eb09ea,0x1650166016709fe09fd09fd09fc09fb09fa09fa09f909f809f709f609f609f5,0xa070a0603430a050a040a03015e015e0a0201610a0101620a00016409ff0165,0xa130a130a1204fe0a110a100a0f0a0e0a0e0a0d0a0c0a0b0a0a0a090a080340,0xa1d0a1c0a1c0a1b0a1a0a1a06bd06bd0a190a1906bf0a180a170a160a150a14,0xa200a200a200a200a200a1f0a1f0a1f08710871087108710872087308730a1e,0xa240a240a240a230a220a220a220a220a210a210a200a200a200a200a200a20,0xa300a2f0a2e01a301a301a20a2d0a2c0a2b0a2a0a290a280a270a260a260a25,0xa3f0a3e0a3d0a3c0a3b0a3a0a390a380a370a360a360a350a340a330a320a31,0x1c5093f0a4c0a4b0a4a0a4a0a490a480a470a460a450a440a430a420a410a40,0xa590a580a580a570a560a550a540a540a530a520a510a500a4f0a4e0a4d01c5,0xa650a650a640a630a620a610a610a600a5f0a5e0a5d0a5d0a5c0a5b0a5a0a5a,0xa740a730a730a720a710a700a6f0a6e0a6d0a6c0a6b0a6a0a690a680a670a66,0xa7f0a7e0a7e0a7d0a7d0a7c0a7c0a7b0a7a0a790a790a780a770a760a750a75,0xa860a860a860a850a850a840a840a840a830a820a820a820a810a810a800a7f,0xa8f0a8e0a8d0a8c0a8c0a8b0a8b0a8b0a8a0a890a880a880a870a870a870a86,0xa9d0a9d0a9c0a9b0a9a0a990a980a970a960a950a950a940a930a920a910a90,0xaab0aaa0aa90aa80aa70aa60aa50aa40aa40aa30aa20aa10aa00a9f0a9e,0x90909080907090609050904090309020901090008ff000508fe08fd00010000,0x58e058e0ab10ab00aaf0aae0aad0aac075507540753075207510750074f074e,0x3ce03cd03cd03cd03cc03cc03cb03cb0ab50ab40ab40ab30ab30ab20ab2058f,0xabb0aba0aba0ab90ab90ab901f101f101f00ab80ab80ab80ab70ab60ab60ab6,0xac40ac30ac30ac20ac20ac10ac10ac00abf0abe0abe0abd0abd0abc0abc0abb,0xa660acf0acf0ace0acd0acc0acb0acb0aca0ac90ac80ac70ac60ac50ac50ac4,0xada0ada0ad90ad80ad70ad70ad60ad50ad50ad40ad40ad30ad20ad10ad00ad0,0x93f093f0a4c0a4b0a4a0a4a0ae20ae10ae00ae00adf0ade0add0adc0adc0adb]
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

def localPhase6 : Phase := ⟨128,32,144,24⟩
def refs6 : Array ℕ := #[0xaee0aed0aec0aeb0aea0ae90ae80ae70ae602780ae502790ae4027b027c0ae3,0xafb0afb0afa0afa0af90af80af70af60af50af40af30af20af10af00aef0aef,0x96a0b020b020b020b010b010b000b000aff0aff07c20afe0afe0afd0afd0afc,0xb050b050b050b050b050967096709670b040b040b04096809680b03096a096a,0xb0b0b0a0b0a0b090b080b080b080b070b060b060b060b060b060b060b050b05,0xb170b160b150b1402b90b130b130b120b110b100b0f0b0e0b0d0b0c0b0c0b0b,0xb260b260b250b240b230b220b210b200b1f0b1e0b1d0b1c0b1b0b1a0b190b18,0x84f084e084d0b2f084b084b0b2e08490b2d0b2d0b2c0b2b0b2a0b290b280b27,0xb390b380b380b370b360b350b340b340b330b3206950b310b300851084f084f,0x68506850b4409ab0b430b420b410b400b400b3f0b3e0b3d0b3c0b3b0b3a0b3a,0xb4d0b4c0b4b0b4b0b4a0b4a0b490b490b480b480b470b460b460b450b450684,0x9be09bd09bc09bc09bc09bb09bb09ba09b909b809b80b500b500b4f0b4e0b4e,0xb570b570b570b560b560b550b550b550b540b530b530b530b520b520b5109be,0x9c709c609c609c509c509c409c409c40b5c0b5c0b5b0b5a0b590b580b580b57,0x9d409d409d309d209d109d109d009cf09ce09cd09cc09cb09ca09ca09c909c8,0x10b010a082d082c082b082a08290828082708260825082408230822082209d5,0x4b104b004af04ae04ad04ac04ab04ab04aa083108300110082f082e010c010b,0x2ef02ef0126012501240123012302ee02ee02ed02ec04b504b404b304b204b2,0xb5d00d500d500d500d402f502f402f402f302f302f302f202f202f102f102f0,0xb640b630b630b620b620b610b610b610b600b600b600b5f0b5f0b5e0b5e0b5e,0xb6d0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b670b670b660b660b650b650b64,0x7fb0b790b780b770b760b750b740b740b730b730b720b710b700b700b6f0b6e,0xb830b830b820b810b800b800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7b0b7a07fa,0x34f07e207e10b8b016a016a016b0b8a0b890b890b880b870b860b850b850b84,0xb950b94050c0b930b920b910b900b900b8f034b0b8e034c0b8d034e0b8c034f,0xba10ba10ba006c70b9f0b9e0b9d0b9c0b9c0b9b0b9a0b990b980b970b960509,0xbaa0ba90ba8087608770877087908790ba70ba7087b0ba60ba50ba40ba30ba2,0xbab0bab0bab0bab0bab0bab0bab0bab0a220a220a220a220a230a240a240a24,0xbaf0baf0baf0bae0bad0bad0bad0bad0bac0bac0bac0bac0bac0bac0bac0bab,0xbbc0bbb0bba0bb90bb90bb80bb70bb70bb60bb50bb40bb30bb20bb10bb10bb0,0xbcb0bca0bc90bc80bc70bc60bc50bc40bc30bc20bc20bc10bc00bbf0bbe0bbd,0x78d078d093e093d093c093c0bd4093a0bd30bd20bd10bd00bcf0bce0bcd0bcc,0xbe20be10be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd503ac,0xbef0bef0bee0bed0bec0beb0beb0bea0be90be80be70be70be60be50be40be3,0xbfd0bfc0bfc0bfb0bfa0bf90bf80bf70bf60bf50bf40bf30bf20bf10bf00927,0xc080c070c070c060c060c050c050c040c030c020c020c010c000bff0bfe0bfe,0xc0e0c0e0c0e0c0d0c0d0c0c0c0c0c0c0c0b0c0a0c0a0c0a0c090c090c080c08,0xc170c160c150c140c140c130c130c130c120c120c110c110c100c100c100c0f,0xa9d0a9d0a9c0a9b0a9a0a990a980a970c1e0c1d0c1d0c1c0c1b0c1a0c190c18,0x8fc08fb08fa08f908f808f708f608f50aa40aa40aa30aa20aa10aa00a9f0a9e,0xc2b0c2a0c290c280c270c260c25074607450c240c230c220c210c200c1f0222,0x3c60c320c310c300c2f0c2e0c2d0c2c058a0589058805870586058505840583,0x1eb01ea01ea01ea01e901e901e801e80c360c350c350c340c340c330c3303c7,0xc3e0c3d0c3d0c3c0c3c0c3c0c3b0c3b0c3a0c390c390c390c380c370c370c37,0xc470c460c460c450c450c440c440c430c420c410c410c400c400c3f0c3f0c3e,0xc530c520c520c510c500c4f0c4e0c4e0c4d0c4c0c4b0c4a0c490c480c480c47,0xc5f0c5f0c5e0c5d0c5c0c5c0c5b0c5a0c5a0c590c590c580c570c560c550c54,0xae30ae30c680c670060006000610c660c650c650c640c630c620c610c610c60]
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

def localPhase7 : Phase := ⟨128,16,168,12⟩
def refs7 : Array ℕ := #[0xc730c7206050c710c700c6f0c6e0c6d0c6c0c6b0c6a044c0c69044e044f06e1,0xc810c800c7f0c7e0c7d0c7c0c7b0c7a0c7a0c790c780c780c770c760c750c74,0xb0a0c8e0c8e0c8d0c8c0c8b0c8a0c890c880c870c870c860c850c840c830c82,0xc940c940c940c940c940c930c930c930c920c920c910c910c910c900c8f0c8f,0xc9a0c990c990c980c970c970c970c960c950c950c930c930c930c940c940c94,0x48a04890ca30ca20ca20ca10ca10ca00c9f0c9f0c9e0c9d0c9c0c9c0c9b0c9a,0xcb10cb00caf0cae0cad0cac0cab0caa0caa0ca90ca80ca70ca60ca50ca4048c,0x30404a504d004cf04ce04ce0cb8068e0cb70cb70cb60cb50cb40cb30cb30cb2,0xcc20cc10cc10cc00cbf0cbe0cbd0cbd0cbc0cbb03080cba0cb9030603040304,0xf400f40ccd0ccd0ccc0ccb0cca0cc90cc90cc80cc70cc70cc60cc50cc40cc3,0xcd50cd40cd30cd30cd20cd20cd10cd10cd00cd00cd00ccf0ccf0cce0cce00f3,0xb510cdf0cde0cdd0cdc0cdb0cdb0cda0cd90cd80cd80cd70cd70cd60cd60cd5,0xce60ce50ce50ce40ce40ce40ce30ce30ce20ce10ce10ce10ce00ce00ce00b51,0xcee0ced0ced0cec0cec0ceb0cea0cea0ce90ce90ce80ce80ce70ce70ce70ce6,0x9d409d409d30cf509d10cf409d00cf309ce09cc0cf20cf109ca0cf00cef0cef,0x10b010a082d082c082b082a082908280827082608250cf7082308220cf609d5,0x66c066b066a066906680667066606660832083108300110082f082e010c010b,0x2ef02ef012501250cfa0123012302ee02ee02ed04b504b50cf9066e066d0cf8,0xb5e0cfe0cfe00d500d402f502f402f40cfd0cfd0cfd02f202f202f10cfc0cfb,0xcff0b630b630b630b620b620b610b610b600b600b600b600b5f0b5e0b5e0b5e,0xd010b6d0b6c0b6b0b6b0b6a0b6a0b690b680b670b670b660b660d000d000cff,0x62a0d050b780b770b760b750b740b740b730b730b720b720d040d040d030d02,0xd0b0d0b0d0a0d090b800b800b7f0b7e0d080b7d0b7d0b7c0d070d070d060629,0x34f035003510d100d0f0d0f0d0e0b8a0b890b890b880b870b860d0d0d0d0d0c,0xd180d17050c0d16050f0d15051105120d140d130d120d11034d034e034f034f,0xd220d220d210d200d1f0d1e06ca06cb06cb0d1d06ce0d1c0d1b0d1a0d190d19,0xa250a260ba90d2e0d2d0d2c0d2b0d2a0d290d280d270d260d250d24087e0d23,0xbac0bac0bac0bac0bac0bac0bac0bac0d310d310d310d310d300d2f0d2f0d2f,0xd360d360d360d350d340d340d330d330d320d320d320d320d320d320d320bac,0xd420d410d400d3f038b038a038a0d3e0d3d0d3c0d3b0d3b0d3a0d390d380d37,0xd510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d480d470d460d450d450d440d43,0x5bb05bb0d5e0d5d0d5c0d5c0d5b0d5a0d590d580d570d560d550d540d530d52,0xd690d680d680d670d660d650d640d630d620d610d6005be0d5f05bc03ad05bb,0xd760d760d750d740d730d720d720d710d700d6f0d6e0d6d0d6c0d6b0d6a0d6a,0xd840d830d820d810d800d7f0d7e0d7d0d7c0d7b0d7b0d7a0d790d780d780d77,0xd8f0d8f0d8f0d8e0d8d0d8c0d8c0d8b0d8a0d890d890d880d870d860d850d85,0xd970d960d960d950d950d950d940d940d930d920d920d920d910d910d900d90,0xd9e0d9d0c160d9c0d9c0d9b0d9b0d9b0d9a0d9a0d990d990d980d980d980d97,0x8ed08ed0da80da70da60da50da40da30a960da20a950da10da00a930d9f0a91,0x740073f073e073d073c073b073a07390daf0dae0dad0dac0dab0daa0da908ee,0xdbc0dbb0dbb0dba0db90db80db7057b0db60db50db40db30db20db10db005ba,0x4110dc50dc40dc30dc20dc10dc00dbf03c30dbe03c103c103bf0dbd03bd03bd,0xdd00dcf0dcf0dce0dcd0dcd0dcc0dcc0dcb0dca0dc90dc80dc80dc70dc70dc6,0xdd70dd60dd60dd60dd50dd50dd40dd40dd30dd20dd20dd20dd20dd10dd10dd1,0xde00ddf0ddf0dde0dde0ddd0ddd0ddc0ddb0dda0dda0dd90dd90dd80dd80dd7,0xded0dec0deb0dea0dea0de90de80de70de60de50de40de30de20de10de10de0,0xdf90df90df80df70df60df60df50df40df40df30df30df20df10df00def0dee,0x6e106e106e006df0e0206de0e010e000dff0dff0dfe0dfd0dfc0dfb0dfb0dfa]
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

def localPhase8 : Phase := ⟨128,16,180,12⟩
def refs8 : Array ℕ := #[0xe0e0e0d0e0c0e0b0e0a0e090e08060a0e070e060e050e040e03051905180517,0x990e1b0e1a0e190e180e170e160e150e150e140e130e130e120e110e100e0f,0xe270e260e260e250c8c0e240e230e220e210e200e200e1f0e1e0e1d0e1c0098,0xe2c0e2c0e2c0e2c0e2c0c950c930c930e2b0e2b0e2a0e2a0e2a0e290e280e28,0xe300e2f0e2f0e2e0e2d0e2d0e2d0c960c950c950c950c950c950e2c0e2c0e2c,0x64c064b0e350e340e340e330e330ca00c9f0c9f0c9e0c9e0e320e320e310e30,0xe3c0e3b0e3a0cae0cad0cac0cab0caa0caa0ca90ca80e390e380e370e36064e,0x30404a504d004cf04ce04ce0cb804cc0e420e420e410e400e3f0e3e0e3e0e3d,0xe4a0e490e490e480e470e460e450e450e440e43010f0cba0cb9030603040304,0xf400f40ccd0ccd0ccc0ccb0cca0cc90cc90cc80cc70cc70cc60cc50cc40cc4,0xe4b0cd40cd30cd30cd20cd20cd10cd10cd00cd00cd00ccf0ccf0cce0cce00f3,0xe510cdf0cdf0cdc0cdc0e500e500e4f0e4e0e4d0e4d0cd70cd70e4c0cd60cd5,0xce60ce50ce50ce40ce40ce40ce30ce30ce20ce10ce10ce10ce00ce00ce00e51,0x9c70e540e540cec09c509c40cea0e530e520ce90ce80ce80ce70ce70ce70ce6,0x9d409d409d30cf509d10cf409d009ce09ce09cc09cc0cf109ca09ca09c809c8,0x10b010a082d082c082b082a082908280827082608250cf7082308220cf609d5,0x4b104b004af04ae04ad04ac04ab04ab04aa083108300110082f082e010c010b,0xce02ef012501250cfa0123012302ee02ee02ed04b504b50cf904b304b20e55,0xb5e0cfe0cfe00d500d400d400d300d30e580e580e5800d100d100d00e570e56,0xcff0e5d0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e5a0e5a0e590b5e0b5e0b5e,0xd010d010e640e630e630e620e620e610e600e5f0e5f0e5e0e5e0d000d000cff,0x62a0d050e6c0e6b0e6a0e690e680e680e670e670e660e660e650e650d030d02,0xe770e770e760d090e750e750e740e730e720e710e710e700e6f0e6f0e6e0e6d,0x6110610060f0e7e035403540355060c0e7d0e7d0e7c0e7b0e7a0e790e790e78,0xe8606d50d170e850e840e830e820e810e8005140e7f04540515051606110611,0x8810881088308840e8b0e8a0886088708870e890e8806cf0e8706d106d206d2,0xe940e930e930e920a280a290a2a0a2b0e910a2c0e900e8f0e8e0e8d0e8c0880,0xe970e970d320d320d320d320d320d320d330d330d330bad0e960e950e950e95,0xe9b0e9b0e9b0e9a0e990e990e990e990e980e970e970e970e970e970e970e97,0xea80ea70ea60ea50ea40ea30ea30ea20ea10ea00e9f0e9f0e9e0e9e0e9d0e9c,0xeb70eb60eb50eb40eb30eb20eb10eb00eaf0eae0ead0eac0eab0eab0eaa0ea9,0x78c078c078b078a078907890ec10ec00ebf0ebe0ebd0ebc0ebb0eba0eb90eb8,0xece0ecd0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec50ec50ec40ec30ec20575,0xeda0eda0ed90ed90ed80ed70ed70ed60ed50ed40ed30ed30ed20ed10ed00ecf,0xee60ee50ee40ee40ee30ee20ee10ee00edf0ede0ede0edd0edd0edc0edc0edb,0xef00ef00ef00eef0eef0eee0eee0eed0eec0eeb0eeb0eea0ee90ee80ee70ee7,0xd970d960d960d950d950d950d940d940d930d920d920d920ef20ef20ef10ef1,0xef90ef80a8e0ef70ef60ef50ef50ef50ef40ef40ef30ef30d980d980d980d97,0xf070f070f060f050f0408e80f030f020f010f000eff0efe0efd0efc0efb0efa,0x3f90f120f110f100f0f0f0e0f0d0f0c07380738073707360f0b0f0a0f090f08,0x3bb03ba03ba03b80f1b0f1a0f190f180f170f160f150f140f13057603fa03f9,0x41204120f260f250f240f2301df0f220f210f200f1f0f1f0f1e0f1d0f1c0f1c,0xf300f2f0f2f0f2e0f2d0f2c0f2b0f2b0f2a0f2a0f29003c0f280f270f270413,0xf360f350f350f350f340f340f330f330f320f310f310f310f310f300f300f30,0xf400f3f0f3e0f3d0f3d0f3c0f3c0f3b0f3a0f390f390f380f380f370f370f36,0xf4c0f4b0f4a0f490f490f480f480f470f460f450f440f430f420f410f410f40,0xf550f550f540f530f520f520f510f500f500f4f0f4f0f4e052c052c052d0f4d,0x51705170451045204530f5c0f5b0f5a0f590f590f58028602870f570f570f56]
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

def localPhase9 : Phase := ⟨144,16,168,24⟩
def refs9 : Array ℕ := #[0xf610c720c720f600f5f0f5e0c6e0c6e0c6c0c6b0c6a044c0c69044e0f5d06e1,0xc810c810c7f0c7f0f660c7c0c7c0f650c7a0f640f630c780c770f620c750c74,0xf6c0f6b0f6b0f6b0f6a0f6a0c8a0c8a0c880c880c870f690c860f680f680f67,0xc940c940c940f6e0f6e0f6d0f6d0f6d0c920c920c920c910c910c900c900f6c,0xc9a0c9a0c990c980f6f0e2a0e2a0e2a0c930c930c930c930c930c930c940c94,0xf7604890489048804880f750f740f740f730f730f720f720f710f710c9c0f70,0xcb10cb10f800f7f0f7e0f7d0f7c0f7b0f7a0f790f780ca70f770ca60ca40ca4,0x2d902d806920f84069006900f83068e0cb70cb70cb60cb50cb40f820cb30f81,0xf8d0f8c0f8c0f8b0f8a0f890cbd0cbd0cbc0f880cba0f870f860f8502d902d9,0xf98068606870f970f960f950f950f940f940f930f920f910f900f8f0f8e0f8e,0xcd60fa40fa30fa30fa20fa20fa10fa00f9f0f9f0f9e0f9d0f9c0f9b0f9a0f99,0xb520b520b520b510cde0cde0cde0cdd0fa80fa70cd90cd90cd80fa60fa50fa5,0xfac0fac0fab0faa0faa0faa0faa0faa0fa90fa90fa90b540b540b540b530b53,0xfb30e540fb20fb10fb10e530e530fb00faf0faf0fae0fae0fad0fad0fad0fac,0x6590fb909d30cf509d10cf40fb809ce0fb709cc0fb60cf10fb50fb509c80fb4,0x30404a504a4066506630663066206610660065f065e0fbb065c065b0fba065a,0x4b104b004af04ae04ad04ac04ab04ab04aa04a904a8030904a704a603050304,0xfc00fc00fbf0fbf0fbe04de04de00c904dd00c802eb02eb0fbd0fbc04b20e55,0xfc80fc70fc70fc70fc60fc50fc40fc40fc30fc30fc30fc20fc20e570e570fc1,0xe5e0fcc0fcc0cff0cff0e5d0e5d0e5d0fcb0fcb0fcb0fca0fca0fc90fc90fc8,0xfd30fd20fd20fd10fd00fcf0fcf0e630fce0fcd0fcd0e600e600e5f0e5f0e5e,0xfdd0fdc0fdc0fdb0fdb0fda0fd90fd90fd80fd80fd70fd70fd60fd60fd50fd4,0xfe70fe70fe60fe50fe40fe40fe30fe20fe20fe10fe10fe00fdf0fdf0fde0fde,0x6110610060f0e7e03540354060d060c0fed0fed0fec0feb0fea0fe90fe90fe8,0xe860ff206d50ff10ff00e830e820e820e8005140e7f04540fef05160fee0611,0xffa08810ff908830e8b0ff80e8a0ff708870ff60ff50e880e870ff40ff306d2,0xe940e930e930e920ffe0ffe0ffd0a2a0e910e910a2c0e8f0e8f0e8d0ffc0ffb,0xe970e970e970d320d320d320d320d320d330d330d330d330e960e950e950e95,0xe9c0fff0e9b0e9a0e990e990e990e990e980e980e970e970e970e970e970e97,0x100410030ea70ea50ea5100210020ea30ea10ea11001100110000e9e0e9e0e9c,0x100d0eb70eb5100c100b0eb3100a100910080eae0eae10071006100610050eaa,0x78c078c078b078a078907890ec10ec00ebf0ebf0ebd100f0ebb100e0eba0eb8,0x10161015101510141013101210110ec80ec70ec60ec510100ec40ec30ec20575,0x1023102210211020101f101e101e101d101c101b101a101a10190ed110181017,0x1030102f102e0ee5102d102c102b102a10291028102810271026102510240774,0xef20ef20ef10ef10ef00ef00ef00eef103410330eec0eec0eeb103210311031,0xc0f0c0f0c0f103710361036103610361035103510350d930d930d920d920d92,0xc170c160c160c140c14103810380c130c120c120c110c110c100c100c100c0f,0x8ed08ed0da80da70da60da510390da30a960da20a950a940a930a930a910a91,0x740073f073e073d073c073b073a07390daf0dae0dad0dac0dab0daa0da908ee,0xdbc0dbb0dbb0dba0db90db80db7057b0db60db50db40db30db20db10db005ba,0x411103c0dc30dc3103b0dc00dc0103a03c303c203c103c003bf03be03bd03bc,0x10461045104510451044104410431042104110401040103f103f103e103e103d,0x104e104d104d104c104c0dd60dd6104b104a104a104a10491049104810481047,0x105510541054105310531052105210511050104f0ddb0ddb0dda0dda0dda0dd9,0x1062106110611060105f105e105d105d105c105b105a10591058105710561055,0x106e106d106c106b106a106a1069106810681067106710661065106410631063,0x6e106e106e006df06de06de0e0106dc1072107210711070106f0dfb0dfb0dfa]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((120:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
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
    · have hR1 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((72:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((168:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((144:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((144:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((180:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
          182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
